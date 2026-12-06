import NativeSCC
import RadialCondensation

/-! Source-independent SCC extraction on the literal radial links, followed by
the linear condensation sweep and the numerical stem compiler. -/
namespace UndirectedSSSP.NativeRadialSCC

open scoped NNReal BigOperators
open NativeRadialEnvelope (Link Directed Parameters WideBudgets links seeds)
open RadialCondensation (Components Valid outgoing transpose solve)

variable {n m k : Nat} {s : Fin n} {es : OriginalMarks.Original n m}
variable {p : OriginalMarks.Prepared es s k}

private def extract (edges : List (Link n m)) : NativeSCC.Components n :=
  let rows := outgoing edges
  let rev := NativeRadialEnvelope.reverseRows edges
  NativeSCC.components rows rev (transpose edges)

def components (edges : List (Link n m)) : (count : Nat) × Components n count :=
  let scc := extract edges
  ⟨scc.c,⟨scc.owner,scc.roots⟩⟩

theorem valid (edges : List (Link n m)) : Valid edges (components edges).2 := by
  let scc := extract edges
  have exact := NativeSCC.components_valid (transpose edges)
  change scc.Valid (outgoing edges) at exact
  refine ⟨exact.root,?_,?_,?_⟩
  · intro x
    exact (exact.there x).mono (fun step => (RadialCondensation.outgoing_iff edges _ _).1 step)
  · intro x
    exact (exact.back x).mono (fun step => (RadialCondensation.outgoing_iff edges _ _).1 step)
  · intro e found
    by_cases same : scc.owner.get e.tail=scc.owner.get e.head
    · exact le_of_eq same.symm
    · have step := (RadialCondensation.outgoing_iff edges e.tail e.head).2 ⟨e,found,rfl,rfl⟩
      exact (exact.sinkFirst step same).le

theorem exact_classes (edges : List (Link n m)) (x y : Fin n) :
    (components edges).2.owner.get x=(components edges).2.owner.get y ↔
      Bottleneck.Path (Directed edges) x y ∧ Bottleneck.Path (Directed edges) y x := by
  let scc := extract edges
  have exact := NativeSCC.components_valid (transpose edges)
  change scc.Valid (outgoing edges) at exact
  rw [show (components edges).2.owner.get x=(components edges).2.owner.get y ↔
    scc.owner.get x=scc.owner.get y from Iff.rfl,exact.same_iff_mutual]
  constructor
  · rintro ⟨a,b⟩
    exact ⟨a.mono (fun e => (RadialCondensation.outgoing_iff edges _ _).1 e),
      b.mono (fun e => (RadialCondensation.outgoing_iff edges _ _).1 e)⟩
  · rintro ⟨a,b⟩
    exact ⟨a.mono (fun e => (RadialCondensation.outgoing_iff edges _ _).2 e),
      b.mono (fun e => (RadialCondensation.outgoing_iff edges _ _).2 e)⟩

def winners {D : Type*} [LinearOrder D] (edges : List (Link n m)) (seed : Vector D n) : Vector (Fin n) n :=
  let q := components edges
  solve edges q.2 seed

theorem winners_exact {D : Type*} [LinearOrder D] (edges : List (Link n m)) (seed : Vector D n) (x : Fin n) :
    let result := (winners edges seed).get x
    Bottleneck.Path (Directed edges) x result ∧ ∀ y,Bottleneck.Path (Directed edges) x y → seed.get y≤seed.get result := by
  rw [winners,RadialCondensation.solve_read]
  exact RadialCondensation.sweep_exact edges _ (valid edges) seed x

def traversalWork (edges : List (Link n m)) : Nat :=
  NativeSCC.traversalWork (outgoing edges) (NativeRadialEnvelope.reverseRows edges)

theorem traversalWork_le (edges : List (Link n m)) :
    traversalWork edges≤2*edges.length+6*n := by
  have work := NativeSCC.traversalWork_le (outgoing edges) (NativeRadialEnvelope.reverseRows edges)
  change traversalWork edges≤NativeRadialEnvelope.mass (outgoing edges) +
    NativeRadialEnvelope.mass (NativeRadialEnvelope.reverseRows edges) + 6*n at work
  simpa only [outgoing,NativeRadialEnvelope.reverseRows_mass,List.length_map,two_mul] using work

def sweepComparisons (edges : List (Link n m)) : Nat :=
  let q := components edges
  let rows := RadialCondensation.reverseRows q.2 edges
  n+GateSweep.comparisons rows.get (List.finRange q.1)

theorem sweepComparisons_le (edges : List (Link n m)) :
    sweepComparisons edges≤n+edges.length := by
  simpa only [sweepComparisons,List.length_finRange] using RadialCondensation.comparisons edges (components edges).2

theorem countedWork_le (edges : List (Link n m)) :
    traversalWork edges+sweepComparisons edges≤3*edges.length+7*n := by
  have search := traversalWork_le edges
  have sweep := sweepComparisons_le edges
  omega

noncomputable section

theorem originalCount_le (edges : NativeRoles.Edges n m) (cache : NativeRoles.Table n k) (params : Parameters)
    (detours : Vector ℝ≥0 m) :
    let net := links edges cache params detours
    traversalWork net+sweepComparisons net≤6*m+10*n := by
  dsimp only
  have count := countedWork_le (links edges cache params detours)
  have mass := NativeRadialEnvelope.links_size edges cache params detours
  omega

/-- Cache the literal links and the first budget table once. The SCC pass and
the condensation pass consume the same links. -/
def compileBudgets (g : HardeningPipeline.Geometry es p) (params : Parameters) (detours : Vector ℝ≥0 m)
    (arm bottleneck : Vector ℝ≥0 n) (D : ℝ≥0) : WideBudgets n :=
  let cache := NativeRoles.table g
  let fixed := NativeShellBudgets.baseTable cache
  let net := links (HardeningPipeline.edges es) cache params detours
  let seed := seeds cache arm.get fixed
  let chosen := winners net seed
  let prices : NativeShellBudgets.CachedPrices n :=
    ⟨arm,Vector.ofFn (fun x => seed.get (chosen.get x)),bottleneck⟩
  ⟨fixed,prices,Vector.ofFn (fun v => NativeShellBudgets.coordinates D (NativeShellBudgets.siteInput cache fixed prices v))⟩

theorem compile_agrees (g : HardeningPipeline.Geometry es p) (params : Parameters) (detours : Vector ℝ≥0 m)
    (arm bottleneck : Vector ℝ≥0 n) (D : ℝ≥0) :
    compileBudgets g params detours arm bottleneck D =
      NativeRadialEnvelope.compileBudgets g params detours arm bottleneck D := by
  let net := links (HardeningPipeline.edges es) (NativeRoles.table g) params detours
  exact RadialCondensation.compile_agrees g params detours (components net).2 (valid net) arm bottleneck D

end

end UndirectedSSSP.NativeRadialSCC
