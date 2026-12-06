import NativeLargeGateGeometry
import NativeShadowSeeds
import NativeBucketQueries

/-! Both directional gate sweeps run on the measured local SCCs. A
large block seeds its attained physical arm bottleneck in each
direction. Vertex rosters, real comparisons and sparse seeds are counted. -/
noncomputable section
namespace UndirectedSSSP.NativeLargeGateSeeds
open scoped NNReal BigOperators
open OriginalSSSP (Edges)
open TruncatedPrim (Connected)
open NativeLargePivots (Stage limit)
open NativeLargeGateGeometry (Price Block blocks positions bank mac)
open NativeLargeBottlenecks (radius)
open NativeWideBlocks (decode)
open NativeShadowSeeds (minimum)
variable {n m j : Nat} {es : Edges n m} {conn : Connected (OriginalLocal.tagged es)} {s : Fin n}
variable (p : Stage es conn s j) (pos : ∀i,0<(es.get i).weight)
variable (out : NativeSmallBranchInput.Result (NativeAuxiliaryForest.input p pos))

def groups := let names := positions p pos out
  BusinessIndex.bucketed (fun x => some (names.get x)) (List.finRange (4*n))

theorem grouped (x : Fin (4*n)) (c : Block p pos out) : x∈(groups p pos out).get c ↔ (positions p pos out).get x=c := by
  rw [groups,BusinessIndex.bucketed_at]; simp

theorem volume : (∑ c : Block p pos out,((groups p pos out).get c).length)=4*n :=
  (NativeBucketQueries.bucket_volume (positions p pos out).get (List.finRange (4*n))).trans List.length_finRange

def large := Finset.univ.filter (fun c : Block p pos out => limit n≤((groups p pos out).get c).length)

theorem seed_count : (large p pos out).card*limit n≤4*n := by
  calc
    _ = ∑ c∈large p pos out,limit n := by simp
    _ ≤ ∑ c∈large p pos out,((groups p pos out).get c).length := Finset.sum_le_sum (fun _ h => (Finset.mem_filter.mp h).2)
    _ ≤ _ := (Finset.sum_le_sum_of_subset (Finset.subset_univ _)).trans_eq (volume p pos out)

def seeds :=
  let parts := groups p pos out
  let records := NativeLargeOwners.arms p
  let r := fun x : Fin (4*n) => ((records (decode x).site).bottleneck:Price)
  let front := parts.map (fun members => if limit n≤members.length then minimum r members else ⊤)
  (front,Vector.ofFn (fun c => front.get c.rev))

theorem at_block (c : Block p pos out) : (seeds p pos out).1.get c=
    if limit n≤((groups p pos out).get c).length then minimum (fun x => (radius p (decode x).site:Price)) ((groups p pos out).get c) else ⊤ :=
  Vector.getElem_map _ c.isLt

theorem back (c : Block p pos out) : (seeds p pos out).2.get c.rev=(seeds p pos out).1.get c := by
  rw [show (seeds p pos out).2.get c.rev=_ from Vector.getElem_ofFn c.rev.isLt,Fin.rev_rev]
  rfl

private theorem low {α : Type*} {r : α→Price} {ls : List α} {x} (mem : x∈ls) : minimum r ls≤r x := by
  induction ls with
  | nil => contradiction
  | cons y ys ih =>
    rcases List.mem_cons.mp mem with rfl|later
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (ih later)

theorem lower (x : Fin (4*n)) (ample : limit n≤((groups p pos out).get ((positions p pos out).get x)).length) :
    (seeds p pos out).1.get ((positions p pos out).get x)≤(radius p (decode x).site:Price) := by
  rw [at_block,ite_eq_left ample]
  exact low ((grouped p pos out x _).mpr rfl)

def input :=
  let faces := seeds p pos out
  NativeLargeGateGeometry.data p pos out faces.1 faces.2

def gates :=
  let state := input p pos out
  let d := NativeShadowSweep.execute state
  let idx := state.position
  let r := state.radius
  Vector.ofFn (fun x => max (max (d.1.get (idx x)) (d.2.get (idx x).rev)) (r x))

theorem read (x : Fin (4*n)) : (gates p pos out).get x=ShadowCompiler.price (input p pos out) x := by
  rw [show (gates p pos out).get x=_ from Vector.getElem_ofFn x.isLt,NativeShadowSweep.execute_exact]
  rfl

theorem large_gate (x : Fin (4*n)) (ample : limit n≤((groups p pos out).get ((positions p pos out).get x)).length) :
    (gates p pos out).get x=(radius p (decode x).site:Price) := by
  rw [read]
  let st := input p pos out
  have a : ShadowCompiler.income st x≤(seeds p pos out).1.get ((positions p pos out).get x) :=
    (GateSweep.decreases _ _ _ _).trans (ShadowCompiler.deposit_le st false _ _ _)
  have b : ShadowCompiler.outgo st x≤(seeds p pos out).1.get ((positions p pos out).get x) := by
    apply le_trans ((GateSweep.decreases _ _ _ _).trans (ShadowCompiler.deposit_le st true _ _ _))
    change (seeds p pos out).2.get ((positions p pos out).get x).rev≤_
    rw [back]
  exact max_eq_right (max_le (a.trans (lower p pos out x ample)) (b.trans (lower p pos out x ample)))

theorem acyclic (cap : Price) {x y} (e : ShadowCompiler.quotientArc (input p pos out) cap x y)
    (route : Bottleneck.Path (ShadowCompiler.quotientArc (input p pos out) cap) y x) : x=y :=
  NativeLargeGateGeometry.acyclic p pos out _ _ cap e route

theorem block_count : blocks p pos out≤4*n := by
  let g := NativeRadialSCC.components (NativeLargeGateGeometry.net p pos out)
  have spec := NativeRadialSCC.valid (NativeLargeGateGeometry.net p pos out)
  have unique : Function.Injective g.2.roots.get := fun a b eq => (spec.root a).symm.trans ((congrArg g.2.owner.get eq).trans (spec.root b))
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective _ unique

theorem work : NativeShadowSweep.rowVisits (input p pos out)≤48*m+36*n ∧
    NativeShadowSweep.comparisons (input p pos out) false+NativeShadowSweep.comparisons (input p pos out) true≤32*m+16*n := by
  have count := block_count p pos out
  have sized : (input p pos out).rows.length≤8*m+4*n := by
    change ((bank p pos out).map _).length≤_
    rw [List.length_map]; exact NativeLargeShellBank.size p pos out
  have visits := NativeShadowSweep.row_visits (input p pos out)
  have comp := NativeShadowSweep.real_comparisons (input p pos out)
  exact ⟨by omega,by omega⟩

end UndirectedSSSP.NativeLargeGateSeeds
