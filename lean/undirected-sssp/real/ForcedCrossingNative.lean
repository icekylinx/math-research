import ForcedCrossingJobs
import NativeExteriorPaths

/-! Run actual original-ID exterior transmissions on the seven-site
forced crossing. The source is the only seeded singleton root. The two
distinct soft roots must send to one another and then to the hard hub. -/

noncomputable section

namespace UndirectedSSSP.ForcedCrossingNative

open scoped NNReal
open ForcedCrossingRegression (edges numbered distance shortest)
open NativeSelectedPaths (Context IsHard)
open NativeExteriorPaths (Route ticket)
open NativeExteriorWriters (cache input)
open OriginalOutput (Incident IsDistance)

variable {W : ℝ≥0} {k : Nat} {p : OriginalMarks.Prepared (numbered W) (0 : Fin 7) k}
variable {geometry : HardeningPipeline.Geometry (numbered W) p}

private theorem extend (factor : ℝ≥0) (i : Fin 6) :
    let e := (edges W).get i
    Route (ForcedCrossingJobs.context geometry factor) e.left (distance W e.left) →
    NativeRoles.Boundary (cache geometry) e.left e.right → e.left.val < e.right.val →
    distance W e.left + e.weight = distance W e.right →
    Route (ForcedCrossingJobs.context geometry factor) e.right (distance W e.right) := by
  intro e prior outside ascending total
  have weight : ((input (numbered W)).get i).weight = e.weight := by
    rw [HardeningPipeline.edges_get]
    rfl
  have original : Incident (NativeSelectedPaths.graph (numbered W)) i e.left ((input (numbered W)).get i).weight e.right := by
    rw [ForcedCrossingRegression.numbered_graph,weight]
    exact ⟨e,rfl,rfl,.inl ⟨rfl,rfl⟩⟩
  have price : distance W e.left + ((input (numbered W)).get i).weight = distance W e.right := by rwa [weight]
  have best : IsDistance (NativeSelectedPaths.graph (numbered W)) 0 e.right
      (distance W e.left + ((input (numbered W)).get i).weight) := by
    rw [price,ForcedCrossingRegression.numbered_graph]
    exact shortest W e.right
  have route := Route.snoc prior i original outside ascending (ForcedCrossingJobs.covers geometry factor e.right) best
  exact price ▸ route

/-- The mixed forward certificate visits both soft stations before the
hard hub. No soft raw value and no non-source root activation is seeded. -/
theorem routes (factor : ℝ≥0) (hardSource : IsHard geometry 0) (hardHub : IsHard geometry 3)
    (different : geometry.owner.get 1 ≠ geometry.owner.get 2) :
    ∀ v, Route (ForcedCrossingJobs.context geometry factor) v (distance W v) := by
  have zero : Route (ForcedCrossingJobs.context geometry factor) 0 (distance W 0) :=
    .source hardSource (by change (0 : Nat) ∈ [0]; simp) (ForcedCrossingJobs.hard_covers geometry factor 0 hardSource)
  have sourceStep := NativeRoles.boundary_of_hard_left (cache geometry) (y := 1) hardSource
  have one := extend (geometry := geometry) factor 0 zero sourceStep (by change (0 : Nat) < 1; decide) (by
    change (0 : ℝ≥0) + 1 = 1
    exact zero_add _)
  have separate : ((cache geometry).get 1).body ≠ ((cache geometry).get 2).body := by
    rw [NativeRoles.table_read,NativeRoles.table_read]
    exact different
  have two := extend (geometry := geometry) factor 1 one
    (NativeRoles.boundary_of_apart (cache geometry) separate) (by change (1 : Nat) < 2; decide) rfl
  have three := extend (geometry := geometry) factor 2 two
    (NativeRoles.boundary_of_hard_right (cache geometry) hardHub) (by change (2 : Nat) < 3; decide) rfl
  intro v
  fin_cases v
  · exact zero
  · exact one
  · exact two
  · exact three
  · exact extend (geometry := geometry) factor 3 three
      (NativeRoles.boundary_of_hard_left (cache geometry) hardHub) (by change (3 : Nat) < 4; decide) rfl
  · exact extend (geometry := geometry) factor 4 three
      (NativeRoles.boundary_of_hard_left (cache geometry) hardHub) (by change (3 : Nat) < 5; decide) rfl
  · exact extend (geometry := geometry) factor 5 three
      (NativeRoles.boundary_of_hard_left (cache geometry) hardHub) (by change (3 : Nat) < 6; decide) rfl

/-- This particular native forest computes checked original labels and
parents when the geometry has its selected hard stations and separates
the two soft endpoints. The layouts are the concrete singleton jobs. -/
theorem finish_checked (factor : ℝ≥0) (hardSource : IsHard geometry 0) (hardHub : IsHard geometry 3)
    (owners : ∀ v, geometry.owner.get v = none ↔ IsHard geometry v)
    (different : geometry.owner.get 1 ≠ geometry.owner.get 2) :
    OutputChecker.check (ForcedCrossingJobs.context geometry factor).finish 0 = true := by
  apply NativeExteriorPaths.finish_checked
  have route := routes factor hardSource hardHub different
  have same v d (best : IsDistance (NativeSelectedPaths.graph (numbered W)) 0 v d) : distance W v = d := by
    rw [ForcedCrossingRegression.numbered_graph] at best
    exact le_antisymm ((shortest W v).2 d best.1) (best.2 _ (shortest W v).1)
  refine ⟨owners,(fun v d _ best => same v d best ▸ route v),?_⟩
  intro v j d atBody best
  exact ⟨v,d,0,atBody,same v d best ▸ route v,.nil,add_zero _⟩

/-- The selected soft-to-soft incidence yields the exact value in the
second soft body's retained exterior bank, before the induced solves. -/
theorem second_entry (factor : ℝ≥0) (hardSource : IsHard geometry 0) (hardHub : IsHard geometry 3)
    (softSecond : ((cache geometry).get 2).hard = false)
    (different : geometry.owner.get 1 ≠ geometry.owner.get 2) :
    (ForcedCrossingJobs.context geometry factor).run.book.physical.exterior (NativeSelectedPaths.entry 2) =
      some (1+W) := by
  have raw := (routes factor hardSource hardHub different 2).exact.2
  rw [softSecond] at raw
  simpa [distance,Vector.get] using raw

end UndirectedSSSP.ForcedCrossingNative
