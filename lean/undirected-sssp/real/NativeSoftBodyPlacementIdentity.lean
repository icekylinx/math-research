import NativeMemoryJobs

/-! The root-local input stream uses its original sixteen-lane leaf as
the ordinal-table identifier. The actual memory roster never associates
two different requests with the same lane leaf in the same root. -/
noncomputable section
namespace UndirectedSSSP.NativeSoftBodyPlacementIdentity
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (Parameters)
open NativeMemoryJobs (Forest Handle capacity)
open NativeCappedForest (ClockTree)
open NativeLaneForest (Request coordinate localRows)
open NativePhysicalExtremes (Position)
open NativeScopedPlacements (anchor)
open MarkTree (Site)
open OrderedCuts (rank)
variable {n m : Nat} {source : Fin n} {es : InputEdges n m ℝ≥0} {mask : SourceMask es source}
variable (q : mask.Quotient) (p : Parameters) (D : Forest q.addresses.size) (δ ε ν : ℝ)

theorem root_member {trees : Nat→ClockTree} (num : Nat) (xs : List (Request trees)) (i : Nat)
    (z : Position (trees i)) (present : z∈localRows num xs i) : (⟨i,z⟩ : Request trees)∈xs := by
  by_cases ok : i<num
  · simp only [localRows,dite_eq_left ok,List.mem_filterMap] at present
    obtain ⟨⟨j,t⟩,bucket,yes⟩ := present
    by_cases same : j=i
    · subst j
      simp only [dite_true,Option.some.injEq] at yes
      subst z
      exact (List.mem_filter.mp ((BusinessIndex.bucketed_at ..) ▸ bucket)).1
    · simp [same] at yes
  · simp [localRows,ok] at present

local notation "req" => NativeMemoryJobs.request q p D δ ε ν
local notation "pool" => NativeMemoryJobs.requests q p D δ ε ν

theorem distinct (a b : Handle q D)
    (inA : a∈NativeMemoryJobs.orderedRoster q p D) (inB : b∈NativeMemoryJobs.orderedRoster q p D)
    (eq : coordinate ((req) a)=coordinate ((req) b)) : a=b := by
  have left := ((NativeMemoryJobs.roster_exact q p D a).mp ((NativeMemoryJobs.orderedRoster_members ..).mp inA)).2
  have right := ((NativeMemoryJobs.roster_exact q p D b).mp ((NativeMemoryJobs.orderedRoster_members ..).mp inB)).2
  change coordinate (NativeLaneForest.request _ _ _ a)=coordinate (NativeLaneForest.request _ _ _ b) at eq
  rw [NativeLaneForest.request_key,NativeLaneForest.request_key] at eq
  obtain ⟨roots,ids⟩ := Prod.mk.inj eq
  have ai := (NativeLaneAnchors.code a).isLt
  have bi := (NativeLaneAnchors.code b).isLt
  apply NativeRegularOrderedFrames.unique (NativeMemoryFirstRoster.order D) _ δ D.names D.count D.fallback a b
    (Bool.and_eq_true_iff.mp left).1 (Bool.and_eq_true_iff.mp right).1
  · exact Prod.ext roots (by change rank (NativeMemoryJobs.start q p D δ a).site=rank (NativeMemoryJobs.start q p D δ b).site;omega)
  · exact Fin.ext (by omega)

theorem requests {a b} (inA : a∈pool) (inB : b∈pool) (same : coordinate a=coordinate b) : a=b := by
  obtain ⟨x,mem,rfl⟩ := List.mem_map.mp inA
  obtain ⟨y,known,rfl⟩ := List.mem_map.mp inB
  exact congrArg _ (distinct q p D δ ε ν x y mem known same)

theorem local_unique (i : Nat) (x y : Position (NativeLaneAnchors.tree ν (NativeMemoryJobs.oldTrees q p D δ i)))
    (inX : x∈localRows D.count (pool) i) (inY : y∈localRows D.count (pool) i) (eq : anchor x=anchor y) : x=y := by
  have e := requests q p D δ ε ν (root_member _ _ _ _ inX) (root_member _ _ _ _ inY)
    (Prod.ext rfl (congrArg rank eq))
  cases e
  rfl

end UndirectedSSSP.NativeSoftBodyPlacementIdentity
