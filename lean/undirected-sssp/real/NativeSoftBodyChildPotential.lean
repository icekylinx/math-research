import NativeSoftBodyGrowingAt

/-! Count actual priced descents by the finite suffixes of the compressed
light routes. All interleaved successful queue writes use one light edge.
Checking an old owner and clearing an inbox preserve this potential. -/

noncomputable section
namespace UndirectedSSSP.NativeSoftBodyChildPotential
open NativeSoftBodyChildInbox (State Item place take)
open NativeSoftBodyOnlineOwner (Target)
open NativeSoftBodyGrowingDelivery (Shared deliver dispatch receive)
open NativeSoftBodyLightDirectory (Edge)
open NativeDonorBank (set read_set)
open MarkTree (Site)
open scoped BigOperators

def leavesLeft (s : State n) := ∑x : Fin n,(s.paths.get x).length
def budget (s : State n) := leavesLeft s+s.written

theorem placed (s : State n) (t : Target) (x : Fin n) (z : ℝ) :
    budget (place s t x z)=budget s := by
  cases path : s.paths.get x with
  | nil => simp [place,path,NativeSoftBodyChildInbox.reject,budget,leavesLeft]
  | cons e tail =>
    cases old : s.queues[t.child]? with
    | none => simp [place,path,old,NativeSoftBodyChildInbox.reject,budget,leavesLeft]
    | some batch =>
      by_cases agree : e.region=t.region
      · let edited := set s.paths x tail
        have entry (y : Fin n) : (edited.get y).length+(if y=x then 1 else 0)=(s.paths.get y).length := by
          by_cases eq : y=x
          · subst y;simp [edited,read_set,path]
          · simp [edited,read_set,eq]
        have sum : (∑y : Fin n, ((edited.get y).length+(if y=x then 1 else 0))) =
            ∑y : Fin n, (s.paths.get y).length :=
          Finset.sum_congr rfl (fun y _ => entry y)
        simp only [Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true] at sum
        simp only [place,path,old,agree,ite_true,budget,leavesLeft]
        change (∑y : Fin n,(edited.get y).length)+(s.written+1)=(∑y : Fin n,(s.paths.get y).length)+s.written
        omega
      · simp [place,path,old,agree,NativeSoftBodyChildInbox.reject,budget,leavesLeft]

theorem started (idx : NativeCutPatches.Index g) (ticket : Fin n→Site g) (base : Nat) :
    budget (NativeSoftBodyChildInbox.initial idx ticket base)≤n*(NativePassiveDeltas.leaves g).log2 := by
  let s := NativeSoftBodyChildInbox.initial idx ticket base
  have bound (x : Fin n) : (s.paths.get x).length≤(NativePassiveDeltas.leaves g).log2 := by
    have read : s.paths.get x=(NativeSoftBodyLightAddresses.prepare idx base)[NativePassiveDeltas.ordinal (ticket x)]?.getD [] :=
      Vector.getElem_ofFn x.isLt
    rw [read]
    exact NativeSoftBodyLightAddresses.depth idx base _
  change (∑x : Fin n,(s.paths.get x).length)+0≤_
  simpa using Finset.sum_le_sum (s:=(Finset.univ : Finset (Fin n))) (fun x _ => bound x)

theorem observed (body : Fin n→Option (Fin b)) (s : Shared n m b) (t : Target) (x : Fin n) (z : ℝ) (vote : Bool) :
    budget (dispatch body s t x z vote).children=budget s.children := by
  have unpriced : (deliver body s t (x,vote)).children=s.children := by
    unfold deliver
    dsimp only
    split <;> rfl
  unfold dispatch
  dsimp only
  split
  · rfl
  · split
    · rw [unpriced]
    · exact placed s.children t x z

theorem received (body : Fin n→Option (Fin b)) (s : Shared n m b) (t : Target)
    (test : Fin n→ℝ→Bool) (item : Option (Fin n × ℝ)) :
    budget (receive body s t test item).children=budget s.children := by
  cases item with
  | none => rfl
  | some pair => exact observed body s t pair.1 pair.2 _

theorem opening (body : Fin n→Option (Fin b)) (s : Shared n m b) (bin : NativeDonorBank.Bin n ℝ) (cap : NativeCuts.Cut ℝ)
    (region : NativeOwnerLedger.Interval) (test : Fin n→ℝ→Bool) :
    budget (NativeSoftBodyGrowingDelivery.opening body s bin cap region test).2.2.children=budget s.children := by
  let born := NativeSoftBodyInterleavedOwners.reserve s.owners bin.parent region
  let step := fun (w : Shared n m b) (x : Fin n) =>
    receive body w born.1 test ((bin.donor.key.get x).map (fun z=>(x,z)))
  have fold (xs : List (Fin n)) (w : Shared n m b) :
      budget (xs.foldl step w).children=budget w.children := by
    induction xs generalizing w with
    | nil => rfl
    | cons x xs ih => exact (ih (step w x)).trans (received body w born.1 test _)
  exact fold _ {s with owners:=born.2,children:=NativeSoftBodyChildInbox.reserve s.children}

theorem writes (s : State n) : s.written≤budget s := Nat.le_add_left _ _

end UndirectedSSSP.NativeSoftBodyChildPotential
