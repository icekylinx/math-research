import NativeAssignedRegularRequests
import NativePlateauHosts

/-! The LCA of the normalized native hierarchy is the representative
of the binary LCA's equal-unit plateau. It is the least surviving
container that holds both old sites. -/
noncomputable section
namespace UndirectedSSSP.NativeAssignedFlatLCA
open NativeCappedForest (ClockTree)
open NativeVirtualRosters (lca)
open NativePlateauHosts (promote)
open AffordablePlacement (Container highest front)
open BarrierOrder (HeightOrdered)
open MarkTree (Site)
variable {t : ClockTree}

theorem bound (shape : HeightOrdered t) (x y : Site t) (d : Container t)
    (one : d.Holds x) (two : d.Holds y) : (lca x y).height≤d.height := by
  induction t with
  | vertex => cases d;cases x;cases y;exact le_rfl
  | join l w r il ir =>
    cases d with
    | here => exact Container.height_le shape _
    | left d =>
      cases x with
      | right => contradiction
      | left x => cases y with
        | right => contradiction
        | left y => exact il shape.2.2.1 x y d one two
    | right d =>
      cases x with
      | left => contradiction
      | right x => cases y with
        | left => contradiction
        | right y => exact ir shape.2.2.2 x y d one two

abbrev Node (t : ClockTree) := {d : Container t // promote d=d}

def joint (shape : HeightOrdered t) (x y : Site t) : Node t := by
  let c := lca x y
  have inside : c.Holds x := (NativeAssignedRegularRequests.ends x y).1
  refine ⟨promote c,?_⟩
  calc
    promote (promote c)=highest (promote c).height x :=
      NativePlateauHosts.highest_at shape _ x (NativePlateauHosts.holds _ _ inside)
    _=highest c.height x := congrArg (fun h => highest h x) (NativePlateauHosts.retained c)
    _=promote c := (NativePlateauHosts.highest_at shape c x inside).symm

theorem endpoints (shape : HeightOrdered t) (x y : Site t) :
    (joint shape x y).val.Holds x ∧ (joint shape x y).val.Holds y :=
  ⟨NativePlateauHosts.holds _ _ (NativeAssignedRegularRequests.ends x y).1,
   NativePlateauHosts.holds _ _ (NativeAssignedRegularRequests.ends x y).2⟩

theorem priced (shape : HeightOrdered t) (x y : Site t) :
    (joint shape x y).val.height=(lca x y).height := NativePlateauHosts.retained _

theorem least (shape : HeightOrdered t) (x y : Site t) (d : Node t)
    (one : d.val.Holds x) (two : d.val.Holds y) : (joint shape x y).val.Nested d.val := by
  have fits := (priced shape x y).le.trans (bound shape x y d.val one two)
  have h := AffordablePlacement.highest_contains d.val.height x _ (endpoints shape x y).1 fits
  rwa [←NativePlateauHosts.highest_at shape d.val x one,d.property] at h

theorem earlier (shape : HeightOrdered t) (x y : Site t) :
    front (joint shape x y).val≤front (lca x y) := by
  by_cases same : lca x y=(joint shape x y).val
  · rw [same]
  · exact (AffordablePlacement.nested_strict (NativePlateauHosts.contains _) same).1.le

end UndirectedSSSP.NativeAssignedFlatLCA
