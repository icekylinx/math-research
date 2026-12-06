import NativeOrdinaryQueryRegions
import NativeCappedPartitionStep

/-! Once isolated, a packet remains a union of current components under every later split. -/
noncomputable section
namespace UndirectedSSSP.NativeOrdinaryPacketFences
open NativeColdIntervals (Range Includes Within)
open NativeSplitBlocks (Index)
open NativeSplitScopes (Same)

def Sealed (area : Range h) (mask : Index h→Prop) := ∀x y,Includes area x→Same mask x y→Includes area y

theorem cut (r : Range h) (mask : Index h→Prop) : Sealed r (NativeColdIntervals.after mask r) := by
  intro x y inside same
  obtain ⟨_,first,last⟩ := (NativeColdIntervals.relation r x y).mp same
  exact ⟨first.mp inside.1,le_of_not_gt (fun outside => (not_lt_of_ge inside.2) (last.mpr outside))⟩

theorem preserved {r : Range h} {mask : Index h→Prop} (prior : Sealed r mask) (sub : Range h) :
    Sealed r (NativeColdIntervals.after mask sub) := by
  intro x y inside same
  exact prior x y inside ((NativeColdIntervals.relation sub x y).mp same).1

theorem masked (d : NativeColdPivot.Directory h k) (sel : Option (NativeColdPivot.Pivot A h k))
    {r : Range h} {mask : Index h→Prop} (prior : Sealed r mask) :
    Sealed r (NativeColdPivot.mask mask d sel) := by
  cases sel with
  | none => exact prior
  | some p => exact preserved prior _

theorem query (depth : Nat) (bank : NativeSplitBank.Bank depth h) (mask : Index h→Prop)
    (registry : NativeSplitInvariant.Correct depth h bank mask)
    (area request : Range h) (inside : Within area request) (protected_ : Sealed area mask) :
    Includes area (NativeSplitBank.query depth h bank request.first request.last).state.1 := by
  obtain ⟨x,lower,upper,tied⟩ := NativeOrdinaryQueryRegions.reached depth h bank mask registry _ _ request.ordered
  exact protected_ x _ ⟨inside.1.trans lower,upper.trans inside.2⟩ tied

end UndirectedSSSP.NativeOrdinaryPacketFences
