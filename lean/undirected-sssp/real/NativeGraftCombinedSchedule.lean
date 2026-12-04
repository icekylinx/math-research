import NativeGraftCombinedMetric
import NativeGraftSourceSchedule
import NativeGraftProjectedOrder

/-! The actual bank's stored physical hierarchy supplies every source.
The checked old-slot order is exactly its projected preorder, with the
single inert sentinel appended after all callback source buckets. -/
noncomputable section
set_option quotPrecheck false
namespace UndirectedSSSP.NativeGraftCombinedSchedule
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeShadowSeeds (seed back)
open NativeVariableCenters (Prepared)
open NativeAtomBank (Bank)
open NativeGraftSourceProgram (oldCount)
open NativeGraftScheduleCheck (lower)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s} {q : mask.Quotient}
  {limit : Nat} {p : Prepared q (seed q limit) (back q limit)} {index : NativeAtomCapIndex.Compiled q limit}
  {ε : ℝ≥0} (b : Bank q limit p index ε)

theorem actual (eps : 0<ε) : NativeGraftSourceSchedule.order b=
    (((NativeGraftCombinedMetric.order b).filterMap (lower (oldCount q) _)).map Fin.castSucc)++[Fin.last (oldCount q)] := by
  unfold NativeGraftSourceSchedule.order
  have perm : (NativeGraftSourceSchedule.oldOrder b).Perm (List.finRange (oldCount q)) :=
    NativeGraftScheduleCheck.projected _ (NativeGraftCombinedMetric.permutation b eps)
  rw [NativeGraftScheduleCheck.identity _ perm]
  rfl

theorem copies {A : Type*} (key : A→Fin (oldCount q)) (xs : List A) :
    NativeCertificateCopies.roster key xs (NativeGraftSourceSchedule.oldOrder b)=
      NativeCertificateCachedBills.shared (NativeGraftCombinedRoster.state b) (fun a => NativeGraftInnerSources.old q (key a)) xs :=
  NativeGraftProjectedOrder.roster_eq key (NativeGraftInnerSources.old q) (fun _ => rfl) xs _

end UndirectedSSSP.NativeGraftCombinedSchedule
