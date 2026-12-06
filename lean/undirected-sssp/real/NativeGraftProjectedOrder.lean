import NativeGraftScheduleCheck
import NativeCertificateCopies

/-! Projecting the physical DFS stream to old source slots preserves
every occurrence in a roster whose keys use that part of the namespace. -/
noncomputable section
namespace UndirectedSSSP.NativeGraftProjectedOrder
open NativeCertificateCopies (roster buckets)
open NativeGraftScheduleCheck (lower)
variable {n extra : Nat} {A : Type*}

theorem roster_eq (origin : A→Fin n) (lift : Fin n→Fin (n+extra)) (value : ∀x,(lift x).val=x.val)
    (xs : List A) (order : List (Fin (n+extra))) :
    roster origin xs (order.filterMap (lower n extra))=roster (lift ∘ origin) xs order := by
  have eq (x : Fin (n+extra)) (y : Fin n) (loc : lower n extra x=some y) : x=lift y :=
    Fin.ext (((NativeGraftScheduleCheck.lower_iff x y).mp loc).trans (value y).symm)
  have inj : Function.Injective lift := fun a b same => Fin.ext ((value a).symm.trans ((congrArg Fin.val same).trans (value b)))
  have atOld (y : Fin n) : (buckets (lift ∘ origin) xs).get (lift y)=(buckets origin xs).get y := by
    simp only [buckets,BusinessIndex.bucketed_at]
    apply List.filter_congr
    intro a _
    simp [Function.comp_def,inj.eq_iff]
  have empty (x : Fin (n+extra)) (absent : lower n extra x=none) :
      (buckets (lift ∘ origin) xs).get x=[] := by
    rw [buckets,BusinessIndex.bucketed_at,List.filter_eq_nil_iff]
    intro a _
    have diff : lift (origin a)≠x := by
      intro same
      have yes := (NativeGraftScheduleCheck.lower_iff x (origin a)).mpr ((congrArg Fin.val same).symm.trans (value _))
      rw [absent] at yes;contradiction
    simp [Function.comp_def,diff]
  induction order with
  | nil => rfl
  | cons x rest ih =>
    cases found : lower n extra x with
    | none => simpa [roster,found,empty x found] using ih
    | some y =>
      rw [List.filterMap_cons_some found]
      change (buckets origin xs).get y++roster origin xs (List.filterMap _ rest)=
        (buckets (lift ∘ origin) xs).get x++roster (lift ∘ origin) xs rest
      rw [ih,eq x y found,atOld]

end UndirectedSSSP.NativeGraftProjectedOrder
