import NativeMemoryVolume

/-! Occurrence-sensitive volume bounds for the direct-address buckets and
the filtered expansion loops used by the memory compiler. -/

noncomputable section
namespace UndirectedSSSP.NativeBucketVolume

theorem bucket_mass {X : Type*} {b : Nat} (key : X → Option (Fin b)) (xs : List X) :
    ((List.finRange b).map (fun i => ((BusinessIndex.bucketed key xs).get i).length)).sum≤xs.length := by
  let kept := xs.filter fun x => (key x).isSome
  have total : ∀x∈kept,∃i,key x=some i := by
    intro x hx
    have found := (List.mem_filter.mp hx).2
    cases h : key x with
    | none => simp [h] at found
    | some i => exact ⟨i,rfl⟩
  have same (i : Fin b) : (BusinessIndex.bucketed key xs).get i=(BusinessIndex.bucketed key kept).get i := by
    rw [BusinessIndex.bucketed_at,BusinessIndex.bucketed_at]
    unfold kept
    rw [List.filter_filter]
    apply List.filter_congr
    intro x _
    cases h : key x <;> simp [h]
  have all := (NativeGraftEnumeration.bucket_inventory key kept total).length_eq
  simp only [List.length_flatMap] at all
  simp_rw [same]
  exact all.le.trans (List.length_filter_le ..)

theorem filtered_expansion {X Y : Type*} (xs : List X) (f : X → List Y)
    (p : X → Bool) (r : Y → Bool) (cap : Nat)
    (bound : ∀x∈xs,(f x).length≤cap)
    (same : ∀x∈xs,∀y∈f x,r y=p x) :
    ((xs.flatMap f).filter r).length≤(xs.filter p).length*cap := by
  induction xs with
  | nil => simp
  | cons x tail ih =>
    have rest := ih (fun a ha => bound a (by simp [ha]))
      (fun a ha y hy => same a (by simp [ha]) y hy)
    have selected : (f x).filter r=if p x then f x else [] := by
      cases hp : p x with
      | false =>
        simp only [Bool.false_eq_true,ite_false]
        apply List.filter_eq_nil_iff.mpr
        intro y hy
        rw [same x (by simp) y hy,hp]
        decide
      | true =>
        simp only [ite_true]
        apply List.filter_eq_self.mpr
        intro y hy
        exact (same x (by simp) y hy).trans hp
    have first := bound x (by simp)
    rw [List.flatMap_cons,List.filter_append,selected,List.length_append,List.filter_cons]
    cases hp : p x <;> simp only [hp,ite_true,Bool.false_eq_true,ite_false,List.length_nil,
      Nat.zero_add,List.length_cons,Nat.add_mul,Nat.one_mul] <;> omega

end UndirectedSSSP.NativeBucketVolume
