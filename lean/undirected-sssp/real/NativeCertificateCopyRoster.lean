import NativeCertificateCopies
import NativeGroupedSlots

/-! Stable direct-address copy buckets preserve every occurrence, even
when multiple callbacks project to the same certificate endpoint.
Restricting a physical subtree or a front/rear group commutes with the
shared traversal; no new metric sort is required for those groups. -/

noncomputable section
set_option maxHeartbeats 1800000
namespace UndirectedSSSP.NativeCertificateCopyRoster
open NativeCertificateCopies (buckets roster in_bucket)
variable {A : Type*} {n : Nat}

private theorem filter_count [DecidableEq A] (xs : List A) (p : A→Bool) (a : A) :
    (xs.filter p).count a=if p a then xs.count a else 0 := by
  cases bit : p a
  · apply List.count_eq_zero.mpr
    simp [bit]
  · exact List.count_filter bit

theorem count [DecidableEq A] (origin : A→Fin n) (xs : List A) (order : List (Fin n))
    (distinct : order.Nodup) (a : A) :
    (roster origin xs order).count a=if origin a∈order then xs.count a else 0 := by
  induction order with
  | nil => simp [roster]
  | cons u rest ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp distinct
    change ((buckets origin xs).get u++roster origin xs rest).count a=_
    rw [List.count_append,ih tail]
    simp only [buckets,BusinessIndex.bucketed_at,filter_count,Option.some.injEq,decide_eq_true_eq]
    by_cases same : origin a=u <;> simp_all

theorem perm (origin : A→Fin n) (xs : List A) (order : List (Fin n))
    (distinct : order.Nodup) (covered : ∀a∈xs,origin a∈order) : (roster origin xs order).Perm xs := by
  classical
  apply List.perm_iff_count.mpr
  intro a
  rw [count origin xs order distinct a]
  by_cases present : a∈xs
  · exact ite_eq_left (covered a present)
  · simp [List.count_eq_zero.mpr present]

theorem length (origin : A→Fin n) (xs : List A) (order : List (Fin n))
    (distinct : order.Nodup) (covered : ∀a∈xs,origin a∈order) : (roster origin xs order).length=xs.length :=
  (perm origin xs order distinct covered).length_eq

theorem select (origin : A→Fin n) (xs : List A) (order : List (Fin n)) (keep : A→Bool) :
    roster origin (xs.filter keep) order=(roster origin xs order).filter keep := by
  have bucket (u : Fin n) : (buckets origin (xs.filter keep)).get u=((buckets origin xs).get u).filter keep := by
    simp only [buckets,BusinessIndex.bucketed_at,List.filter_filter]
    apply List.filter_congr
    intro a _
    exact Bool.and_comm ..
  induction order with
  | nil => rfl
  | cons u rest ih =>
    change (buckets origin (xs.filter keep)).get u++roster origin (xs.filter keep) rest=_
    rw [bucket,ih]
    exact (List.filter_append ..).symm

theorem restrict (origin : A→Fin n) (xs : List A) (order : List (Fin n)) (keep : Fin n→Bool) :
    roster origin xs (order.filter keep)=(roster origin xs order).filter (fun a => keep (origin a)) := by
  induction order with
  | nil => rfl
  | cons u rest ih =>
    have same (a : A) (inside : a∈(buckets origin xs).get u) : keep (origin a)=keep u :=
      congrArg keep ((in_bucket origin xs u a).mp inside).2
    have bucket : ((buckets origin xs).get u).filter (fun a => keep (origin a))=
        if keep u then (buckets origin xs).get u else [] := by
      cases bit : keep u
      · apply List.filter_eq_nil_iff.mpr
        intro a inside
        simp only [(same a inside).trans bit,Bool.false_eq_true,not_false_eq_true]
      · apply List.filter_eq_self.mpr
        intro a inside
        exact (same a inside).trans bit
    cases bit : keep u <;> simp only [List.filter_cons,bit,Bool.false_eq_true,ite_false,ite_true]
    · change roster origin xs (rest.filter keep)=_
      rw [ih]
      change _=((buckets origin xs).get u++roster origin xs rest).filter _
      rw [List.filter_append,bucket,bit]
      rfl
    · change (buckets origin xs).get u++roster origin xs (rest.filter keep)=_
      rw [ih]
      change _=((buckets origin xs).get u++roster origin xs rest).filter _
      rw [List.filter_append,bucket,bit]
      rfl

theorem ordered (origin : A→Fin n) (xs : List A) (order : List (Fin n)) (rank : Fin n→Nat)
    (inOrder : order.Pairwise (fun a b => rank a≤rank b)) :
    (roster origin xs order).Pairwise (fun a b => rank (origin a)≤rank (origin b)) := by
  apply List.pairwise_flatMap.mpr
  constructor
  · intro u _
    apply (List.pairwise_of_forall (R:=fun _ _ => True) (fun _ _ => trivial)).imp_of_mem
    intro a b ha hb _
    rw [((in_bucket origin xs u a).mp ha).2,((in_bucket origin xs u b).mp hb).2]
  · apply inOrder.imp
    intro u v before a ha b hb
    rwa [((in_bucket origin xs u a).mp ha).2,((in_bucket origin xs v b).mp hb).2]

structure Output (A : Type*) where
  values : List A
  reads : Nat
  writes : Nat

def scan (table : Vector (List A) n) : List (Fin n)→Output A
  | [] => ⟨[],0,0⟩
  | u::rest =>
    let block := table.get u
    let tail := scan table rest
    ⟨block++tail.values,1+tail.reads,block.length+tail.writes⟩

theorem scan_values (table : Vector (List A) n) (order : List (Fin n)) :
    (scan table order).values=order.flatMap table.get := by
  induction order with
  | nil => rfl
  | cons u rest ih => simp only [scan,ih,List.flatMap_cons]

theorem scan_work (table : Vector (List A) n) (order : List (Fin n)) :
    (scan table order).reads=order.length ∧ (scan table order).writes=(scan table order).values.length := by
  induction order with
  | nil => exact ⟨rfl,rfl⟩
  | cons u rest ih =>
    simp [scan,ih.1,ih.2,Nat.add_comm]

def run (origin : A→Fin n) (xs : List A) (order : List (Fin n)) : Output A :=
  let table := buckets origin xs
  let out := scan table order
  {out with writes:=n+xs.length+out.writes}

theorem values (origin : A→Fin n) (xs : List A) (order : List (Fin n)) :
    (run origin xs order).values=roster origin xs order := scan_values ..

theorem work (origin : A→Fin n) (xs : List A) (order : List (Fin n))
    (distinct : order.Nodup) (covered : ∀a∈xs,origin a∈order) :
    (run origin xs order).reads=order.length ∧ (run origin xs order).writes=n+2*xs.length := by
  have actual := scan_work (buckets origin xs) order
  have size : (scan (buckets origin xs) order).values.length=xs.length :=
    congrArg List.length (scan_values ..) |>.trans (length origin xs order distinct covered)
  refine ⟨actual.1,?_⟩
  change n+xs.length+(scan (buckets origin xs) order).writes=_
  rw [actual.2,size]
  omega

end UndirectedSSSP.NativeCertificateCopyRoster
