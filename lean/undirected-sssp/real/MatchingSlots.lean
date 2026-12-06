import MatchingBatches
import FiniteMetric
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Nodup
import Mathlib.Data.Finset.Prod

/-! Splitting incoming and outgoing request incidences into consecutive
chunks. The pair of within-chunk offsets gives a deterministic matching
batch, with at most d squared batches and degree at most d per clone. -/
namespace UndirectedSSSP.MatchingSlots
open Finset MatchingBatches
variable {n m : Nat}
abbrev Id (m : Nat) := Fin m
abbrev Site (n : Nat) := Fin n
abbrev Clone (n : Nat) := Sum (Fin n × Nat) (Fin n × Nat)

def row (f : Id m → Site n) (v : Site n) := (List.finRange m).filter (fun e => decide (f e=v))
def position (f : Id m → Site n) (e : Id m) := (row f (f e)).idxOf e
def chunk (d : Nat) (f : Id m → Site n) (e : Id m) := (f e,position f e/d)
def slot (d : Nat) (f : Id m → Site n) (e : Id m) := position f e%d

theorem self (f : Id m → Site n) (e : Id m) : e∈row f (f e) :=
  List.mem_filter.mpr ⟨FiniteMetric.member_range _,by simp⟩

theorem different {d : Nat} {f : Id m → Site n} {e k : Id m}
    (same : chunk d f e=chunk d f k) (offset : slot d f e=slot d f k) : e=k := by
  obtain ⟨v,group⟩ := Prod.mk.inj same
  have h := Nat.div_add_mod (position f e) d
  have h' := Nat.div_add_mod (position f k) d
  change position f e%d=position f k%d at offset
  have eq : position f e=position f k := by rw [←h,←h',group,offset]
  have both : e∈row f (f k) := v ▸ self f e
  change (row f (f e)).idxOf e = (row f (f k)).idxOf k at eq
  rw [v] at eq
  exact (List.idxOf_inj both).mp eq

def left (d : Nat) (f : Id m → Site n) (e : Id m) : Clone n := .inl (chunk d f e)
def right (d : Nat) (f : Id m → Site n) (e : Id m) : Clone n := .inr (chunk d f e)
def batch (d : Nat) (l r : Id m → Site n) (e : Id m) := d*slot d l e+slot d r e

theorem batch_range (d : Nat) (pos : 0<d) (l r : Id m → Site n) (e : Id m) :
    batch d l r e < d*d := by
  have h : slot d l e<d := Nat.mod_lt _ pos
  have t : slot d r e<d := Nat.mod_lt _ pos
  calc
    _ < d*(slot d l e+1) := by unfold batch;rw [Nat.mul_succ];omega
    _ ≤ _ := Nat.mul_le_mul_left _ h

theorem same_batch {d : Nat} (pos : 0<d) {l r : Id m → Site n} {e k : Id m}
    (same : batch d l r e=batch d l r k) :
    slot d l e=slot d l k ∧ slot d r e=slot d r k := by
  have unpack (e : Id m) : batch d l r e/d=slot d l e ∧ batch d l r e%d=slot d r e := by
    have small : slot d r e<d := Nat.mod_lt _ pos
    simp [batch,Nat.mul_add_div pos,Nat.div_eq_of_lt small,Nat.mul_add_mod,Nat.mod_eq_of_lt small]
  exact ⟨(unpack _).1.symm.trans ((congrArg (·/d) same).trans (unpack _).1),
    (unpack _).2.symm.trans ((congrArg (·%d) same).trans (unpack _).2)⟩

theorem side_degree (f : Id m → Site n) (d : Nat) (pos : 0<d) (es : Finset (Id m))
    (c : Site n × Nat) : (es.filter (fun e => chunk d f e=c)).card≤d := by
  have h := card_le_card_of_injOn (s := es.filter (fun e => chunk d f e=c)) (t := range d)
    (slot d f) (fun e _ => mem_range.mpr (Nat.mod_lt _ pos)) (by
      intro e he k hk eq
      exact different ((mem_filter.mp he).2.trans (mem_filter.mp hk).2.symm) eq)
  simpa using h

theorem degree (d : Nat) (pos : 0<d) (l r : Id m → Site n) (es : Finset (Id m)) :
    degreeBound es (left d l) (right d r) d := by
  intro c
  cases c with
  | inl u => simpa [incident,left,right] using side_degree l d pos es u
  | inr u => simpa [incident,left,right] using side_degree r d pos es u

theorem matching (d : Nat) (pos : 0<d) (l r : Id m → Site n) (es : Finset (Id m)) (j : Nat) :
    degreeBound (es.filter (fun e => batch d l r e=j)) (left d l) (right d r) 1 := by
  intro c
  apply Finset.card_le_one.mpr
  intro e he k hk
  obtain ⟨a,ca⟩ := mem_filter.mp he
  obtain ⟨b,cb⟩ := mem_filter.mp hk
  have offsets := same_batch pos ((mem_filter.mp a).2.trans (mem_filter.mp b).2.symm)
  cases c with
  | inl u =>
    simp [left,right] at ca cb
    exact different (ca.trans cb.symm) offsets.1
  | inr u =>
    simp [left,right] at ca cb
    exact different (ca.trans cb.symm) offsets.2


def oneSide (d : Nat) (f : Id m → Site n) : Finset (Site n × Nat) :=
  univ.biUnion (fun v => (range ((row f v).length/d+1)).image (fun j => (v,j)))

theorem present (d : Nat) (f : Id m → Site n) (e : Id m) : chunk d f e∈oneSide d f := by
  refine mem_biUnion.mpr ⟨f e,mem_univ _,mem_image.mpr ⟨position f e/d,mem_range.mpr ?_,rfl⟩⟩
  exact Nat.lt_succ_of_le (Nat.div_le_div_right (List.idxOf_le_length (a := e)))

theorem row_card (f : Id m → Site n) (v : Site n) :
    (row f v).length=((univ : Finset (Id m)).filter (fun e => f e=v)).card := by
  have nd : (row f v).Nodup := (List.nodup_finRange m).filter _
  rw [←List.toFinset_card_of_nodup nd]
  congr 1
  ext e
  simp [row,FiniteMetric.member_range]

theorem sum_rows (f : Id m → Site n) : univ.sum (fun v => (row f v).length)=m := by
  simp only [row_card]
  simpa using sum_card_fiberwise_eq_card_filter (univ : Finset (Id m)) (univ : Finset (Site n)) f

theorem clone_count (f : Id m → Site n) (d : Nat) (pos : 0<d) : (oneSide d f).card ≤ n+m/d := by
  let size := fun (v : Site n) => (row f v).length
  have sum := sum_rows f
  have full : (univ.sum (fun v => size v/d))*d ≤ m := by
    rw [Finset.sum_mul]
    exact (sum_le_sum fun v _ => Nat.div_mul_le_self (size v) d).trans_eq sum
  have room := (Nat.le_div_iff_mul_le pos).mpr full
  have each (v : Site n) : ((range (size v/d+1)).image (fun j => (v,j))).card ≤ size v/d+1 :=
    (Finset.card_image_le).trans_eq (card_range _)
  calc
    _ ≤ univ.sum (fun v => ((range (size v/d+1)).image (fun j => (v,j))).card) := card_biUnion_le
    _ ≤ _ := (sum_le_sum (fun v _ => each v)).trans (by simpa [sum_add_distrib,Nat.add_comm] using
      (Nat.add_le_add_right room n))

def vertices (d : Nat) (l r : Id m → Site n) : Finset (Clone n) :=
  (oneSide d l).image Sum.inl ∪ (oneSide d r).image Sum.inr

theorem all_vertices (d : Nat) (l r : Id m → Site n) (e : Id m) :
    left d l e∈vertices d l r ∧ right d r e∈vertices d l r :=
  ⟨mem_union_left _ (mem_image.mpr ⟨_,present d l e,rfl⟩),
   mem_union_right _ (mem_image.mpr ⟨_,present d r e,rfl⟩)⟩

theorem vertex_bound (d : Nat) (pos : 0<d) (l r : Id m → Site n) :
    (vertices d l r).card ≤ 2*(n+m/d) := by
  have h := Finset.card_union_le ((oneSide d l).image (Sum.inl : _ → Clone n))
    ((oneSide d r).image Sum.inr)
  refine h.trans ?_
  rw [two_mul]
  apply Nat.add_le_add
  · exact Finset.card_image_le.trans (clone_count l d pos)
  · exact Finset.card_image_le.trans (clone_count r d pos)

/-- Each incidence emits its old counter and advances that site's integer
register. Both sides of each original request run this same one-pass scan. -/
def emit (f : Id m → Site n) (counter : Site n → Nat) : List (Id m) → List (Id m × Nat)
  | [] => []
  | e::es => (e,counter (f e)) :: emit f (fun v => counter v + if f e=v then 1 else 0) es

theorem emit_length (f : Id m → Site n) (counter : Site n → Nat) (es : List (Id m)) :
    (emit f counter es).length=es.length := by
  induction es generalizing counter with
  | nil => rfl
  | cons _ _ ih => simp [emit,ih]

theorem at_prefix (f : Id m → Site n) (counter : Site n → Nat) (pre rest : List (Id m)) (e : Id m) :
    (e,counter (f e)+(pre.filter fun j => decide (f j=f e)).length) ∈ emit f counter (pre++e::rest) := by
  induction pre generalizing counter with
  | nil => simp [emit]
  | cons a xs ih =>
    let next := fun v => counter v + if f a=v then 1 else 0
    have later := ih next
    apply List.mem_cons_of_mem
    by_cases eq : f a=f e <;> simpa [next,eq,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using later

theorem emitted_position (f : Id m → Site n) (e : Id m) :
    (e,position f e)∈emit f (fun _ => 0) (List.finRange m) := by
  obtain ⟨pre,rest,eq⟩ := List.append_of_mem (FiniteMetric.member_range e)
  have no : e∉pre := by
    have nd := List.nodup_finRange m
    rw [eq] at nd
    exact fun earlier => (List.nodup_append.mp nd).2.2 e earlier e List.mem_cons_self rfl
  have absent : e ∉ pre.filter (fun j => decide (f j=f e)) := fun h => no (List.mem_filter.mp h).1
  have offset : position f e=(pre.filter fun j => decide (f j=f e)).length := by
    simp [position,row,eq,List.idxOf_append_of_notMem absent]
  rw [offset,eq]
  simpa using at_prefix f (fun _ => 0) pre rest e

end UndirectedSSSP.MatchingSlots
