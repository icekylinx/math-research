import NativeCertificateTour

/-! Splicing a disjoint child preorder into the successor array at the
actual joining endpoint reads one existing pointer and writes two.
The new tail is the child tail exactly when that old pointer was null. -/

namespace UndirectedSSSP.NativeCertificateSplice
open NativeCertificateTrace (Trace)
variable {A : Type*}

def beginAt (xs : List A) (k : Option A) : Option A :=
  match xs with
  | [] => k
  | a::_ => some a

def Chain (get : A→Option A) : List A → Option A → Prop
  | [],_ => True
  | x::xs,k => get x=beginAt xs k ∧ Chain get xs k

theorem begin_append (xs ys : List A) (k : Option A) : beginAt (xs++ys) k=beginAt xs (beginAt ys k) := by
  cases xs <;> rfl

theorem chain_append (get : A→Option A) (xs ys : List A) (k : Option A) :
    Chain get (xs++ys) k ↔ Chain get xs (beginAt ys k) ∧ Chain get ys k := by
  induction xs with
  | nil => simp [Chain]
  | cons x xs ih => simp only [List.cons_append,Chain,begin_append,ih,and_assoc]

theorem transfer {p q : A→Option A} {xs : List A} {k : Option A} (h : Chain p xs k)
    (same : ∀x∈xs,q x=p x) : Chain q xs k := by
  induction xs with
  | nil => trivial
  | cons x xs ih => exact ⟨(same x List.mem_cons_self).trans h.1,ih h.2 (fun a ha => same a (List.mem_cons_of_mem _ ha))⟩

private theorem insert_at [DecidableEq A] (x : A) (pre child suffix : List A) (fresh : x∉pre) :
    Trace.insertAfter x child (pre++x::suffix)=pre++x::(child++suffix) := by
  induction pre with
  | nil => simp [Trace.insertAfter]
  | cons a as ih =>
    have diff : x≠a := fun eq => fresh (eq ▸ List.mem_cons_self)
    have gone : x∉as := fun hx => fresh (List.mem_cons_of_mem _ hx)
    simp [Trace.insertAfter,Ne.symm diff,ih gone]

def readout (get : A→Option A) : Nat → Option A → List A
  | 0,_ => []
  | _+1,none => []
  | k+1,some x => x::readout get k (get x)

-- The read traversal is bounded by the supplied output length.
theorem readout_exact (get : A→Option A) (xs : List A) (h : Chain get xs none) :
    readout get xs.length (beginAt xs none)=xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change x::readout get xs.length (get x)=x::xs
    rw [h.1,ih h.2]

structure Ends (A : Type*) where
  first : A
  last : A

structure Represents (get : A→Option A) (xs : List A) (ends : Ends A) : Prop where
  front : beginAt xs none=some ends.first
  back : xs.getLast?=some ends.last
  links : Chain get xs none

def spliceGet [DecidableEq A] (p : A→Option A) (a : A) (child : Ends A) (x : A) : Option A :=
  if x=child.last then p a else if x=a then some child.first else p x

def spliceEnds (old : A→Option A) (a : A) (parent child : Ends A) : Ends A :=
  ⟨parent.first,if (old a).isNone then child.last else parent.last⟩

private theorem last_append (xs : List A) (b : A) (bs : List A) : (xs++b::bs).getLast?=(b::bs).getLast? := by
  rw [List.getLast?_append]
  cases eq : (b::bs).getLast? with
  | some v => rfl
  | none => exact False.elim (List.cons_ne_nil _ _ (List.getLast?_eq_none_iff.mp eq))

theorem splice [DecidableEq A] {p : A→Option A} {main child : List A} {m c : Ends A}
    (ma : Represents p main m) (ch : Represents p child c) (clean : (main++child).Nodup)
    (a : A) (here : a∈main) :
    Represents (spliceGet p a c) (Trace.insertAfter a child main) (spliceEnds p a m c) := by
  obtain ⟨pre,suffix,rfl,fresh⟩ := List.eq_append_cons_of_mem here
  obtain ⟨beforeLast,childLast⟩ := List.getLast?_eq_some_iff.mp ch.back
  let q := spliceGet p a c
  have portions := List.nodup_append.mp clean
  have apart (x : A) (hm : x∈pre++a::suffix) (hc : x∈child) : False := portions.2.2 x hm x hc rfl
  have tailIn : c.last∈child := childLast ▸ List.mem_append_right _ (List.mem_singleton_self _)
  have ah : a∈pre++a::suffix := List.mem_append_right _ List.mem_cons_self
  have ne : a≠c.last := fun eq => apart a ah (eq ▸ tailIn)
  have joint := (chain_append p pre (a::suffix) none).mp ma.links
  have anchor : p a=beginAt suffix none := joint.2.1
  have right : Chain q suffix none := transfer joint.2.2 (by
    intro x hx
    have mem := List.mem_append_right pre (List.mem_cons_of_mem a hx)
    have neq : x≠a := fun eq => (List.nodup_cons.mp (List.nodup_append.mp portions.1).2.1).1 (eq ▸ hx)
    have neqLast : x≠c.last := fun eq => apart x mem (eq ▸ tailIn)
    simp [q,spliceGet,neq,neqLast])
  have left : Chain q pre (some a) := transfer joint.1 (by
    intro x hx
    have mem := List.mem_append_left (a::suffix) hx
    have neq : x≠a := fun eq => fresh (eq ▸ hx)
    have neqLast : x≠c.last := fun eq => apart x mem (eq ▸ tailIn)
    simp [q,spliceGet,neq,neqLast])
  have childSplit : Chain p beforeLast (some c.last) := ((chain_append p beforeLast [c.last] none).mp (childLast ▸ ch.links)).1
  have childReady : Chain q child (beginAt suffix none) := by
    rw [childLast,chain_append]
    refine ⟨transfer childSplit ?_,?_⟩
    · intro x hx
      have belongs : x∈child := childLast ▸ List.mem_append_left _ hx
      have neq : x≠a := fun eq => apart a ah (eq ▸ belongs)
      have tailFresh : c.last∉beforeLast := fun hp => (List.nodup_append.mp (childLast ▸ portions.2.1)).2.2 _ hp _ (List.mem_singleton_self _) rfl
      have neqLast : x≠c.last := fun eq => tailFresh (eq ▸ hx)
      simp [q,spliceGet,neqLast,neq]
    · exact ⟨by simpa [q,spliceGet,beginAt] using anchor,trivial⟩
  rw [insert_at _ _ _ _ fresh]
  constructor
  · cases pre with
    | cons u us => exact ma.front
    | nil => exact ma.front
  · cases suffix with
    | nil =>
      have empty : p a=none := anchor
      have eq : pre++a::(child++[])=(pre++[a]++beforeLast)++[c.last] := by simp [childLast,List.append_assoc]
      rw [eq,last_append]
      simp [spliceEnds,empty]
    | cons b bs =>
      have nonempty : p a=some b := anchor
      have same : (pre++a::(child++b::bs)).getLast?=(pre++a::b::bs).getLast? := by
        have e₁ : pre++a::(child++b::bs)=(pre++[a]++child)++b::bs := by simp [List.append_assoc]
        have e₂ : pre++a::b::bs=(pre++[a])++b::bs := by simp
        rw [e₁,e₂,last_append,last_append]
      simpa [spliceEnds,nonempty] using same.trans ma.back
  · apply (chain_append q pre (a::(child++suffix)) none).mpr
    refine ⟨left,?_,(chain_append q child suffix none).mpr ⟨childReady,right⟩⟩
    have first : beginAt child (beginAt suffix none)=some c.first := by
      cases child with
      | nil => have impossible : (none : Option A)=some c.first := ch.front; cases impossible
      | cons x xs => exact ch.front
    simpa [q,spliceGet,ne,begin_append] using first.symm

end UndirectedSSSP.NativeCertificateSplice
