import NativeSoftBodyPacketAncestry
import NativeColdRegistration

/-! Two actual sites share an initial chain of packet numbers. Distinct
packed child subtrees occupy disjoint compiler preorder intervals. -/
namespace UndirectedSSSP.NativeSoftBodyPacketPrefix
open NativeColdRegistration (Valid)
open NativeColdGeometry (View)
open NativeSoftBodyPacketAncestry (packets signs)
open NativeClockBlueprint (size)
open MarkTree (Site)

structure Sorted (path : X→List Nat) (lo hi : Nat) : Prop where
  bound : ∀x i,i∈path x → lo≤i ∧ i<hi
  shared : ∀x y i j,i∈path x → i∈path y → j∈path y → j≤i → j∈path x

private theorem joined {f : X→List Nat} {g : Y→List Nat} (a : Sorted f lo m) (b : Sorted g m hi)
    (lower : lo≤m) (upper : m≤hi) : Sorted (Sum.elim f g) lo hi := by
  constructor
  · intro x i member
    cases x with
    | inl x => exact ⟨(a.bound x i member).1,(a.bound x i member).2.trans_le upper⟩
    | inr x => exact ⟨lower.trans (b.bound x i member).1,(b.bound x i member).2⟩
  · intro x y i j one two three order
    cases x with
    | inl x =>
      cases y with
      | inl y => exact a.shared x y i j one two three order
      | inr y => exact False.elim (not_le_of_gt (a.bound x i one).2 (b.bound y i two).1)
    | inr x =>
      cases y with
      | inl y => exact False.elim (not_le_of_gt (a.bound y i two).2 (b.bound x i one).1)
      | inr y => exact b.shared x y i j one two three order

private theorem cons {id hi : Nat} {f : X→List Nat} (a : Sorted f (id+1) hi) (room : id<hi) :
    Sorted (fun x => id::f x) id hi := by
  constructor
  · intro x i member
    rcases List.mem_cons.mp member with rfl|later
    · exact ⟨le_rfl,room⟩
    · exact ⟨(Nat.le_succ _).trans (a.bound x i later).1,(a.bound x i later).2⟩
  · intro x y i j one two three order
    rcases List.mem_cons.mp three with rfl|after_
    · exact List.mem_cons_self
    · rcases List.mem_cons.mp one with rfl|seen
      · have := (a.bound y j after_).1;omega
      · rcases List.mem_cons.mp two with rfl|also
        · have := (a.bound x i seen).1;omega
        · exact List.mem_cons_of_mem _ (a.shared x y _ _ seen also after_ order)

private def branch : Site (.join l w r) → Sum (Site l) (Site r)
  | .left x => .inl x
  | .right y => .inr y

theorem actual {read : Nat→Option A} {reserve : Nat→ℝ} (v : View A tag t) (id pos : Nat)
    (ok : Valid read reserve id pos v) : Sorted (packets v) id (id+size t) := by
  induction v generalizing id pos with
  | quiet => exact ⟨by simp [packets,signs],by simp [packets,signs]⟩
  | real => exact ⟨by simp [packets,signs],by simp [packets,signs]⟩
  | @clock mode l r w pos_ rad num band left right il ir =>
    obtain rfl := ok.1
    have a := il (num+1) pos ok.2.2.2.2.1
    have b := ir (num+1+size l) _ ok.2.2.2.2.2
    have full := cons (joined a b (by omega) (by omega)) (by omega)
    have basic (x : Site (.join l w r)) : packets (View.clock (p:=mode) _ pos_ rad num band left right) x=
        num::Sum.elim (packets left) (packets right) (branch x) := by cases x <;> rfl
    have end_ : num+size (.join l w r)=num+1+size l+size r := by simp [size];omega
    rw [end_,funext basic]
    exact ⟨fun x => full.bound (branch x),fun x y => full.shared (branch x) (branch y)⟩
  | @share l r w num band left right il ir =>
    have a := il (id+1) pos ok.2.2.1
    have b := ir (id+1+size l) _ ok.2.2.2
    have full := joined a b (by omega) (by omega)
    have basic (x : Site (.join l w r)) : packets (View.share _ num band left right) x=
        Sum.elim (packets left) (packets right) (branch x) := by cases x <;> rfl
    have end_ : id+size (.join l w r)=id+1+size l+size r := by simp [size];omega
    rw [end_,funext basic]
    exact ⟨fun x i h => ⟨(Nat.le_succ _).trans (full.bound (branch x) i h).1,(full.bound (branch x) i h).2⟩,
      fun x y => full.shared (branch x) (branch y)⟩

end UndirectedSSSP.NativeSoftBodyPacketPrefix
