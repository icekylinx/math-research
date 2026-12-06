import NativeColdPhysical

/-! Isolate the leaf interval of the first opening child using two actual
cut requests. Its old range yields a left remainder, the pivot's initial
child range, and a right remainder. All three are certified current
ranges of the one shared split--findmin bank. -/

noncomputable section
namespace UndirectedSSSP.NativeColdIntervals

open NativeSplitBlocks (Index next)
open NativeColdOffers (Handles Store Synced partition)
open NativeSplitScopes (Same Span)
open NativeSplitInvariant (Correct)
open NativeSplitBankLedger (credit)

structure Range (h : Nat) where
  first : Index h
  last : Index h
  ordered : first.val≤last.val

def Includes (r : Range h) (x : Index h) := r.first.val≤x.val ∧ x.val≤r.last.val
def Within (r sub : Range h) := r.first.val≤sub.first.val ∧ sub.last.val≤r.last.val

def isolate (s : Store A B h) (r : Range h) : Store A B h :=
  let left := partition s r.first
  match next r.last with
  | none => left
  | some upper => partition left upper

def after (cuts : Index h → Prop) (r : Range h) : Index h → Prop :=
  let left := NativeSplitScopes.insert cuts r.first
  match next r.last with
  | none => left
  | some upper => NativeSplitScopes.insert left upper

theorem actual {slots : Handles A h} {s : Store A B h} {cuts : Index h → Prop} (ready : Synced slots s)
    (valid : Correct 3 h s.bank cuts) (r : Range h) :
    Synced slots (isolate s r) ∧ Correct 3 h (isolate s r).bank (after cuts r) := by
  obtain ⟨one,middle⟩ := NativeColdOffers.split ready valid r.first
  cases join_ : next r.last with
  | none => simpa [isolate,after,join_] using And.intro one middle
  | some b => simpa [isolate,after,join_] using NativeColdOffers.split one middle b

theorem paid (s : Store A B h) (r : Range h) :
    (isolate s r).work+credit 3 h (isolate s r).bank≤s.work+credit 3 h s.bank+20 := by
  have one (t : Store A B h) (i : Index h) : (partition t i).work+credit 3 h (partition t i).bank≤t.work+credit 3 h t.bank+10 := by
    have out := NativeSplitBankLedger.cut_paid 3 h t.bank i
    change t.work+(NativeSplitBank.cut 3 h t.bank i).work+credit 3 h (NativeSplitBank.cut 3 h t.bank i).state≤_
    omega
  have l := one s r.first
  cases join_ : next r.last with
  | none => simp only [isolate,join_];omega
  | some b =>
    have r := one (partition s r.first) b
    simp only [isolate,join_];omega

theorem relation {cuts : Index h → Prop} (r : Range h) (x y : Index h) :
    Same (after cuts r) x y ↔ Same cuts x y ∧ (r.first.val≤x.val ↔ r.first.val≤y.val) ∧
      (r.last.val<x.val ↔ r.last.val<y.val) := by
  by_cases exists_ : r.last.val+1<2^h
  · let j : Index h := ⟨r.last.val+1,exists_⟩
    rw [after,show next r.last=some j from dite_eq_left exists_,NativeSplitScopes.added,NativeSplitScopes.added]
    exact and_assoc
  · rw [after,show next r.last=none from dite_eq_right exists_,NativeSplitScopes.added]
    have none (z : Index h) : ¬r.last.val<z.val := fun lt => exists_ (Nat.lt_of_le_of_lt lt z.isLt)
    simp [none]

def left (r child : Range h) (different : r.first.val<child.first.val) : Range h :=
  ⟨r.first,⟨child.first.val-1,(Nat.sub_le ..).trans_lt child.first.isLt⟩,by change r.first.val≤child.first.val-1;omega⟩

def right (r child : Range h) (different : child.last.val<r.last.val) : Range h :=
  ⟨⟨child.last.val+1,Nat.lt_of_le_of_lt different r.last.isLt⟩,r.last,different⟩

private theorem at_member {cuts : Index h → Prop} {r : Range h} (live : Span cuts r.first r.last)
    {x : Index h} (inside : Includes r x) (y : Index h) : Same cuts x y ↔ Includes r y := by
  have within := (live x).mpr inside
  exact ⟨fun yes => (live _).mp (NativeSplitScopes.compose within yes),
    fun yes => NativeSplitScopes.compose (NativeSplitScopes.reverse within) ((live _).mpr yes)⟩

theorem pivot {cuts : Index h → Prop} (r child : Range h) (live : Span cuts r.first r.last) (sub : Within r child) :
    Span (after cuts child) child.first child.last := by
  intro y
  rw [relation,at_member live (x:=child.first) ⟨sub.1,child.ordered.trans sub.2⟩]
  unfold Includes
  have a := sub.1;have b := sub.2;have c := child.ordered
  omega

theorem before {cuts : Index h → Prop} (r child : Range h) (live : Span cuts r.first r.last) (sub : Within r child)
    (lt : r.first.val<child.first.val) : Span (after cuts child) (left r child lt).first (left r child lt).last := by
  intro y
  change Same (after cuts child) r.first y ↔ r.first.val≤y.val ∧ y.val≤child.first.val-1
  rw [relation,live]
  have a := sub.1;have b := sub.2;have c := child.ordered
  omega

theorem later {cuts : Index h → Prop} (r child : Range h) (live : Span cuts r.first r.last) (sub : Within r child)
    (lt : child.last.val<r.last.val) : Span (after cuts child) (right r child lt).first (right r child lt).last := by
  intro y
  let j := (right r child lt).first
  have value : j.val=child.last.val+1 := rfl
  have inside : Includes r j := ⟨(sub.1.trans child.ordered).trans (Nat.le_succ _),lt⟩
  change Same (after cuts child) j y ↔ j.val≤y.val ∧ y.val≤r.last.val
  rw [relation,at_member live inside]
  unfold Includes
  have a := sub.1;have c := child.ordered
  omega

theorem outside {cuts : Index h → Prop} (r child : Range h) (live : Span cuts r.first r.last)
    (separate : r.last.val<child.first.val ∨ child.last.val<r.first.val) :
    Span (after cuts child) r.first r.last := by
  intro x
  rw [relation,live]
  have a := r.ordered;have b := child.ordered
  rcases separate with low|high <;> omega

end UndirectedSSSP.NativeColdIntervals
