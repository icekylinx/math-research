import NativeCappedFinalRoster

/-! A saved local cache records a disjoint collection of cold ranges
and hot child memos. For a single child, projecting that collection
gives exactly one pending record or none after retirement. Changes on
disjoint children compose on the same shared physical store. -/

noncomputable section
namespace UndirectedSSSP.NativeCappedSpatial

open NativeColdIntervals (Range)
open NativeColdOrder (Acc Item)
open NativeCappedFinalRoster (Piece area raw)
open NativeCappedEffects (Band)
variable {A T M : Type} {zone : Range h} (bands : NativeColdBands.Children zone m)
variable (owns : Fin (m+1) → A → Prop)

def projected (i : Fin (m+1)) : Piece M m → List (Option M)
  | .cold l r _ => if l.val≤i.val ∧ i.val≤r.val then [none] else []
  | .hot j memo => if i=j then [some memo] else []

def read (xs : List (Piece M m)) (i : Fin (m+1)) := xs.flatMap (projected i)

theorem append (xs ys : List (Piece M m)) (i : Fin (m+1)) :
    read (xs++ys) i=read xs i++read ys i := List.flatMap_append ..

theorem empty (p : Piece M m) (i : Fin (m+1)) (outside : ¬area p i) : projected i p=[] := by
  cases p with
  | cold l r ord => exact ite_eq_right outside
  | hot j mem => exact ite_eq_right outside

def EqualAt (i : Fin (m+1)) (s t : Acc A T g h m M) :=
  t.opened.get i=s.opened.get i ∧ ∀x,owns i x → t.state.store.machine.finished x=s.state.store.machine.finished x

def Untouched (i : Fin (m+1)) (finished : A → Bool) := ∀a,owns i a → finished a=false
def Done (i : Fin (m+1)) (finished : A → Bool) := ∀a,owns i a → finished a=true

abbrev MemoOK (A M : Type) (m : Nat) := Fin (m+1) → M → (A → Bool) → Prop
def Local (ok : MemoOK A M m) := ∀i mem (u v : A → Bool),(∀x,owns i x → v x=u x) → ok i mem u → ok i mem v

def Coherent (ok : MemoOK A M m) (i : Fin (m+1)) (entries : List (Option M)) (s : Acc A T g h m M) : Prop :=
  match entries with
  | [] => s.opened.get i=true ∧ Done owns i s.state.store.machine.finished
  | [none] => s.opened.get i=false ∧ Untouched owns i s.state.store.machine.finished
  | [some mem] => s.opened.get i=true ∧ ok i mem s.state.store.machine.finished
  | _ => False

theorem transported (ok : MemoOK A M m) (local_ : Local owns ok) {s t : Acc A T g h m M}
    (i : Fin (m+1)) (es : List (Option M)) (same : EqualAt owns i s t)
    (old : Coherent owns ok i es s) : Coherent owns ok i es t := by
  cases es with
  | nil => exact ⟨same.1.trans old.1,fun x h => (same.2 x h).trans (old.2 x h)⟩
  | cons e es =>
    cases es with
    | cons => cases e <;> exact old
    | nil => cases e with
      | none => exact ⟨same.1.trans old.1,fun x h => (same.2 x h).trans (old.2 x h)⟩
      | some mem => exact ⟨same.1.trans old.1,local_ i mem _ _ same.2 old.2⟩

structure Result (ok : MemoOK A M m) (region : Fin (m+1) → Prop)
    (s t : Acc A T g h m M) (xs : List (Piece M m)) : Prop where
  records : t.reverse=(xs.map (raw bands)).reverse++s.reverse
  valid : ∀i,region i → Coherent owns ok i (read xs i) t
  outside : ∀i,¬region i → read xs i=[] ∧ EqualAt owns i s t

def Processed (ok : MemoOK A M m) (region : Fin (m+1) → Prop) (s t : Acc A T g h m M) : Prop :=
  ∃xs,Result bands owns ok region s t xs

theorem skip (ok : MemoOK A M m) (s : Acc A T g h m M) : Processed bands owns ok (fun _ => False) s s := by
  exact ⟨[],⟨rfl,fun _ => False.elim,fun _ _ => ⟨rfl,rfl,fun _ _ => rfl⟩⟩⟩

theorem relabel (ok : MemoOK A M m) {u v : Fin (m+1) → Prop} {s t : Acc A T g h m M}
    (p : Processed bands owns ok u s t) (same : ∀i,v i ↔ u i) : Processed bands owns ok v s t := by
  have eq : v=u := funext fun i => propext (same i)
  exact eq ▸ p

theorem join (ok : MemoOK A M m) (local_ : Local owns ok) {p q u : Fin (m+1) → Prop}
    {a b c : Acc A T g h m M} (left : Processed bands owns ok p a b) (right : Processed bands owns ok q b c)
    (apart : ∀i,p i → ¬q i) (all : ∀i,u i ↔ p i ∨ q i) : Processed bands owns ok u a c := by
  obtain ⟨xs,l⟩ := left
  obtain ⟨ys,r⟩ := right
  refine ⟨xs++ys,?_,?_,?_⟩
  · rw [r.records,l.records,List.map_append,List.reverse_append,List.append_assoc]
  · intro i h
    rw [append]
    rcases (all i).mp h with inside|inside
    · obtain ⟨missing,undisturbed⟩ := r.outside i (apart i inside)
      rw [missing,List.append_nil]
      exact transported owns ok local_ i _ undisturbed (l.valid i inside)
    · have outside := l.outside i (fun h => apart i h inside)
      rw [outside.1,List.nil_append]
      exact r.valid i inside
  · intro i h
    have misses := not_or.mp (fun present => h ((all i).mpr present))
    obtain ⟨noneL,marksL,flagsL⟩ := l.outside i misses.1
    obtain ⟨noneR,marksR,flagsR⟩ := r.outside i misses.2
    exact ⟨by rw [append,noneL,noneR];rfl,marksR.trans marksL,fun x hx => (flagsR x hx).trans (flagsL x hx)⟩

theorem unchanged (ok : MemoOK A M m) {u : Fin (m+1) → Prop} {s t : Acc A T g h m M}
    (p : Processed bands owns ok u s t) (i : Fin (m+1)) (outside : ¬u i) : EqualAt owns i s t := by
  obtain ⟨xs,valid⟩ := p
  exact (valid.outside i outside).2

end UndirectedSSSP.NativeCappedSpatial
