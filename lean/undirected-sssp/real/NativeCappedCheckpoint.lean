import NativeCappedCloseState

/-! A recursive memo stores its child frontier independently of the
physical book. Its logical certificate therefore reads only the opened
vector and the leaf-retirement flags. Updating unrelated handles or
charging actual work preserves the certificate. -/

noncomputable section
namespace UndirectedSSSP.NativeCappedCheckpoint

open NativeColdOrder (Acc Item)
open NativeColdProgram (Loop)
open NativeColdIntervals (Range)
open NativeCappedFinalRoster (Piece raw)
open NativeCappedSpatial (MemoOK Local Untouched Done Coherent)
open NativeCappedSavedRoster (Valid)
variable {A T M : Type} {zone : Range h} (bands : NativeColdBands.Children zone m)
variable (owns : Fin (m+1) → A → Prop) (ok : MemoOK A M m)

def Form (i : Fin (m+1)) (records : List (Option M)) (bit : Bool) (fin : A → Bool) :=
  match records with
  | [] => bit=true ∧ Done owns i fin
  | [none] => bit=false ∧ Untouched owns i fin
  | [some mem] => bit=true ∧ ok i mem fin
  | _ => False

theorem same (i : Fin (m+1)) (es : List (Option M)) (a : Acc A T g h m M) :
    Form owns ok i es (a.opened.get i) a.state.store.machine.finished ↔ Coherent owns ok i es a := by
  cases es with
  | nil => rfl
  | cons e xs => cases xs <;> cases e <;> rfl

theorem transfer (local_ : Local owns ok) (i : Fin (m+1)) (records : List (Option M)) (bit : Bool) {u v : A → Bool}
    (stable : ∀x,owns i x → v x=u x) (old : Form owns ok i records bit u) : Form owns ok i records bit v := by
  cases records with
  | nil => exact ⟨old.1,fun x h => (stable x h).trans (old.2 x h)⟩
  | cons e xs => cases xs with
    | cons => cases e <;> exact old
    | nil => cases e with
      | none => exact ⟨old.1,fun x h => (stable x h).trans (old.2 x h)⟩
      | some mem => exact ⟨old.1,local_ i mem u v stable old.2⟩

def Stored (bits : Vector Bool (m+1)) (items : List (Item M h m)) (fin : A → Bool) :=
  ∃xs,items=xs.map (raw bands) ∧ ∀i,Form owns ok i (NativeCappedSpatial.read xs i) (bits.get i) fin

theorem localStore (local_ : Local owns ok) {bits items} {u v : A → Bool} (stable : ∀i x,owns i x → v x=u x)
    (stored : Stored bands owns ok bits items u) : Stored bands owns ok bits items v := by
  obtain ⟨xs,rows,valid⟩ := stored
  exact ⟨xs,rows,fun i => transfer owns ok local_ i _ _ (stable i) (valid i)⟩

theorem fresh (fin : A → Bool) (empty : ∀i,Untouched owns i fin) :
    Stored bands owns ok (Vector.replicate (m+1) false) [.cold zone] fin := by
  let first : Fin (m+1) := 0
  let last := Fin.last m
  let order : first.val≤last.val := Nat.zero_le _
  refine ⟨[.cold first last order],?_,?_⟩
  · simp only [List.map_cons,List.map_nil,raw,show bands.span first last order=zone from NativeCappedBands.full bands]
  · intro i
    have covers : first.val≤i.val ∧ i.val≤last.val := ⟨Nat.zero_le _,Nat.le_of_lt_succ i.isLt⟩
    have read_ : NativeCappedSpatial.read ([.cold first last order] : List (Piece M m)) i=[none] := by
      change (if first.val≤i.val ∧ i.val≤last.val then [none] else [])++[]=[none]
      rw [ite_eq_left covers];rfl
    rw [read_]
    exact ⟨Vector.getElem_replicate i.isLt,empty i⟩

end UndirectedSSSP.NativeCappedCheckpoint
