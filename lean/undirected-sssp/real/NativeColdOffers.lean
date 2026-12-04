import NativeSplitLookup
import NativeSplitRuns
import NativeClockPhysical
import NativeGapRelease

/-! Handled offers for the physical calendar and the shared cold-range
bank. The clamped key is read from the current machine, so archive rows,
ordinary local rows and neighbor administration use identical updates.
A non-callback target leaves all physical leaf entries untouched. -/

noncomputable section
namespace UndirectedSSSP.NativeColdOffers

open NativeSplitBlocks (Index)
open NativeSplitBank (Bank fill price lower cut query)
open NativeSplitRegisters (Price)
open NativeSplitInvariant (Correct)
open WindowExhaustion (Machine Offer)
open NativeSplitScopes (Span)
open NativeSplitWinners (Inside Wins)

structure Handles (A : Type*) (h : Nat) where
  names : Vector (Option A) (2^h)
  position : A → Index h
  inverse : ∀i a,names.get i=some a → position a=i

def raw (key : A → ℝ) : Option A → Price
  | none => ⊤
  | some a => key a

structure Store (A B : Type*) (h : Nat) where
  machine : Machine A B
  bank : Bank 3 h
  work : Nat

def Synced (slots : Handles A h) (s : Store A B h) :=
  ∀i,price 3 h s.bank i=raw s.machine.key (slots.names.get i)

def start (slots : Handles A h) (m : Machine A B) : Store A B h :=
  ⟨m,(fill 3 h (slots.names.map (raw m.key))).bank,0⟩

theorem initialized (slots : Handles A h) (m : Machine A B) :
    Synced slots (start slots m) ∧ Correct 3 h (start slots m).bank (fun _ => False) := by
  refine ⟨?_,NativeSplitInvariant.initial ..⟩
  intro i
  exact ((NativeSplitValues.filled 3 h (slots.names.map (raw m.key))).1 i).trans (Vector.getElem_map ..)

variable [DecidableEq A]

def candidate (m : Machine A B) (o : Offer A) := max (m.reached o.destination) (max o.nativeFloor o.candidate)

/-- Address validation also covers calls to a root where a formerly
registered address occurs only as a virtual observation. -/
def deliver (slots : Handles A h) (s : Store A B h) (o : Offer A) : Store A B h :=
  let i := slots.position o.destination
  let next := WindowExhaustion.update s.machine o
  if slots.names.get i=some o.destination then
    let changed := lower 3 h s.bank i (candidate s.machine o)
    ⟨next,changed.state,s.work+1+changed.work⟩
  else ⟨next,s.bank,s.work+1⟩

theorem machine (slots : Handles A h) (s : Store A B h) (o : Offer A) :
    (deliver slots s o).machine=WindowExhaustion.update s.machine o := by
  simp only [deliver];split <;> rfl

theorem paid (slots : Handles A h) (s : Store A B h) (o : Offer A) :
    (deliver slots s o).work≤s.work+8 := by
  simp only [deliver,NativeSplitBank.lower_work];split <;> dsimp only <;> omega

theorem current (slots : Handles A h) (s : Store A B h) (o : Offer A) {cuts : Index h → Prop}
    (stored : Synced slots s) (ok : Correct 3 h s.bank cuts) :
    Synced slots (deliver slots s o) ∧ Correct 3 h (deliver slots s o).bank cuts := by
  let i := slots.position o.destination
  by_cases named : slots.names.get i=some o.destination
  · simp only [deliver,show slots.names.get (slots.position o.destination)=some o.destination from named,↓reduceIte]
    refine ⟨?_,NativeSplitInvariant.decreased 3 h s.bank ok i (candidate s.machine o)⟩
    intro j
    change price 3 h (lower 3 h s.bank i (candidate s.machine o)).state j=raw (WindowExhaustion.update s.machine o).key _
    rw [NativeSplitValues.lowered,stored]
    by_cases equal : i=j
    · subst j;simp [named,raw,WindowExhaustion.update,candidate]
    · rw [ite_eq_right equal]
      cases read : slots.names.get j with
      | none => rfl
      | some a =>
        have distinct : a≠o.destination := fun eq => equal (slots.inverse j o.destination (eq ▸ read))
        simp [raw,WindowExhaustion.update,distinct]
  · simp only [deliver,show ¬slots.names.get (slots.position o.destination)=some o.destination from named,↓reduceIte]
    refine ⟨?_,ok⟩
    intro j
    change price 3 h s.bank j=raw (WindowExhaustion.update s.machine o).key (slots.names.get j)
    rw [stored]
    cases read : slots.names.get j with
    | none => rfl
    | some a =>
      have distinct : a≠o.destination := by
        intro eq;subst a;apply named
        change slots.names.get (slots.position o.destination)=some o.destination
        rw [slots.inverse j o.destination read];exact read
      simp [raw,WindowExhaustion.update,distinct]

theorem batch (slots : Handles A h) (s : Store A B h) (os : List (Offer A)) {cuts : Index h → Prop}
    (stored : Synced slots s) (ok : Correct 3 h s.bank cuts) :
    let out := os.foldl (deliver slots) s
    out.machine=os.foldl WindowExhaustion.update s.machine ∧ Synced slots out ∧ Correct 3 h out.bank cuts ∧
      out.work≤s.work+8*os.length := by
  induction os generalizing s with
  | nil => exact ⟨rfl,stored,ok,by simp⟩
  | cons o rest ih =>
    obtain ⟨now,remains⟩ := current slots s o stored ok
    obtain ⟨physical,valid,aligned,sub⟩ := ih (deliver slots s o) now remains
    have fee := paid slots s o
    rw [machine] at physical
    exact ⟨physical,valid,aligned,by dsimp only [List.foldl_cons,List.length_cons] at sub ⊢;omega⟩

def partition (s : Store A B h) (i : Index h) : Store A B h :=
  let out := cut 3 h s.bank i
  {s with bank:=out.state,work:=s.work+out.work}

omit [DecidableEq A] in
theorem split {slots : Handles A h} {s : Store A B h} {cuts : Index h → Prop}
    (saved : Synced slots s) (aligned : Correct 3 h s.bank cuts) (i : Index h) :
    Synced slots (partition s i) ∧ Correct 3 h (partition s i).bank (NativeSplitScopes.insert cuts i) :=
  ⟨fun j => (NativeSplitValues.cut_price 3 h s.bank i j).trans (saved j),
    NativeSplitTransitions.divided 3 h s.bank aligned i⟩

omit [DecidableEq A] in
/-- The exact addressed winner in a current unopened range. Purely
virtual ranges produce an attained infinity and no finite candidate. -/
theorem least {slots : Handles A h} {s : Store A B h} {cuts : Index h → Prop}
    (saved : Synced slots s) (aligned : Correct 3 h s.bank cuts) (a z : Index h) (valid : Span cuts a z) :
    Wins (fun j => raw s.machine.key (slots.names.get j)) (Inside a z) (query 3 h s.bank a z).state := by
  have equal := funext saved
  exact equal ▸ NativeSplitLookup.minimum 3 h s.bank aligned a z valid

end UndirectedSSSP.NativeColdOffers
