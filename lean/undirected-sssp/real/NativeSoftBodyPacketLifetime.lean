import NativeSoftBodyPacketStream
import NativeCappedChildService

/-! The first saved quote fixes a packet's first key, grid origin,
and cap for its entire chronological stream of physical callbacks. -/
noncomputable section
namespace UndirectedSSSP.NativeSoftBodyPacketLifetime
open scoped NNReal
open NativeSoftBodyPacketStream (Turn Slot Chain allowed)
open NativeColdProgram (Program Saved Window)
open NativeColdPhysical (State)
open NativeColdOffers (Handles)
open NativeClockMachine (Memo)
open NativeClockGaps (Anchors)
open NativeSplitBlocks (Index)
open OriginalOutput (Graph)
variable {A T V I : Type} [DecidableEq A] {G : Graph V ℝ≥0 I} {pts : Anchors A V}
variable (slots : Handles A h) (leaders : Array (Index h)) (business : NativeCappedKernel.Visitor A T full h)

structure Stamp where
  first : ℝ
  origin : ℝ
  cap : ℝ

def stamp (m : Memo) : Stamp := ⟨m.first,m.origin,m.cap⟩

def previous : (k : Nat) → {t : MarkTree.Tree ℝ} → (p : Program G pts h k t) → Saved k p → Option Stamp
  | 0,_,_,_ | _+1,_,.inl _,_ => none
  | _+1,_,.inr _,s => s.cursor.map stamp

def published : (k : Nat) → {t : MarkTree.Tree ℝ} → (p : Program G pts h k t) → Window → Saved k p → State A T full h → Option Stamp
  | 0,_,_,_,_,_ | _+1,_,.inl _,_,_,_ => none
  | _+1,_,.inr g,w,s,live =>
    let latest := NativeCappedProgram.refresh g.range s.cursor s.first w.2.lo live
    (NativeClockMachine.enter g.width g.positive g.reserve w.2 s.cursor (fun _ => some latest.1)).saved.map stamp

theorem resumed (k : Nat) {t} (p : Program G pts h k t) (win : Window) (cache : Saved k p)
    (before : State A T full h) (fixed : previous k p cache=some mark) : published k p win cache before=some mark := by
  cases k with
  | zero => contradiction
  | succ k =>
    cases p with
    | inl p => contradiction
    | inr g =>
      change cache.cursor.map stamp=some mark at fixed
      cases old : cache.cursor with
      | none => rw [old] at fixed;contradiction
      | some m =>
        change (NativeClockMachine.enter g.width g.positive g.reserve win.2 cache.cursor (fun _ => some (NativeCappedProgram.refresh g.range cache.cursor cache.first win.2.lo before).1)).saved.map stamp = some mark
        rw [old]
        exact (by simpa [old] using fixed : some (stamp m)=some mark)

theorem saved (k : Nat) {t} (p : Program G pts h k t) (win : Window) (path : NativeClockPhysical.Path full t)
    (cache : Saved k p) (before : State A T full h) (m : Saved k p)
    (kept : (NativeCappedKernel.run slots leaders business k p win path cache before).2=some m) :
    previous k p m=published k p win cache before := by
  cases k with
  | zero => rfl
  | succ k =>
    cases p with
    | inl p => rfl
    | inr g =>
      simp only [NativeCappedKernel.run] at kept
      split at kept
      · obtain rfl := Option.some.inj kept;rfl
      · contradiction

private theorem fixed {call : Turn M C → Option Stamp} {read : M → Option Stamp} {xs : List (Turn M C)}
    (chain : Chain slot xs ending)
    (resume_ : ∀a∈xs,∀s,read a.input=some s → call a=some s)
    (return_ : ∀a∈xs,∀m,a.output=some m → read m=call a)
    (began : slot=Slot.retired ∨ ∃m,slot=.resident m ∧ read m=some s) :
    ∀a∈xs,call a=some s := by
  induction chain with
  | stop => simp
  | @next old a xs dest yes _ ih =>
    have current : call a=some s := by
      rcases began with rfl|⟨m,rfl,known⟩
      · contradiction
      · exact resume_ a List.mem_cons_self s (yes.2 ▸ known)
    have tail := ih (fun x h => resume_ x (List.mem_cons_of_mem _ h)) (fun x h => return_ x (List.mem_cons_of_mem _ h))
      (by cases out : a.output with
          | none => exact .inl rfl
          | some m => exact .inr ⟨m,rfl,(return_ a List.mem_cons_self m out).trans current⟩)
    intro b h
    exact (List.mem_cons.mp h).elim (fun eq => eq ▸ current) (tail b)

theorem unique {call : Turn M C → Option Stamp} {read : M → Option Stamp} {xs : List (Turn M C)}
    (chain : Chain slot xs ending)
    (resume_ : ∀a∈xs,∀s,read a.input=some s → call a=some s)
    (return_ : ∀a∈xs,∀m,a.output=some m → read m=call a) :
    ∃one : Option Stamp,∀a∈xs,∀z,call a=some z → one=some z := by
  induction chain with
  | stop => exact ⟨none,by simp⟩
  | @next old a xs dest _ after_ ih =>
    have resumes := fun x h => resume_ x (List.mem_cons_of_mem a h)
    have returns := fun x h => return_ x (List.mem_cons_of_mem a h)
    cases now : call a with
    | none =>
      obtain ⟨one,rest⟩ := ih resumes returns
      refine ⟨one,?_⟩
      intro b member s found
      rcases List.mem_cons.mp member with rfl|tail
      · rw [now] at found;contradiction
      · exact rest b tail s found
    | some st =>
      have tail := fixed after_ resumes returns (s:=st) (by
        cases out : a.output with
        | none => exact .inl rfl
        | some m => exact .inr ⟨m,rfl,(return_ a List.mem_cons_self m out).trans now⟩)
      refine ⟨some st,?_⟩
      intro b member s found
      rcases List.mem_cons.mp member with rfl|after_
      · exact now.symm.trans found
      · exact (tail b after_).symm.trans found

end UndirectedSSSP.NativeSoftBodyPacketLifetime
