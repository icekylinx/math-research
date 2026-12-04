import NativeCappedNormalizedCursor
import NativeCappedWaitingCash

/-! Store the exact unspent balance at a paused group's actual next
nominal coordinate. A spent group returns zero. The same balance can
be used after any intervening raw decreases. -/
noncomputable section
namespace UndirectedSSSP.NativeCappedWaitingCursor
open scoped NNReal
open NativeClockMachine (Parent Frame Memo Visit)
open NativeColdProgram (Loop)
open NativeClockGaps (Anchors)
open NativeGapRelease (Children bank)
open NativeColdIntervals (Range)
open NativeCappedWaitingLedger (rent)
open NativeCappedPause (Opening)
open NativeCappedNormalizedCursor (Registered Carries Stored)
open NativeAlignment (OnGrid)
open NativeCuts (Cut)
open OriginalOutput (Graph)
local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock
variable {A T V I M : Type} {G : Graph V ℝ≥0 I} {pts : Anchors A V} {zone : Range h}
variable (bands : NativeColdBands.Children zone m) (c : Children G pts m) (w : ℝ)

def left (cache : Option Memo) (s : Loop A T full h m M) : ℝ :=
  match cache with
  | none => 0
  | some memo => match memo.next with
    | none => 0
    | some at_ => rent bands c w memo.cap at_ s

theorem outside (cache : Option Memo) (s t : Loop A T full h m M) (tags : t.opened=s.opened) (items : t.items=s.items)
    (decreases : ∀a,t.physical.store.machine.key a≤s.physical.store.machine.key a) : left bands c w cache t≤left bands c w cache s := by
  cases cache with
  | none => exact le_rfl
  | some memo =>
    cases saved : memo.next with
    | none => simp [left,saved]
    | some a =>
      simp only [left,saved,rent,items,tags]
      exact add_le_add_left (NativeCappedWaitingPotential.mono bands c (fun a => min_le_min (decreases a) le_rfl) le_rfl s.items) _

theorem pause {pos : 0<w} {p : Parent tag} {v : Visit w} (o : Opening w pos p v) (s : Loop A T full h m M)
    (base : ℝ) (reg : Registered base p) (inherits : Carries tag base w o.entry) (eligible : p.hi.Admits o.entry.first)
    (grid : OnGrid o.entry.origin w o.at_) :
    left bands c w v.saved s≤rent bands c w o.entry.cap (NativeCappedGroupWaiting.close w o.at_ v.frames) s ∧
    (∀m,v.saved=some m→Stored tag base w p.cap p.hi.endpoint m) ∧ ∀f∈v.frames,Registered o.entry.origin (Parent.localCell f) := by
  obtain ⟨nextFrame,savedClock,coverage⟩ := NativeCappedNormalizedCursor.descend o base reg inherits eligible grid
  refine ⟨?_,savedClock,nextFrame⟩
  cases kept : v.saved with
  | none => exact NativeCappedWaitingCash.nonnegative bands c w pos _ _ s
  | some next =>
    have fixed := (NativeCappedNormalizedCursor.fields o next kept).2.2
    cases nxt : next.next with
    | none => simpa only [left,nxt] using NativeCappedWaitingCash.nonnegative bands c w pos _ _ s
    | some b =>
      simp only [left,nxt,fixed]
      exact NativeCappedWaitingLedger.later bands c w _ _ _ (coverage next kept b nxt) s

end UndirectedSSSP.NativeCappedWaitingCursor
