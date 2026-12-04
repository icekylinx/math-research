import NativeColdPhysical
import NativeColdOrder

/-! Equal-unit binary wrappers supply the actual inherited left or right
cut at every intervening branch. A terminal uses exactly the physical
pending event and the same inclusive/exclusive firing condition as the
native interpreter. A committed or virtual terminal retires. -/

noncomputable section
namespace UndirectedSSSP.NativeColdTerminal

open scoped NNReal
open MarkTree (Site)
open NativeClockMachine (Frame Parent)
open NativeClockPhysical (Path)
open NativePhysicalCalendar (Addressing)
open NativeColdOffers (Handles Synced)
open NativeColdPhysical (State physical)
open NativeSplitBlocks (Index)
open NativeSplitInvariant (Correct)
open OriginalOutput (Graph)
open PhysicalBusiness (GraphRows)
open NativeCuts (Cut)
local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock

inductive Route (w : ℝ) : MarkTree.Tree ℝ → MarkTree.Tree ℝ → Type
  | here (t : MarkTree.Tree ℝ) : Route w t t
  | left {l r t} (prior : Route w t (.join l w r)) : Route w t l
  | right {l r t} (prior : Route w t (.join l w r)) : Route w t r

def descend (f : Frame w) : Route w g sub → Path full g → Path full sub
  | .here _,p => p
  | .left route,p => (descend f route p).left f
  | .right route,p => (descend f route p).right f

variable {G : Graph V ℝ≥0 I} {point : T → V} [DecidableEq A] [DecidableEq T]
variable (slots : Handles A h) (loc : Addressing A T full) (rows : GraphRows G point)

def visit (x : Site full) (lo : ℝ) (hi : Cut ℝ) (cuts : Site full → Cut ℝ) (s : State A T full h) :
    State A T full h × Option Unit := by
  classical
  exact match loc.handle x with
  | none => (s,none)
  | some a =>
    match (NativePhysicalCalendar.leafAction loc rows x a cuts).pending (physical s) with
    | none => (s,none)
    | some f =>
      if NativeSchedule.Contains lo hi f.key then
        (NativeColdPhysical.callback slots loc rows x a cuts {f with serial:=s.store.machine.body.next} s,none)
      else (s,some ())

theorem interpreted (x : Site full) (a : A) (real : loc.handle x=some a) (lo : ℝ) (hi : Cut ℝ)
    (bounds : (NativeSchedule.lowerCut lo).Included hi) (cuts : Site full → Cut ℝ) (s : State A T full h)
    {mask : Index h → Prop} (synced : Synced slots s.store) (valid : Correct 3 h s.store.bank mask) :
    let out := (visit slots loc rows x lo hi cuts s).1
    let action := NativePhysicalCalendar.leafAction loc rows x a cuts
    let plan := NativeSchedule.Plan.leaf true bounds action
    physical out=(NativeSchedule.run plan s.store.machine.body.next (physical s)).1 ∧ Synced slots out.store ∧
      Correct 3 h out.store.bank mask := by
  classical
  simp only [visit,real,NativeSchedule.run]
  cases offered : (NativePhysicalCalendar.leafAction loc rows x a cuts).pending (physical s) with
  | none => exact ⟨rfl,synced,valid⟩
  | some f =>
    by_cases present : NativeSchedule.Contains lo hi f.key
    · simp only [present,↓reduceIte]
      let event := {f with serial:=s.store.machine.body.next}
      have real := NativeColdPhysical.executed slots loc rows x a cuts event s synced valid
      exact ⟨real.1,real.2.1,real.2.2.1⟩
    · simp only [present,↓reduceIte];exact ⟨trivial,synced,valid⟩

theorem virtual (x : Site full) (absent : loc.handle x=none) (lo : ℝ) (hi : Cut ℝ)
    (cuts : Site full → Cut ℝ) (s : State A T full h) : visit slots loc rows x lo hi cuts s=(s,none) := by
  simp [visit,absent]

end UndirectedSSSP.NativeColdTerminal
