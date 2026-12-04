import NativeColdIntervals
import NativeColdSpine

/-! One cold-range step of a live parent frame. The original minimum
handle, cached physical Euler offsets, tagged child interval, first
opening bit and real neighbor routes all feed the same state transition. -/

noncomputable section
namespace UndirectedSSSP.NativeColdPivot

open scoped NNReal
open NativeColdOffers (Handles Synced)
open NativeColdPhysical (State)
open NativeColdIntervals (Range Within)
open NativeSplitBlocks (Index)
open NativeSplitBank (query)
open NativeClockMachine (Frame)
open NativeGapRelease (Children)
open NativeClockGaps (Anchors)
open NativeSplitScopes (Span)
open NativeSplitInvariant (Correct)
open NativeSplitBankLedger (credit)
open OriginalOutput (Graph)
local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock

structure Directory (h m : Nat) where
  index : NativeColdDirectory.Index Nat
  leafOffset : Vector Nat (2^h)
  sentinel : Nat
  bounds : Vector (Range h) (m+1)

def child (d : Directory h m) (x : Index h) : Option (Fin (m+1)) := do
  let j ← NativeColdDirectory.lookup d.index (d.leafOffset.get x) d.sentinel
  if good : j<m+1 then some ⟨j,good⟩ else none

structure Pivot (A : Type*) (h m : Nat) where
  index : Fin (m+1)
  leaf : Index h
  handle : A
  key : ℝ

structure Result (A T : Type*) (g : MarkTree.Tree ℝ) (h m : Nat) where
  physical : State A T g h
  opened : Vector Bool (m+1)
  pivot : Option (Pivot A h m)

def inside (a b : Range h) : Bool := decide (a.first.val≤b.first.val ∧ b.last.val≤a.last.val)

def eligible (w : ℝ) (f : Frame w) (z : ℝ) : Bool := by classical exact decide (f.slice.Contains z)

def pick (slots : Handles A h) (d : Directory h m) {w : ℝ} (f : Frame w) (r : Range h)
    (opened : Vector Bool (m+1)) (s : State A T g h) (answer : NativeSplitBank.Winner h) : Option (Pivot A h m) := do
  let z ← (answer.2 : Option ℝ)
  let a ← slots.names.get answer.1
  if s.store.machine.finished a || !(eligible w f z) then none else
    let i ← child d answer.1
    if opened.get i || !(inside r (d.bounds.get i)) then none else
      some ⟨i,answer.1,a,z⟩

variable [DecidableEq A]
variable {G : Graph V ℝ≥0 I} {points : Anchors A V}

def openChild (slots : Handles A h) (c : Children G points m) (d : Directory h m) {w : ℝ} (f : Frame w)
    (opened : Vector Bool (m+1)) (s : State A T g h) (pivot : Pivot A h m) : Result A T g h m :=
  let parts := NativeColdIntervals.isolate s.store (d.bounds.get pivot.index)
  let cut := {s with store:=parts}
  let result := NativeColdPhysical.release slots c f opened pivot.index pivot.key cut
  ⟨result,NativeGapRelease.mark opened pivot.index,some pivot⟩

def step (slots : Handles A h) (c : Children G points m) (d : Directory h m) {w : ℝ} (f : Frame w)
    (r : Range h) (opened : Vector Bool (m+1)) (s : State A T g h) : Result A T g h m :=
  let got := query 3 h s.store.bank r.first r.last
  let probed := {s with store:={s.store with work:=s.store.work+got.work+8}}
  match pick slots d f r opened s got.state with
  | none => ⟨probed,opened,none⟩
  | some p => openChild slots c d f opened probed p

def mask (old : Index h → Prop) (d : Directory h m) : Option (Pivot A h m) → Index h → Prop
  | none => old
  | some p => NativeColdIntervals.after old (d.bounds.get p.index)

theorem formed (slots : Handles A h) (c : Children G points m) (d : Directory h m) {w : ℝ} (f : Frame w)
    (r : Range h) (opened : Vector Bool (m+1)) (s : State A T g h) {cuts : Index h → Prop}
    (sync : Synced slots s.store) (ready : Correct 3 h s.store.bank cuts) :
    let out := step slots c d f r opened s
    Synced slots out.physical.store ∧ Correct 3 h out.physical.store.bank (mask cuts d out.pivot) := by
  let got := query 3 h s.store.bank r.first r.last
  let probed := {s with store:={s.store with work:=s.store.work+got.work+8}}
  cases outcome : pick slots d f r opened s got.state with
  | none =>
    simp only [step,show pick slots d f r opened s (query 3 h s.store.bank r.first r.last).state=none from outcome,mask]
    exact ⟨sync,ready⟩
  | some p =>
    let parts := NativeColdIntervals.isolate probed.store (d.bounds.get p.index)
    let after_ := {probed with store:=parts}
    obtain ⟨one,split⟩ := NativeColdIntervals.actual (s:=probed.store) sync ready (d.bounds.get p.index)
    have next := NativeColdPhysical.registered slots c f opened p.index p.key after_ one split
    simp only [step,show pick slots d f r opened s (query 3 h s.store.bank r.first r.last).state=some p from outcome,openChild,mask]
    exact ⟨next.2.1,next.2.2.1⟩

omit [DecidableEq A] in
theorem found (slots : Handles A h) (d : Directory h m) {w : ℝ} (f : Frame w) (r : Range h)
    (opened : Vector Bool (m+1)) (s : State A T g h) (answer : NativeSplitBank.Winner h) {p : Pivot A h m}
    (got : pick slots d f r opened s answer=some p) :
    p.leaf=answer.1 ∧ slots.names.get p.leaf=some p.handle ∧ answer.2=(p.key:NativeSplitRegisters.Price) ∧
      f.slice.Contains p.key ∧ s.store.machine.finished p.handle=false ∧ child d p.leaf=some p.index ∧
      opened.get p.index=false ∧ Within r (d.bounds.get p.index) := by
  classical
  unfold pick at got
  cases t : (answer.2 : Option ℝ) with
  | none => simp [t] at got
  | some z =>
    cases a : slots.names.get answer.1 with
    | none => simp [t,a] at got
    | some who =>
      cases c : child d answer.1 with
      | none => simp [t,a,c] at got
      | some i =>
        simp [t,a,c] at got
        obtain ⟨⟨active,accepted⟩,⟨unopened,bounds⟩,rfl⟩ := got
        have within_ : Within r (d.bounds.get i) := by simpa [inside,Within] using bounds
        have inFrame : f.slice.Contains z := by simpa [eligible] using accepted
        exact ⟨rfl,a,rfl,inFrame,active,c,unopened,within_⟩

end UndirectedSSSP.NativeColdPivot
