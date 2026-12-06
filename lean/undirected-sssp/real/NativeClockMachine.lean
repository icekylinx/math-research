import NativeCursorPlan
import NativeScaleClocks

/-! The persistent administrative state of the physical evaluator. Only a
first eligible offer opens a cold node. Subsequent parent calls reuse the
saved cap, anchor and successor, including after the permanent cap expires.
An equal-unit merge receives the existing parent frame directly. -/

noncomputable section
namespace UndirectedSSSP.NativeClockMachine

open NativeCuts (Cut Slice)
open NativeSchedule (lowerCut)
open NativeLocalCursor (Grid Cursor)
open NativeScaleRoots (Header Level)
open NativeMergeHierarchy (Tree)
local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock
local instance (c : Cut ℝ) (x : ℝ) : Decidable (c.Admits x) := by
  unfold Cut.Admits;split <;> infer_instance

/-- A frame stores the physical clipping fields of its actual nominal cell. -/
structure Frame (w : ℝ) where
  positive : 0<w
  cap : ℝ
  nominal : ℝ
  lo : ℝ
  hi : Cut ℝ

def Frame.active {w : ℝ} (f : Frame w) : Grid := ⟨w,f.positive,f.cap⟩

def Frame.slice {w : ℝ} (f : Frame w) :=  NativeLocalCursor.cell f.active f.nominal f.lo f.hi

theorem Frame.width {w : ℝ} (f : Frame w) : f.slice.width=w := rfl

inductive Parent : Option ℝ → Type where
  | root (lo : ℝ) (hi : Cut ℝ) : Parent none
  | localCell {w : ℝ} (current : Frame w) : Parent (some w)

def Parent.lo : {p : Option ℝ} → Parent p → ℝ
  | _,.root lo _ => lo
  | _,.localCell f => f.slice.lower

def Parent.hi : {p : Option ℝ} → Parent p → Cut ℝ
  | _,.root _ hi => hi
  | _,.localCell f => f.slice.rightCut

/-- The parent's permanent upper bound is separate from its temporary
right cut. In particular a pause cannot shorten a child's permanent cap. -/
def Parent.cap : {p : Option ℝ} → Parent p → ℝ
  | _,.root _ hi => hi.endpoint
  | _,.localCell f => f.active.cap

def Parent.start (w : ℝ) (pos : 0<w) (z span : ℝ) : {p : Option ℝ} → Parent p → ℝ × Nat
  | _,.root _ _ => (z,1)
  | some v,.localCell f =>
    let boundary := f.nominal+v
    if z+span<boundary then (z,1) else
      let result := NativeWarmFrames.seek w pos z boundary
      (result.1,result.2+2)

structure Memo where
  first : ℝ
  origin : ℝ
  cap : ℝ
  next : Cursor

structure Visit (w : ℝ) where
  saved : Option Memo
  frames : List (Frame w)
  tested : Nat
  setup : Nat
  probes : Nat

def advance (w : ℝ) (pos : 0<w) (p : Parent k) (entry : Memo) (tested setup : Nat) : Visit w :=
  let grid : Grid := ⟨w,pos,entry.cap⟩
  let walk := NativeLocalCursor.resume grid p.lo p.hi entry.next
  ⟨some {entry with next := walk.next},
    walk.cells.map (fun j => ⟨pos,entry.cap,j.nominal,p.lo,p.hi⟩), tested,setup,walk.probes⟩

def enter (w : ℝ) (pos : 0<w) (span : ℝ) (p : Parent k) (old : Option Memo)
    (minimum : Unit → Option ℝ) : Visit w :=
  match old with
  | some entry => advance w pos p entry 0 0
  | none =>
    match minimum () with
    | none => ⟨none,[],1,0,0⟩
    | some z =>
      if p.lo≤z ∧ p.hi.Admits z then
        let started := p.start w pos z span
        advance w pos p ⟨z,started.1,min (z+span) p.cap,some started.1⟩ 1 started.2
      else ⟨none,[],1,0,0⟩

/-- No repeated minimum lookup, alignment or cap construction after a
node's first opening. Exhaustion retains its spent marker across pauses. -/
theorem persistent (w : ℝ) (pos : 0<w) (span : ℝ) (p : Parent k) (old : Memo)
    (minimum : Unit → Option ℝ) :
    let out := enter w pos span p (some old) minimum
    let g : Grid := ⟨w,pos,old.cap⟩
    out.tested=0 ∧ out.setup=0 ∧
      out.saved=some {old with next := (NativeLocalCursor.resume g p.lo p.hi old.next).next} ∧
      out.probes+NativeLocalCursor.credit g (NativeLocalCursor.resume g p.lo p.hi old.next).next≤
        NativeLocalCursor.credit g old.next+1 := by
  exact ⟨rfl,rfl,rfl,(NativeLocalCursor.resumed ..).1⟩

private theorem frame_lists (w : ℝ) (pos : 0<w) (p : Parent k) (entry : Memo) (tested setup : Nat) :
    ((advance w pos p entry tested setup).frames.map Frame.slice)=
      (NativeLocalCursor.resume ⟨w,pos,entry.cap⟩ p.lo p.hi entry.next).cells := by
  let g : Grid := ⟨w,pos,entry.cap⟩
  let xs := (NativeLocalCursor.resume g p.lo p.hi entry.next).cells
  change (xs.map (fun j => (⟨pos,entry.cap,j.nominal,p.lo,p.hi⟩ : Frame w))).map Frame.slice=xs
  rw [List.map_map]
  conv_rhs => rw [←List.map_id xs]
  apply List.map_congr_left
  intro j mem
  obtain ⟨_,_,fit⟩ := (NativeCursorPlan.geometry g p.lo p.hi entry.next).1 j mem
  exact fit.actual.symm

structure Ordered (p : Parent k) (frames : List (Frame w)) : Prop where
  inside : ∀ f∈frames,p.lo≤f.slice.lower ∧ f.slice.rightCut.Included p.hi ∧ f.slice.rightCut.Admits f.slice.lower
  forward : frames.Pairwise (fun f j => NativeCursorPlan.Before f.slice j.slice)

private theorem advanced (w : ℝ) (pos : 0<w) (p : Parent k) (entry : Memo) (tested setup : Nat) :
    Ordered p (advance w pos p entry tested setup).frames := by
  let g : Grid := ⟨w,pos,entry.cap⟩
  have same := frame_lists w pos p entry tested setup
  have geom := NativeCursorPlan.geometry g p.lo p.hi entry.next
  constructor
  · intro f h
    have seen := List.mem_map_of_mem (f:=Frame.slice) h
    rw [same] at seen
    obtain ⟨_,_,fit⟩ := geom.1 f.slice seen
    exact ⟨fit.lower,fit.upper,fit.inhabited⟩
  · rw [←same,List.pairwise_map] at geom
    exact geom.2

theorem ordered (w : ℝ) (pos : 0<w) (span : ℝ) (p : Parent k) (old : Option Memo)
    (minimum : Unit → Option ℝ) : Ordered p (enter w pos span p old minimum).frames := by
  have empty : Ordered p ([] : List (Frame w)) := ⟨by simp,.nil⟩
  cases old with
  | some entry => exact advanced ..
  | none =>
    simp only [enter]
    cases val : minimum () with
    | none => exact empty
    | some z =>
      simp only
      split
      · exact advanced ..
      · exact empty

def opening {v : ℝ} (f : Frame v) (w : ℝ) (pos : 0<w) (z span : ℝ)
    (inside : f.slice.Contains z) (relation : (∃m : Nat,v=(m:ℝ)*w) ∨ 2*span<v) :
    NativeWarmFrames.Opening ⟨f.nominal,v,f.positive⟩ :=
  ⟨0,f.lo,f.hi,⟨f.cap,true⟩,z,span,w,pos,inside,relation⟩

/-- Exact initialization credit charged to the first eligible physical
offer, also when a parent pauses the new node before its own cap. -/
theorem initialized (w : ℝ) (pos : 0<w) (z span : ℝ) (nonnegative : 0≤span) (p : Parent k)
    (inside : p.lo≤z ∧ p.hi.Admits z)
    (relation : ∀v,k=some v → (∃m : Nat,v=(m:ℝ)*w) ∨ 2*span<v) :
    let x := p.start w pos z span
    let g : Grid := ⟨w,pos,min (z+span) p.cap⟩
    x.1≤z ∧ z<x.1+w ∧ (NativeLocalCursor.credit g (some x.1):ℝ)*w≤span+3*w ∧ (x.2:ℝ)*w≤span+3*w := by
  cases p with
  | root lo hi =>
    have after : z≤min (z+span) hi.endpoint := le_min (by linarith) (NativeSchedule.accepted_le inside.2)
    have bound := NativeCursorAlignment.credit_width (⟨w,pos,min (z+span) hi.endpoint⟩ : Grid) after
    change _*w≤min (z+span) hi.endpoint-z+2*w at bound
    simp only [Parent.start,Parent.cap,Nat.cast_one]
    change z≤z ∧ z<z+w ∧ _*w≤span+3*w ∧ (1:ℝ)*w≤span+3*w
    exact ⟨le_rfl,by linarith,by linarith [min_le_left (z+span) hi.endpoint],by linarith⟩
  | @localCell v f =>
    let o := opening f w pos z span inside (relation v rfl)
    have lower := ((NativeLocalCursor.cell_exact f.active f.nominal f.lo f.hi z).mp inside).2.2.2.2
    have result := NativeCursorAlignment.opening o f.cap nonnegative lower
    have boundary : o.boundary=f.nominal+v := by simp [o,opening,NativeWarmFrames.Opening.boundary,NativeSchedule.clipped]
    have start : (Parent.localCell f).start w pos z span=(o.initialize.1.origin,o.initialize.2) := by
      simp only [Parent.start,NativeWarmFrames.Opening.initialize,boundary]
      have a : o.first=z := rfl
      have b : o.span=span := rfl
      rw [a,b]
      by_cases test : z+span<f.nominal+v <;> simp [test,o,opening]
    rw [start]
    exact result

inductive Shape : Option ℝ → MarkTree.Tree ℝ → Type where
  | leaf {p} (m : Bool) : Shape p (.vertex m)
  | quiet {p} (g : MarkTree.Tree ℝ) : Shape p g
  | clock {p l r} (w : ℝ) (pos : 0<w) (span : ℝ)
      (left : Shape (some w) l) (right : Shape (some w) r) : Shape p (.join l w r)
  | share {l r} (w : ℝ) (left : Shape (some w) l) (right : Shape (some w) r) :
      Shape (some w) (.join l w r)

/-- Choose the actual constructor once, from the normalized source header.
A shared binary wrapper creates no separate cursor state. -/
def source (C : Nat) (p : Option Header) (t : Tree n I Level) (safe : NativeScaleMass.Safe C p t)
    (mark : Fin n → Bool) : Shape (p.map (fun h => h.tape.unit)) ((NativeScaleClocks.clocks t).erase mark) := by
  induction t generalizing p with
  | leaf x => exact .leaf (mark x)
  | join l e r il ir =>
    obtain ⟨good,_,_,_,_,ls,rs⟩ := safe
    let left := il _ ls
    let right := ir _ rs
    by_cases same : p.map (fun h => h.tape.unit)=some e.height.now.tape.unit
    · rw [same]
      exact .share _ left right
    · exact .clock _ (good.positive.trans_le (good.ladder.at_least good.positive)) e.height.node.span left right

/-- Only independent clocks hold a memo. Both children keep private state
when control passes to the other child or returns to an outer frame. -/
def Cache : {p : Option ℝ} → {t : MarkTree.Tree ℝ} → Shape p t → Type
  | _,_,.leaf _ => Unit
  | _,_,.quiet _ => Unit
  | _,_,.clock _ _ _ l r => Option Memo × Cache l × Cache r
  | _,_,.share _ l r => Cache l × Cache r

def fresh : {p : Option ℝ} → {t : MarkTree.Tree ℝ} → (s : Shape p t) → Cache s
  | _,_,.leaf _ => ()
  | _,_,.quiet _ => ()
  | _,_,.clock _ _ _ l r => (none,fresh l,fresh r)
  | _,_,.share _ l r => (fresh l,fresh r)

end UndirectedSSSP.NativeClockMachine
