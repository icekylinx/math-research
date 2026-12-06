import NativeWarmFrames

/-! A local grid retains its actual next nominal coordinate across parent
pauses. The runtime advances only by an addition and comparisons. The
Archimedean rank bounds all advances over this node's lifetime. -/

noncomputable section
namespace UndirectedSSSP.NativeLocalCursor

open NativeCuts (Cut Slice)
open NativeSchedule (lowerCut)
local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock

local instance (c : Cut ℝ) (x : ℝ) : Decidable (c.Admits x) := by unfold Cut.Admits; split <;> infer_instance

/-- The local lifetime is fixed at the first live offer. Ancestor clipping is
performed afresh at each observation without changing the permanent cap. -/
structure Grid where
  width : ℝ
  positive : 0<width
  cap : ℝ

abbrev Cursor := Option ℝ

structure Scan where
  next : Cursor
  cells : List (Slice ℝ)
  probes : Nat

def cell (g : Grid) (a lo : ℝ) (hi : Cut ℝ) : Slice ℝ :=
  NativeSchedule.clipped a g.width 0 lo hi ⟨g.cap,true⟩

theorem cell_exact (g : Grid) (a lo : ℝ) (hi : Cut ℝ) (z : ℝ) :
    (cell g a lo hi).Contains z ↔ a≤z ∧ z<a+g.width ∧ lo≤z ∧ hi.Admits z ∧ z≤g.cap := by
  rw [cell,NativeSchedule.clipped_contains]
  simp only [Nat.cast_zero,zero_mul,add_zero,NativeSchedule.Contains,Cut.Admits,ite_true]
  tauto

def prepend (s : Scan) (included : Bool) (f : Slice ℝ) : Scan :=
  ⟨s.next,if included then f::s.cells else s.cells,s.probes+1⟩

/-- Each recursive branch consumes a whole nominal width. A parent ending at
the boundary with an open cut leaves its successor ready for the next call.
A closed cap at the boundary still gets its singleton final cell. -/
def scan (g : Grid) (lo : ℝ) (hi : Cut ℝ) (a : ℝ) : Scan :=
  if g.cap < max a lo then ⟨none,[],1⟩
  else if ¬hi.Admits (max a lo) then ⟨some a,[],1⟩
  else if _more : a+g.width≤g.cap ∧ a+g.width≤hi.endpoint then
    prepend (scan g lo hi (a+g.width)) (decide (max a lo<a+g.width)) (cell g a lo hi)
  else ⟨if hi.Admits g.cap then none else some a,[cell g a lo hi],1⟩
termination_by ArchiveRoot.budget a g.cap g.width g.positive
decreasing_by
  apply ArchiveRoot.advances
  have h : a+g.width≤g.cap ∧ a+g.width≤hi.endpoint := by assumption
  linarith [g.positive,h.1]

def resume (g : Grid) (lo : ℝ) (hi : Cut ℝ) : Cursor → Scan
  | none => ⟨none,[],0⟩
  | some a => scan g lo hi a

def credit (g : Grid) : Cursor → Nat
  | none => 0
  | some a => ArchiveRoot.budget a g.cap g.width g.positive+1

private theorem scan_work (g : Grid) (lo : ℝ) (hi : Cut ℝ) (a : ℝ) :
    (scan g lo hi a).probes+credit g (scan g lo hi a).next≤credit g (some a)+1 ∧
      (scan g lo hi a).cells.length≤(scan g lo hi a).probes := by
  rw [scan.eq_def]
  split
  · exact ⟨by simp [credit],by simp⟩
  split
  · exact ⟨by simp [Nat.add_comm],by simp⟩
  split
  · rename_i more
    obtain ⟨work,count⟩ := scan_work g lo hi (a+g.width)
    have fewer := ArchiveRoot.advances a g.cap g.width g.positive (not_le.mpr (lt_of_lt_of_le (lt_add_of_pos_right _ g.positive) more.1))
    simp only [prepend,credit] at work ⊢
    constructor
    · omega
    · split <;> (try simp only [List.length_cons]) <;> omega
  · split <;> simp [credit,Nat.add_comm]
termination_by ArchiveRoot.budget a g.cap g.width g.positive
decreasing_by
  apply ArchiveRoot.advances
  have h : a+g.width≤g.cap ∧ a+g.width≤hi.endpoint := by assumption
  linarith [g.positive,h.1]

theorem resumed (g : Grid) (lo : ℝ) (hi : Cut ℝ) (c : Cursor) :
    let out := resume g lo hi c
    out.probes+credit g out.next≤credit g c+1 ∧ out.cells.length≤out.probes := by
  cases c with
  | none => simp [resume,credit]
  | some a => exact scan_work ..

/-- All requested physical prices on the remaining portion of this local
lifetime belong to an emitted actual clipped slice. This includes equality
with a closed parent boundary or with the last local budget. -/
theorem covers (g : Grid) (lo : ℝ) (hi : Cut ℝ) (a z : ℝ) (start : a≤z) (lower : lo≤z)
    (parent : hi.Admits z) (localCap : z≤g.cap) :
    ∃ f∈(scan g lo hi a).cells, f.Contains z := by
  have reached := max_le start lower
  have isOpen := hi.downward reached parent
  rw [scan.eq_def]
  simp only [not_lt.mpr (reached.trans localCap),isOpen,not_true_eq_false,↓reduceIte]
  split
  · rename_i more
    by_cases hit : z<a+g.width
    · have check : max a lo<a+g.width := reached.trans_lt hit
      refine ⟨cell g a lo hi,by simp [prepend,check],(cell_exact ..).mpr ⟨start,hit,lower,parent,localCap⟩⟩
    · obtain ⟨f,present,contains⟩ := covers g lo hi (a+g.width) z (le_of_not_gt hit) lower parent localCap
      exact ⟨f,by by_cases first : max a lo<a+g.width <;> simp [prepend,first,present],contains⟩
  · rename_i last
    have hit : z<a+g.width := lt_of_not_ge fun above =>
      last ⟨above.trans localCap,above.trans (NativeSchedule.accepted_le parent)⟩
    exact ⟨cell g a lo hi,by simp,(cell_exact ..).mpr ⟨start,hit,lower,parent,localCap⟩⟩
termination_by ArchiveRoot.budget a g.cap g.width g.positive
decreasing_by
  apply ArchiveRoot.advances
  have h : a+g.width≤g.cap ∧ a+g.width≤hi.endpoint := by assumption
  linarith [g.positive,h.1]

/-- After pausing, every still-future eligible point in the local lifetime is
at or beyond the retained coordinate. No later call must restart at the
opening or reconstruct skipped nominal indices. -/
theorem retained (g : Grid) (lo : ℝ) (hi : Cut ℝ) (a z : ℝ) (start : a≤z) (lower : lo≤z)
    (future : ¬hi.Admits z) (localCap : z≤g.cap) :
    ∃ b, (scan g lo hi a).next=some b ∧ b≤z := by
  have available := (max_le start lower).trans localCap
  rw [scan.eq_def]
  simp only [not_lt.mpr available,↓reduceIte]
  split
  · exact ⟨a,rfl,start⟩
  split
  · rename_i more
    have boundary : hi.endpoint≤z := by
      by_contra! below
      cases tag : hi.closed <;> simp [Cut.Admits,tag,below.le,not_le.mpr below] at future
    exact retained g lo hi (a+g.width) z (more.2.trans boundary) lower future localCap
  · have openCap : ¬hi.Admits g.cap := fun hit => future (hi.downward localCap hit)
    exact ⟨a,by simp [openCap],start⟩
termination_by ArchiveRoot.budget a g.cap g.width g.positive
decreasing_by
  apply ArchiveRoot.advances
  have h : a+g.width≤g.cap ∧ a+g.width≤hi.endpoint := by assumption
  linarith [g.positive,h.1]

structure Visits where
  next : Cursor
  probes : Nat
  emitted : Nat

def visit (g : Grid) : List (ℝ × Cut ℝ) → Cursor → Visits
  | [],c => ⟨c,0,0⟩
  | (lo,hi)::later,c =>
    let head := resume g lo hi c
    let tail := visit g later head.next
    ⟨tail.next,head.probes+tail.probes,head.cells.length+tail.emitted⟩

/-- The sum of physical cell inspections over all pauses is charged to the
initial local lifetime and one comparison group per incoming parent visit. -/
theorem visits (g : Grid) (parents : List (ℝ × Cut ℝ)) (c : Cursor) :
    let out := visit g parents c
    out.probes+credit g out.next≤credit g c+parents.length ∧ out.emitted≤out.probes := by
  induction parents generalizing c with
  | nil => simp [visit]
  | cons parent ps ih =>
    obtain ⟨lo,hi⟩ := parent
    obtain ⟨now,bound⟩ := resumed g lo hi c
    obtain ⟨next,count⟩ := ih (resume g lo hi c).next
    simp only [visit,List.length_cons]
    omega

end UndirectedSSSP.NativeLocalCursor
