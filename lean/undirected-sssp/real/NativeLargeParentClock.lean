import NativeLargeResidentDirectory

/-! A real parent interval resumes the child's own grid, giving the resident
its actual clipped frames and the permanent cap acquired at first entry. -/
noncomputable section
namespace UndirectedSSSP.NativeLargeParentClock
open scoped NNReal
open NativeClockMachine (Parent Frame Memo)
open NativeLargeMountedPrograms (Operator)
open NativeLargeResidentDirectory (Request)
variable {B D : Type}

structure Visit (o : Option (Operator B D)) where
  cursor : Option Memo
  frames : List (Request o)
  tests : Nat
  setup : Nat
  probes : Nat

def requests (op : Operator B D) (it : NativeClockMachine.Visit op.width) : Visit (some op) :=
  let frames := match it.saved with
    | none => []
    | some saved => it.frames.map (fun f => (f,saved.first,saved.cap))
  ⟨it.saved,frames,it.tested,it.setup,it.probes⟩

def plan {tag : Option ℝ} (parent : Parent tag) (cursor : Option Memo) (minimum : Unit→Option ℝ) :
    (o : Option (Operator B D)) → Visit o
  | none => ⟨none,[],0,0,0⟩
  | some op => requests op (NativeClockMachine.enter op.width op.positive op.span parent cursor minimum)

theorem persistent {tag : Option ℝ} (parent : Parent tag) (previous : Memo)
    (minimum : Unit→Option ℝ) (op : Operator B D) :
    let visit := plan parent (some previous) minimum (some op)
    visit.tests=0 ∧ visit.setup=0 ∧
      (∀req∈visit.frames,req.2.1=previous.first ∧ req.2.2=previous.cap) ∧
      visit.probes+NativeLocalCursor.credit ⟨op.width,op.positive,previous.cap⟩
        (NativeLocalCursor.resume ⟨op.width,op.positive,previous.cap⟩ parent.lo parent.hi previous.next).next≤
        NativeLocalCursor.credit ⟨op.width,op.positive,previous.cap⟩ previous.next+1 := by
  have law := NativeClockMachine.persistent op.width op.positive op.span parent previous minimum
  refine ⟨law.1,law.2.1,?_,law.2.2.2⟩
  intro req hit
  change req∈List.map _ _ at hit
  obtain ⟨f,_,rfl⟩ := List.mem_map.mp hit
  exact ⟨rfl,rfl⟩

theorem clipped {tag : Option ℝ} (parent : Parent tag) (cursor : Option Memo) (minimum : Unit→Option ℝ)
    (op : Operator B D) (req : Request (some op)) (hit : req∈(plan parent cursor minimum (some op)).frames) :
    parent.lo≤req.1.slice.lower ∧ req.1.slice.rightCut.Included parent.hi ∧ req.1.slice.rightCut.Admits req.1.slice.lower := by
  let run := NativeClockMachine.enter op.width op.positive op.span parent cursor minimum
  have ordered := NativeClockMachine.ordered op.width op.positive op.span parent cursor minimum
  change req∈(match run.saved with
    | none => []
    | some mem => run.frames.map (fun f => (f,mem.first,mem.cap))) at hit
  split at hit
  · cases hit
  · obtain ⟨f,seen,rfl⟩ := List.mem_map.mp hit
    exact ordered.inside f seen

end UndirectedSSSP.NativeLargeParentClock
