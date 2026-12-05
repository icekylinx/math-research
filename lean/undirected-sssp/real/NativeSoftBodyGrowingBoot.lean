import NativeSoftBodyGrowingRoot

/-! Initialize the registered cursor from its physical handle page and retain
the root's real final header page. Every outstanding donor occurrence on
this spine is closed at the end of its enclosing root. -/

noncomputable section
namespace UndirectedSSSP.NativeSoftBodyGrowingBoot
open scoped NNReal
open NativeSoftBodyGrowingCallback (Resident)
open NativeSoftBodyGrowingRegistration (Entry)
open NativeSoftBodyGrowingService (Good)
open NativeSoftBodyGrowingInput (State)
open NativeSoftBodyFusedRoster (Directory)
open NativeSoftBodyFrontierTransaction (Carry Valid)
open NativeSoftBodyWarmProgram (Page)
open IndexedPassiveRetirement (Addressing)
open ClosedPhysicalRoot (Book)
open MarkTree (Site)

variable {A T : Type} [DecidableEq A] [DecidableEq T] {g : MarkTree.Tree ℝ} (v : NativeVirtualTree.View g)
variable (p : NativeWarmPaths.Spine v.tree) (loc : NativePhysicalCalendar.Addressing A T g)
variable (body : Site g→Option (Fin b)) (focus : Fin b)

def depths (wires : Vector (Option (Entry v p loc)) cells) : List Nat :=
  wires.toList.filterMap fun record => do
    let e ← record
    if body (loc.address e.handle)=some focus then
      some (NativeSoftBodyCursorInstall.readExit p.width e.wire.exit)
    else none

def start (wires : Vector (Option (Entry v p loc)) cells) (tickets : Vector (Site v.tree) n) (base : Nat) (carry : Carry n b) :
    Resident n p.width b :=
  ⟨⟨NativeSoftBodyGrowingAt.start v.tree tickets.get base p.width carry,HandledHeap.blank p.width ℝ,0⟩,
    WarmCursor.prepare p.width (depths v p loc body focus wires),[],0,0,0,0⟩

variable (addr : Addressing T n) (owner : Fin n→Option (Fin b)) (home : Fin n→Nat) (degree : T→Nat)

theorem initialized (wires : Vector (Option (Entry v p loc)) cells) (tickets : Vector (Site v.tree) n)
    (base : Nat) (book : Book A T) (c : Carry n b) (valid : Valid addr owner home degree book c) :
    Good addr owner home degree book (start v p loc body focus wires tickets base c).state.bank :=
  ⟨(NativeSoftBodyGrowingAt.started v.tree tickets.get base p.width c).1,
    NativeSoftBodyGrowingInput.initialHeld v.tree tickets.get base p.width c,valid⟩

variable (owners : Array Nat) (page : Page room) (dir : Directory n m) (cursor : WarmCursor.Cursor)

private theorem gone (ids : List (Fin m)) (s : State n m b) (i : Fin m) (old : s.bank.active.get i=none ∨ i∈ids) :
    (NativeSoftBodyGrowingRestore.closeList owners page dir cursor s ids).bank.active.get i=none := by
  induction ids generalizing s with
  | nil => exact old.resolve_right (by simp)
  | cons j ids ih =>
    let next := NativeSoftBodyGrowingRestore.closeOne owners page dir cursor s j
    have step := NativeSoftBodyGrowingRestore.closed owners page dir cursor s j
    apply ih next
    by_cases same : i=j
    · subst i;exact .inl step.1
    · rcases old with absent | listed
      · exact .inl (((step.2.2.1 i same).1).trans absent)
      · exact .inr ((List.mem_cons.mp listed).resolve_left same)

def expire (r : Resident n m b) : Resident n m b :=
  let cold := {r.cursor with previous:=0}
  let cooled := (WarmDepths.crossed 0 r.cursor.previous).foldl (NativeSoftBodyGrowingCrossings.cross owners page dir cold false) r.state
  let retired := NativeSoftBodyGrowingRestore.closeList owners page dir cold cooled (List.finRange m)
  {r with state:=retired,cursor:=cold,crossings:=r.crossings+r.cursor.previous}

theorem expired (r : Resident n m b) (book : Book A T) (ok : Good addr owner home degree book r.state.bank) :
    let out := expire owners page dir r
    Good addr owner home degree book out.state.bank ∧ (∀i,out.state.bank.active.get i=none) ∧ out.deferred=r.deferred := by
  let cur := {r.cursor with previous:=0}
  let cooled := (WarmDepths.crossed 0 r.cursor.previous).foldl (NativeSoftBodyGrowingCrossings.cross owners page dir cur false) r.state
  have seen := NativeSoftBodyGrowingCrossings.crossed owners page dir cur addr owner home degree book false r.state ok
    (WarmDepths.crossed 0 r.cursor.previous)
  have good := NativeSoftBodyGrowingService.drained addr owner home degree owners page cur book cooled dir (List.finRange m) seen
  exact ⟨good,fun i => gone owners page dir cur (List.finRange m) cooled i (.inr (List.mem_finRange i)),rfl⟩

def finish (r : Resident n m b) : Resident n m b :=
  let out := expire owners page dir r
  let bank := out.state.bank
  let shared := {bank.shared with carry:=NativeSoftBodyFrontierTransaction.retain bank.shared.carry page}
  {out with state:={out.state with bank:={bank with shared:=shared}}}

theorem finished (r : Resident n m b) (book : Book A T) (ok : Good addr owner home degree book r.state.bank)
    (recorded : NativeSoftBodyWarmProgram.Good page) (history : NativeSoftBodyWarmProgram.Logged page) :
    let out := finish owners page dir r
    Good addr owner home degree book out.state.bank ∧ (∀i,out.state.bank.active.get i=none) ∧
      out.deferred=r.deferred ∧ out.state.bank.shared.carry.warm=NativeSoftBodyWarmArchive.retain
        ((NativeSoftBodyGrowingRestore.closeList owners page dir {r.cursor with previous:=0}
        ((WarmDepths.crossed 0 r.cursor.previous).foldl
          (NativeSoftBodyGrowingCrossings.cross owners page dir {r.cursor with previous:=0} false) r.state)
        (List.finRange m)).bank.shared.carry.warm) page := by
  let cursor := {r.cursor with previous:=0}
  let cooled := (WarmDepths.crossed 0 r.cursor.previous).foldl (NativeSoftBodyGrowingCrossings.cross owners page dir cursor false) r.state
  let stopped := NativeSoftBodyGrowingRestore.closeList owners page dir cursor cooled (List.finRange m)
  have seen := NativeSoftBodyGrowingCrossings.crossed owners page dir cursor addr owner home degree book false r.state ok
    (WarmDepths.crossed 0 r.cursor.previous)
  have good := NativeSoftBodyGrowingService.drained addr owner home degree owners page cursor book cooled dir (List.finRange m) seen
  refine ⟨⟨good.locals,good.held,NativeSoftBodyFrontierTransaction.retained addr owner home degree stopped.bank.shared.carry good.carry
    page recorded history⟩,?_,rfl,rfl⟩
  intro i
  exact gone owners page dir cursor (List.finRange m) cooled i (.inr (List.mem_finRange i))

end UndirectedSSSP.NativeSoftBodyGrowingBoot
