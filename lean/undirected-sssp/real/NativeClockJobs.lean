import NativeClockPhysical
import NativeRootForest

/-! Run registered physical jobs with a persistent clock tree and the
original incoming book, addresses, handle roster and quoted keys. Silent
roots keep the current book. Open roots archive just their actual samples,
in native serial order. -/

noncomputable section
namespace UndirectedSSSP.NativeClockJobs

open scoped NNReal
open NativeCuts (Cut)
open NativeSchedule (Plan Reading lowerCut)
open NativePhysicalCalendar (State Valid Sample)
open NativeClockPhysical (Reader Work)
open NativeClockMachine (Shape)
open ClosedPhysicalRoot (Book)
open PhysicalBusiness (GraphRows Sound)
open OriginalOutput (Graph)
local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock

variable {A T V I : Type*} [DecidableEq A] [DecidableEq T]
variable {G : Graph V ℝ≥0 I} {point : T → V}

structure Job (A T : Type*) where
  original : NativeRootForest.Job A T
  clock : Shape none original.tree

def Job.enter (task : Job A T) (rows : GraphRows G point) (read : Reader A T task.original.tree)
    (book : Book A T) :=
  let j := task.original
  NativeClockPhysical.root j.location rows read task.clock (j.opening book) (j.cap book)
    (j.window_bounds book) (j.initial book)

def Job.record (task : Job A T) (rows : GraphRows G point) (read : Reader A T task.original.tree)
    (book : Book A T) : NativeRootForest.Executed A T × Work :=
  let out := task.enter rows read book
  let actual := out.state.samples.reverse.map Sample.reading
  (⟨task.original,book,out.state,actual⟩,out.work)

/-- The archived record is exactly one decorated native plan, including
the actual serials and all inherited LCA gates at every virtual ticket. -/
theorem Job.native (task : Job A T) (rows : GraphRows G point) (read : Reader A T task.original.tree)
    (book : Book A T) :
    let j := task.original
    ∃ p : Plan (State A T j.tree) j.tree (j.opening book) (j.cap book),
      (task.record rows read book).1.result=NativeSchedule.run (NativePhysicalCalendar.decorate j.location rows p id id)
        book.next (j.initial book) := by
  let j := task.original
  let out := task.enter rows read book
  obtain ⟨p,finish⟩ := out.executed
  let physical := NativeSchedule.run (NativePhysicalCalendar.decorate j.location rows p id id) book.next (j.initial book)
  change physical.1=out.state at finish
  obtain ⟨_,archive⟩ := NativePhysicalCalendar.decorate_run j.location rows p id id book.next (j.initial book) rfl
  have same : (NativePhysicalCalendar.liftReading (id : MarkTree.Site j.tree → MarkTree.Site j.tree) id)=id := by
    funext x;cases x;rfl
  have empty : (j.initial book).samples=[] := rfl
  change physical.1.samples.map Sample.reading = _ at archive
  rw [same,List.map_id_fun,empty,List.map_nil,List.append_nil,finish] at archive
  refine ⟨p,Prod.ext finish.symm ?_⟩
  change out.state.samples.reverse.map Sample.reading=physical.2
  rw [List.map_reverse,archive,List.reverse_reverse]
  rfl

theorem Job.archive (task : Job A T) (rows : GraphRows G point) (read : Reader A T task.original.tree)
    (book : Book A T) (src : V) (sound : Sound G src point book.physical) :
    let j := task.original
    let x := (task.record rows read book).1
    Valid j.location rows src x.result.1 ∧
      NativeSchedule.Serial book.next (x.readings.map Reading.event) ∧
      (∀ i, NativeCuts.Occurrences (lowerCut (j.opening book)) (j.cap book) (x.readings.map fun r => r.cut i)) ∧
      (∀ r∈x.readings, NativeSchedule.Positioned (j.opening book) (j.cap book) r) ∧
      x.after.next=book.next+x.readings.length := by
  let j := task.original
  obtain ⟨plan,eq⟩ := task.native rows read book
  have start := NativePhysicalCalendar.initial_valid j.location rows book (j.quote book) (j.opening book) src sound
  have correct := NativePhysicalCalendar.interpreted j.location rows plan (j.initial book) src start
  dsimp only
  unfold NativeRootForest.Executed.after NativeRootForest.Executed.readings
  rw [eq]
  exact ⟨correct.1,correct.2.1,correct.2.2.1,correct.2.2.2.1,correct.2.2.2.2.1⟩

structure Output (A T : Type*) where
  book : Book A T
  opened : List (NativeRootForest.Executed A T)
  work : Work

/-- Root activation reads the evolving physical scalar archive. The
executable cold lookup checks all addressed descendants and reports each
such inspection through its counter. -/
def run (rows : GraphRows G point) (seeds : List Nat) : List (Job A T) → Book A T → Output A T
  | [],book => ⟨book,[],{}⟩
  | task::tail,book =>
    if GraphForest.rootEnabled seeds book task.original.id then
      let now := task.record rows (NativeClockPhysical.reference task.original.location) book
      let rest := run rows seeds tail now.1.after
      ⟨rest.book,now.1::rest.opened,now.2.add rest.work⟩
    else run rows seeds tail book

theorem physical (rows : GraphRows G point) (seeds : List Nat) (tasks : List (Job A T)) (book : Book A T)
    (src : V) (valid : Sound G src point book.physical) : Sound G src point (run rows seeds tasks book).book.physical := by
  induction tasks generalizing book with
  | nil => exact valid
  | cons task tail ih =>
    rw [run]
    split
    · exact ih _ (task.archive rows (NativeClockPhysical.reference task.original.location) book src valid).1.1
    · exact ih _ valid

end UndirectedSSSP.NativeClockJobs
