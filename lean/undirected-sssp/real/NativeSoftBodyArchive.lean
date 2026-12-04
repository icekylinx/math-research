import NativeCappedObservedTransactions

/-! Each sample carries the original directed row batches and the
passive snapshot of its observer's soft body. The count, callback
order and retiring handles are checked against the actual book. -/

noncomputable section
namespace UndirectedSSSP.NativeSoftBodyArchive

open scoped NNReal
open NativePhysicalCalendar (Addressing Sample Logged)
open OriginalOutput (Graph)
open PhysicalBusiness (GraphRows Sound)
open ClosedPhysicalRoot (Book)
open MarkTree (Site)
open NativeCuts (Cut)
open ProxyCalendar (Fire)
local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock

variable {A T V I : Type} {G : Graph V ℝ≥0 I} {point : T → V} [DecidableEq A] [DecidableEq T]
variable (loc : Addressing A T g) (rows : Site g → GraphRows G point) (src : V) (base : Nat)

def events (xs : List (Sample A T g)) := (xs.map fun x => x.reading.event).reverse

structure Archive (book : Book A T) (xs : List (Sample A T g)) (finished : A → Bool) : Prop where
  sound : Sound G src point book.physical
  logged : ∀x∈xs,Logged loc (rows x.reading.address) x book
  count : book.next=base+xs.length
  serial : NativeSchedule.Serial base (events xs)
  unique : (xs.map Sample.handle).Nodup
  marked : ∀a,finished a=true ↔ a∈xs.map Sample.handle

def Law (s : NativePhysicalCalendar.State A T g) := Archive loc rows src base s.book s.samples s.machine.finished

omit [DecidableEq A] in
theorem initial (book : Book A T) (force : A → ℝ) (lo : ℝ) (sound : Sound G src point book.physical) :
    Law loc rows src book.next (NativePhysicalCalendar.initial book force lo) := by
  refine ⟨sound,?_,rfl,NativeSchedule.Serial.empty _,.nil,?_⟩
  · intro _ absent;cases absent
  · simp [NativePhysicalCalendar.initial]

theorem acted (x : Site g) (a : A) (assigned : loc.handle x=some a) (cuts : Site g → Cut ℝ)
    (fire : Fire) (s : NativePhysicalCalendar.State A T g) (old : Law loc rows src base s)
    (fresh : s.machine.finished a=false) : Law loc rows src base (NativePhysicalCalendar.act loc (rows x) x a cuts fire s) := by
  let o := NativePhysicalCalendar.act loc (rows x) x a cuts fire s
  let event := ClosedPhysicalRoot.event loc.ports a fire.key s.book.next
  let obs : Sample A T g := ⟨a,⟨event,x,cuts⟩,s.book.physical,
    (rows x).passive (ClosedPhysicalRoot.gate loc.ports (NativePhysicalCalendar.cutsFor loc cuts)) event s.book.physical⟩
  have archive : o.samples=obs::s.samples := rfl
  have next : o.book.next=s.book.next+1 := by
    change (NativePhysicalCalendar.act ..).book.next=s.book.next+1
    rw [NativePhysicalCalendar.act_book];rfl
  have finished : o.machine.finished=fun b => b==a || s.machine.finished b := (ClosedPhysicalRoot.delivered _ _).2
  have gone : a∉s.samples.map Sample.handle := by
    intro mem;have yes := (old.marked a).mpr mem;rw [fresh] at yes;contradiction
  have sound : Sound G src point o.book.physical := by
    change Sound G src point (NativePhysicalCalendar.act ..).book.physical
    rw [NativePhysicalCalendar.act_book]
    let used := NativePhysicalCalendar.cutsFor loc cuts
    exact (rows x).sound (ClosedPhysicalRoot.gate loc.ports used) (fun _ y => used (loc.ports.destination y)) event _ old.sound
  have logged : ∀v∈o.samples,Logged loc (rows v.reading.address) v o.book := by
    intro v hv
    change Logged loc (rows v.reading.address) v (NativePhysicalCalendar.act ..).book
    rw [NativePhysicalCalendar.act_book]
    rw [archive] at hv
    rcases List.mem_cons.mp hv with rfl | past
    · exact ⟨assigned,List.mem_cons_self ..,List.mem_cons_self ..,rfl,rfl⟩
    · obtain ⟨placed,fired,saved,template,localSnapshot⟩ := old.logged v past
      exact ⟨placed,List.mem_cons_of_mem _ fired,List.mem_cons_of_mem _ saved,template,localSnapshot⟩
  change Archive loc rows src base o.book o.samples o.machine.finished
  refine ⟨sound,logged,?_,?_,?_,?_⟩
  · rw [next,archive,List.length_cons,old.count];omega
  · have append := old.serial.append (NativeSchedule.Serial.one (base+(events s.samples).length) event
          (by simpa [event,ClosedPhysicalRoot.event,events] using old.count))
    simpa [events,archive,obs] using append
  · rw [archive,List.map_cons];exact List.nodup_cons.mpr ⟨gone,old.unique⟩
  · intro who
    rw [finished,archive,List.map_cons]
    simp [old.marked,obs]

variable {pts : NativeClockGaps.Anchors A V}
theorem run (slots : NativeColdOffers.Handles A h) (leaders : Array (NativeSplitBlocks.Index h))
    (program : NativeColdProgram.Program G pts h k g) (lo : ℝ) (hi : Cut ℝ)
    (s : NativeColdPhysical.State A T g h) (old : Law loc rows src base (NativeColdPhysical.physical s)) :
    let out := NativeCappedKernel.begin slots leaders (NativeCappedObservedTransactions.visit slots loc rows) program lo hi s
    Law loc rows src base (NativeColdPhysical.physical out.1) := by
  apply NativeCappedObservedTransactions.run slots leaders loc rows (Archive loc rows src base) _ _ _ _ _ _ _ old
  intro x a named cuts z state fresh was
  exact acted loc rows src base x a named cuts _ state was fresh

end UndirectedSSSP.NativeSoftBodyArchive
