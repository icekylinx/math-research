import NativeColdPreserve

/-! The physical book retained by the sparse executor. Every sample
records the real graph callback with its own cut map, serial numbers
follow the incoming root book, and the book contains exactly one
callback for each handle marked finished by this root. -/

noncomputable section
namespace UndirectedSSSP.NativeColdArchive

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
variable (loc : Addressing A T g) (rows : GraphRows G point) (src : V) (base : Nat)

def events (xs : List (Sample A T g)) := (xs.map fun x => x.reading.event).reverse

structure Archive (book : Book A T) (xs : List (Sample A T g)) (finished : A → Bool) : Prop where
  sound : Sound G src point book.physical
  logged : ∀x∈xs,Logged loc rows x book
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
    (fresh : s.machine.finished a=false) : Law loc rows src base (NativePhysicalCalendar.act loc rows x a cuts fire s) := by
  let o := NativePhysicalCalendar.act loc rows x a cuts fire s
  let event := ClosedPhysicalRoot.event loc.ports a fire.key s.book.next
  let obs : Sample A T g := ⟨a,⟨event,x,cuts⟩,s.book.physical,
    rows.passive (ClosedPhysicalRoot.gate loc.ports (NativePhysicalCalendar.cutsFor loc cuts)) event s.book.physical⟩
  have archive : o.samples=obs::s.samples := rfl
  have next : o.book.next=s.book.next+1 := by
    change (NativePhysicalCalendar.act ..).book.next=s.book.next+1
    rw [NativePhysicalCalendar.act_book];rfl
  have finished : o.machine.finished=fun b => b==a || s.machine.finished b := (ClosedPhysicalRoot.delivered _ _).2
  have gone : a∉s.samples.map Sample.handle := by
    intro mem;have yes := (old.marked a).mpr mem;rw [fresh] at yes;contradiction
  have physical := NativePhysicalCalendar.act_valid loc rows x a assigned cuts fire s src ⟨old.sound,old.logged⟩
  change Archive loc rows src base o.book o.samples o.machine.finished
  refine ⟨physical.1,physical.2,?_,?_,?_,?_⟩
  · rw [next,archive,List.length_cons,old.count];omega
  · have append := old.serial.append (NativeSchedule.Serial.one (base+(events s.samples).length) event
          (by simpa [event,ClosedPhysicalRoot.event,events] using old.count))
    simpa [events,archive,obs] using append
  · rw [archive,List.map_cons];exact List.nodup_cons.mpr ⟨gone,old.unique⟩
  · intro who
    rw [finished,archive,List.map_cons]
    simp [old.marked,obs]

end UndirectedSSSP.NativeColdArchive
