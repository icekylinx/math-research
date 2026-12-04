import NativeRetimePayment
import NativeCappedScalarOrder
import NativePhysicalCalendar
/-! Read a normalized callback at its existing registered address.
The old event, literal cut on each ticket, selected snapshot and
incoming physical book are preserved exactly. -/
noncomputable section
namespace UndirectedSSSP.NativeRetimeProjection
open scoped NNReal
open NativeCappedForest (ClockTree)
open NativeRetimePayment (Fits forward backward)
open NativePhysicalCalendar (Addressing Sample Logged)
open MarkTree (Site)
open ProxyCalendar.ObservedForest (barrier)
open ClosedPhysicalRoot (Book)
open OriginalOutput (Graph)
variable {A T V I : Type} {t u : ClockTree} (h : Fits t u)

def location (loc : Addressing A T t) : Addressing A T u :=
  ⟨loc.ports,loc.handle ∘ backward h,forward h ∘ loc.address⟩

def reading (r : NativeSchedule.Reading u) : NativeSchedule.Reading t :=
  ⟨r.event,backward h r.address,r.cut ∘ forward h⟩

def sample (x : Sample A T u) : Sample A T t := ⟨x.handle,reading h x.reading,x.before,x.snapshot⟩

theorem apply_cuts (loc : Addressing A T t) (x : Sample A T u) :
    NativePhysicalCalendar.cutsFor loc (sample h x).reading.cut=NativePhysicalCalendar.cutsFor (location h loc) x.reading.cut := rfl

theorem barrier_le (a b : Site t) : barrier (forward h a) (forward h b)≤barrier a b := by
  induction h with
  | leaf => cases a;cases b;rfl
  | join lo _ _ _ il ir =>
    cases a with
    | left a => cases b with
      | left b => exact il a b
      | right b => rfl
    | right a => cases b with
      | left b => exact lo
      | right b => exact ir a b

theorem oldBarrier (x : Sample A T u) (target : Site t) :
    barrier x.reading.address (forward h target)≤barrier (sample h x).reading.address target := by
  have low := barrier_le h (backward h x.reading.address) target
  rw [NativeRetimePayment.onto] at low
  exact low

theorem logged [DecidableEq A] [DecidableEq T] {g : Graph V ℝ≥0 I} {point : T→V} (loc : Addressing A T t)
    (rows : PhysicalBusiness.GraphRows g point) {b : Book A T} (s : Sample A T u)
    (got : Logged (location h loc) rows s b) : Logged loc rows (sample h s) b :=
  ⟨got.assigned,got.event,got.sample,got.template,got.passive⟩

def state (s : NativeColdPhysical.State A T u k) : NativeColdPhysical.State A T t k :=
  ⟨s.store,s.samples.map (sample h)⟩

theorem member (s : NativeColdPhysical.State A T u k) (x : Sample A T t) :
    x∈(state h s).samples ↔ ∃z∈s.samples,sample h z=x :=
  List.mem_map

theorem callbacks (s : NativeColdPhysical.State A T u k) :
    (state h s).samples.map Sample.handle=s.samples.map Sample.handle := by simp [state,List.map_map,sample,Function.comp_def]

end UndirectedSSSP.NativeRetimeProjection
