import NativeMatchedCost

/-! Bound the number of actual root callbacks and of the callbacks observed
by a sparse registered roster. The finished bit is set by the actual physical
action and ordinary row deliveries preserve it. -/

noncomputable section
namespace UndirectedSSSP.NativeCallbackVolume

open scoped NNReal
open MarkTree (Site)
open NativeSchedule (Plan Reading)
open NativePhysicalCalendar (Addressing State Sample)
open ClosedPhysicalRoot (Book)
open NativeRootForest (Job)
open NativePassiveDeltas (leaves ordinal position)

local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock

variable {A T V Id : Type*} [DecidableEq A] [DecidableEq T]
variable {g : OriginalOutput.Graph V ℝ≥0 Id} {point : T → V}

theorem ordinal_injective {tree : MarkTree.Tree ℝ} : Function.Injective (@ordinal tree) := by
  intro x
  induction x with
  | vertex => intro y _; cases y; rfl
  | left x ih =>
    intro y same
    cases y with
    | left z => exact congrArg Site.left (ih same)
    | right z => have h := NativePassiveDeltas.ordinal_lt x; simp only [ordinal] at same; omega
  | right x ih =>
    intro y same
    cases y with
    | left z => have h := NativePassiveDeltas.ordinal_lt z; simp only [ordinal] at same; omega
    | right z => exact congrArg Site.right (ih (Nat.add_left_cancel same))

private def address {tree : MarkTree.Tree ℝ} (s : Sample A T tree) := position s.reading.address

private def Once {tree : MarkTree.Tree ℝ} (loc : Addressing A T tree) (s : State A T tree) : Prop :=
  (s.samples.map address).Nodup ∧ ∀ o∈s.samples, loc.handle o.reading.address=some o.handle ∧ s.machine.finished o.handle=true

private theorem act_once {tree : MarkTree.Tree ℝ} (loc : Addressing A T tree) (rows : PhysicalBusiness.GraphRows g point)
    (x : Site tree) (a : A) (assigned : loc.handle x=some a) (cuts : Site tree → NativeCuts.Cut ℝ)
    (f : ProxyCalendar.Fire) (s : State A T tree) (fresh : s.machine.finished a=false) (h : Once loc s) :
    Once loc (NativePhysicalCalendar.act loc rows x a cuts f s) := by
  let done_ := NativePhysicalCalendar.act loc rows x a cuts f s
  have bits (b : A) : done_.machine.finished b=(b==a || s.machine.finished b) := by
    unfold done_ NativePhysicalCalendar.act
    rw [(ClosedPhysicalRoot.delivered _ _).2]
  constructor
  · change (position x::s.samples.map address).Nodup
    refine List.nodup_cons.mpr ⟨?_,h.1⟩
    intro found
    obtain ⟨o,mem,same⟩ := List.mem_map.mp found
    have atLeaf : o.reading.address=x := ordinal_injective (congrArg Fin.val same)
    obtain ⟨owns,active⟩ := h.2 o mem
    rw [atLeaf,assigned] at owns
    exact Bool.noConfusion (fresh.symm.trans (Option.some.inj owns ▸ active))
  · intro o seen
    rcases List.mem_cons.mp seen with rfl | before
    · exact ⟨assigned,(bits a).trans (by simp)⟩
    · obtain ⟨owner,on⟩ := h.2 o before
      exact ⟨owner,(bits o.handle).trans (by simp [on])⟩

private theorem certified {full tree : MarkTree.Tree ℝ} (loc : Addressing A T full) (rows : PhysicalBusiness.GraphRows g point)
    {lo : ℝ} {hi : NativeCuts.Cut ℝ} (plan : Plan (State A T full) tree lo hi) (embed : Site tree → Site full)
    (lift : (Site tree → NativeCuts.Cut ℝ) → Site full → NativeCuts.Cut ℝ) :
    ScalarExecution.Licensed (fun s _ t => Once loc s → Once loc t) (NativePhysicalCalendar.decorate loc rows plan embed lift) := by
  induction plan with
  | skip => trivial
  | choose _ _ ih => exact fun s => ih s embed lift
  | @leaf m lo hi bounds template =>
    cases assigned : loc.handle (embed (.vertex m)) with
    | none => simp only [NativePhysicalCalendar.decorate,assigned,ScalarExecution.Licensed]
    | some a =>
      simp only [NativePhysicalCalendar.decorate,assigned,ScalarExecution.Licensed,ScalarExecution.SoundAction]
      intro s f pending serial start
      have fresh : s.machine.finished a=false := by
        cases value : s.machine.finished a with
        | false => rfl
        | true => simp [NativePhysicalCalendar.leafAction,value] at pending
      exact act_once loc rows _ a assigned _ _ s fresh start
  | cell _ _ _ ih jh => exact ⟨ih _ _,jh _ _⟩
  | within _ _ _ ih => exact ih embed lift
  | next _ _ _ ih jh => exact ⟨ih embed lift,jh embed lift⟩

private theorem chain {P : σ → Prop} {n : Nat} {s t : σ} {xs}
    (h : ScalarExecution.Chain (fun a _ b => P a → P b) n s xs t) (start : P s) : P t := by
  induction h with
  | nil => exact start
  | cons _ step _ ih => exact ih (step start)

/-- Even a layout that schedules the same leaf in many cells emits its
registered numeric address at most once. No coverage or calibration is needed. -/
theorem unique (rows : PhysicalBusiness.GraphRows g point) (j : Job A T) (book : Book A T) :
    ((j.run rows book).readings.map (fun r => position r.address)).Nodup := by
  let state := j.initial book
  let template := NativeSchedule.compile (j.layout book) (j.opening book) (j.cap book) (j.window_bounds book)
  let plan := NativePhysicalCalendar.decorate j.location rows template id id
  let result := j.run rows book
  have init : Once j.location state := ⟨by simp [state,NativeRootForest.Job.initial,NativePhysicalCalendar.initial],by simp [state,NativeRootForest.Job.initial,NativePhysicalCalendar.initial]⟩
  have final : Once j.location result.result.1 := chain (ScalarExecution.executed _ plan (certified j.location rows template id id) book.next state) init
  have pair := (NativePhysicalCalendar.decorate_run j.location rows template id id book.next state rfl).2
  have identity : (NativePhysicalCalendar.liftReading (id : Site j.tree → Site j.tree) id)=id := by funext r; cases r; rfl
  let out := NativeSchedule.run plan book.next state
  have view : out.1.samples.map Sample.reading=out.2.reverse := by
    simpa only [identity,List.map_id_fun,id_eq,show state.samples=[] from rfl,List.map_nil,List.append_nil] using pair
  have projected := congrArg (List.map (fun r : Reading j.tree => position r.address)) view
  simp only [List.map_map,List.map_reverse,Function.comp_def] at projected
  have distinct : (out.1.samples.map (fun o => position o.reading.address)).Nodup := final.1
  rw [projected] at distinct
  exact List.nodup_reverse.mp distinct

/-- The count for one registered body in a shared root includes only the
actual callbacks whose native addresses belong to its static roster. -/
theorem restricted (rows : PhysicalBusiness.GraphRows g point) (j : Job A T) (book : Book A T)
    (roster : List (Fin (leaves j.tree))) :
    ((j.run rows book).readings.filter (fun r => decide (position r.address∈roster))).length≤roster.length := by
  let readings := (j.run rows book).readings
  let selected := (readings.map fun r => position r.address).filter (fun i => decide (i∈roster))
  have nd : selected.Nodup := (unique rows j book).filter _
  have sub : selected⊆roster := fun _ mem => of_decide_eq_true (List.mem_filter.mp mem).2
  have size := (nd.subperm sub).length_le
  simpa only [selected,List.filter_map,List.length_map,Function.comp_def,readings] using size

theorem callbacks (rows : PhysicalBusiness.GraphRows g point) (j : Job A T) (book : Book A T) :
    (j.run rows book).readings.length≤leaves j.tree := by
  have h := restricted rows j book (List.finRange (leaves j.tree))
  simpa using h

end UndirectedSSSP.NativeCallbackVolume
