import NativeWarmPaths

/-! Initialize the online heavy-path depth cursor from the real handles of a
native job. The physical callback's finished bit proves uniqueness. A
covered run exhausts exactly the handles discovered by the static leaf scan. -/

noncomputable section

namespace UndirectedSSSP.NativeWarmRegistration

open scoped NNReal
open MarkTree (Site)
open NativeCuts (Cut)
open NativeSchedule (Reading Plan)
open NativePhysicalCalendar (Addressing Sample State)
open NativeRootForest (Job)
open NativeWarmPaths (Spine)
open PhysicalBusiness (GraphRows)
open ProxyCalendar (Fire)
open ClosedPhysicalRoot (Book)

local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock

variable {A T V Id : Type*} {tree : MarkTree.Tree ℝ}
  {g : OriginalOutput.Graph V ℝ≥0 Id} {point : T → V}

/-- Traverse only the static tree. The accumulator preserves left-to-right
order without repeated concatenation of the left subtree's output. -/
def collect : (g : MarkTree.Tree ℝ) → (Site g → Option A) → List A → List A
  | .vertex m,atSite,tail => (atSite (.vertex m)).elim tail (·::tail)
  | .join l _ r,atSite,tail =>
    collect l (atSite ∘ Site.left) (collect r (atSite ∘ Site.right) tail)

private theorem collect_append (atSite : Site tree → Option A) (tail : List A) :
    collect tree atSite tail = collect tree atSite [] ++ tail := by
  induction tree generalizing tail with
  | vertex m => cases eq : atSite (.vertex m) <;> simp [collect,eq]
  | join l w r il ir =>
    simp only [collect]
    rw [il _ (collect r _ tail),ir _ tail,il _ (collect r _ []),List.append_assoc]

private theorem collect_mem (atSite : Site tree → Option A) (a : A) (tail : List A) :
    a ∈ collect tree atSite tail ↔ (∃ site, atSite site = some a) ∨ a ∈ tail := by
  induction tree generalizing tail with
  | vertex m =>
    have only : (∃ site, atSite site = some a) ↔ atSite (.vertex m) = some a :=
      ⟨fun ⟨site,h⟩ => by cases site; exact h,fun h => ⟨_,h⟩⟩
    cases eq : atSite (.vertex m) <;> simp [collect,only,eq,eq_comm]
  | join l w r il ir =>
    simp only [collect,il,ir,Function.comp_apply]
    constructor
    · rintro (⟨x,h⟩ | ⟨y,h⟩ | tail)
      · exact .inl ⟨.left x,h⟩
      · exact .inl ⟨.right y,h⟩
      · exact .inr tail
    · rintro (⟨site,h⟩ | tail)
      · cases site with
        | left x => exact .inl ⟨x,h⟩
        | right y => exact .inr (.inl ⟨y,h⟩)
      · exact .inr (.inr tail)

private theorem collect_unique (atSite : Site tree → Option A)
    (unique : ∀ x y a, atSite x = some a → atSite y = some a → x = y) :
    (collect tree atSite []).Nodup := by
  induction tree with
  | vertex m => cases eq : atSite (.vertex m) <;> simp [collect,eq]
  | join l w r il ir =>
    rw [collect,collect_append]
    apply List.nodup_append.mpr
    refine ⟨il _ (fun x y a hx hy => Site.left.inj (unique _ _ a hx hy)),
      ir _ (fun x y a hx hy => Site.right.inj (unique _ _ a hx hy)),?_⟩
    intro a ha b hb eq
    subst b
    obtain ⟨x,hx⟩ := ((collect_mem _ _ []).mp ha).resolve_right (List.not_mem_nil)
    obtain ⟨y,hy⟩ := ((collect_mem _ _ []).mp hb).resolve_right (List.not_mem_nil)
    have impossible := unique (.left x) (.right y) a hx hy
    cases impossible

private structure Sampled (loc : Addressing A T tree) (state : State A T tree) : Prop where
  unique : (state.samples.map Sample.handle).Nodup
  finished : ∀ o ∈ state.samples, state.machine.finished o.handle = true
  assigned : ∀ o ∈ state.samples, loc.handle o.reading.address = some o.handle

variable [DecidableEq A] [DecidableEq T]

private theorem act_sampled (loc : Addressing A T tree) (rows : GraphRows g point)
    (site : Site tree) (a : A) (cuts : Site tree → Cut ℝ) (f : Fire)
    (state : State A T tree) (before : Sampled loc state)
    (assigned : loc.handle site = some a) (available : state.machine.finished a = false) :
    Sampled loc (NativePhysicalCalendar.act loc rows site a cuts f state) := by
  let res := ClosedPhysicalRoot.work loc.ports rows (NativePhysicalCalendar.cutsFor loc cuts) a f.key state.book
  let next := {state.machine with body := res.1,finished := fun x => x == a || state.machine.finished x}
  have unchanged (os : List (WindowExhaustion.Offer A)) (m : WindowExhaustion.Machine A (Book A T)) :
      (os.foldl WindowExhaustion.update m).finished = m.finished := by
    induction os generalizing m with
    | nil => rfl
    | cons o tail ih => exact ih (WindowExhaustion.update m o)
  constructor
  · change (a::state.samples.map Sample.handle).Nodup
    apply List.nodup_cons.mpr
    refine ⟨?_,before.unique⟩
    rintro seen
    obtain ⟨o,found,eq⟩ := List.mem_map.mp seen
    have done := before.finished o found
    simp [eq,available] at done
  · intro o found
    change (res.2.foldl WindowExhaustion.update next).finished o.handle = true
    rw [unchanged]
    rcases List.mem_cons.mp found with rfl | earlier
    · simp [next]
    · simp [next,before.finished o earlier]
  · intro o found
    rcases List.mem_cons.mp found with rfl | earlier
    · exact assigned
    · exact before.assigned o earlier

private theorem licensed {full sub : MarkTree.Tree ℝ} (loc : Addressing A T full) (rows : GraphRows g point)
    {lo : ℝ} {hi : Cut ℝ} (plan : Plan (State A T full) sub lo hi)
    (embed : Site sub → Site full) (lift : (Site sub → Cut ℝ) → Site full → Cut ℝ) :
    ScalarExecution.Licensed (fun before _ after => Sampled loc before → Sampled loc after)
      (NativePhysicalCalendar.decorate loc rows plan embed lift) := by
  induction plan with
  | skip => trivial
  | choose _ branch ih => exact fun s => ih s embed lift
  | @leaf m lo hi bounds template =>
    cases assigned : loc.handle (embed (.vertex m)) with
    | none => simp [NativePhysicalCalendar.decorate,assigned,ScalarExecution.Licensed]
    | some a =>
      simp only [NativePhysicalCalendar.decorate,assigned,ScalarExecution.Licensed,ScalarExecution.SoundAction]
      intro s f chosen serial prior
      have live : s.machine.finished a = false := by
        cases done : s.machine.finished a
        · rfl
        · simp [NativePhysicalCalendar.leafAction,done] at chosen
      exact act_sampled loc rows _ a _ _ s prior assigned live
  | cell _ _ _ il ir => exact ⟨il _ _,ir _ _⟩
  | next _ _ _ il ir => exact ⟨il _ _,ir _ _⟩
  | within _ _ _ ih => exact ih _ _

private theorem sampled (job : Job A T) (rows : GraphRows g point) (book : Book A T) :
    Sampled job.location (job.run rows book).result.1 := by
  let template := NativeSchedule.compile (job.layout book) (job.opening book) (job.cap book) (job.window_bounds book)
  let plan := NativePhysicalCalendar.decorate job.location rows template id id
  have steps := ScalarExecution.executed (fun s _ t => Sampled job.location s → Sampled job.location t)
    plan (licensed job.location rows template id id) book.next (job.initial book)
  have invariant {n : Nat} {a b : State A T job.tree} {xs : List Fire}
      (chain : ScalarExecution.Chain (fun s _ t => Sampled job.location s → Sampled job.location t) n a xs b) :
      Sampled job.location a → Sampled job.location b := by
    induction chain with
    | nil => exact id
    | cons _ step _ ih => exact ih ∘ step
  exact invariant steps ⟨.nil,by simp [Job.initial,NativePhysicalCalendar.initial],
    by simp [Job.initial,NativePhysicalCalendar.initial]⟩

/-- An opened job reports precisely one reading for each installed native
handle if it exhausts its registered leaves. The static scan is independent
of the relative order of the callbacks. -/
theorem registered_sites (job : Job A T) (rows : GraphRows g point) (book : Book A T)
    (inverse : ∀ site a, job.location.handle site = some a → job.location.address a = site)
    (covered : job.Covers rows book) :
    ((collect job.tree job.location.handle []).map job.location.address).Perm
      ((job.run rows book).readings.map Reading.address) := by
  let result := job.run rows book
  have facts := sampled job rows book
  have perm : (collect job.tree job.location.handle []).Perm (result.samples.map Sample.handle) := by
    apply (List.perm_ext_iff_of_nodup (collect_unique _ (fun x y a hx hy => (inverse x a hx).symm.trans (inverse y a hy))) facts.unique).mpr
    intro a
    rw [collect_mem,List.mem_map]
    constructor
    · rintro (⟨x,hx⟩ | absent)
      · exact covered a (job.owns x a hx)
      · contradiction
    · rintro ⟨o,found,rfl⟩
      exact .inl ⟨o.reading.address,facts.assigned o found⟩
  have mapEq : (result.samples.map Sample.handle).map job.location.address =
      (result.samples.map Sample.reading).map Reading.address := by
    simp only [List.map_map]
    exact List.map_congr_left fun o ho => inverse _ _ (facts.assigned o ho)
  let template := NativeSchedule.compile (job.layout book) (job.opening book) (job.cap book) (job.window_bounds book)
  have native := (NativePhysicalCalendar.decorate_run job.location rows template id id book.next
    (job.initial book) rfl).2
  have unchanged : (NativePhysicalCalendar.liftReading (tree := job.tree) id id) = id := by
    funext x; rfl
  have samples : result.samples.map Sample.reading = result.readings.reverse := by
    simpa only [result,NativeRootForest.Executed.samples,NativeRootForest.Executed.readings,Job.run,
      NativePhysicalCalendar.run,NativePhysicalCalendar.compile,template,unchanged,List.map_id_fun,id_eq,
      List.map_nil,List.append_nil,Job.initial,NativePhysicalCalendar.initial] using native
  have same := perm.map job.location.address
  rw [mapEq,samples] at same
  exact same.trans ((List.reverse_perm result.readings).map Reading.address)

/-- A native sweep that reaches its cap supplies the actual callback roster
from its input handles. Each online step needs its current event only. -/
theorem covered_work (job : Job A T) (rows : GraphRows g point) (book : Book A T) (p : Spine job.tree)
    (inverse : ∀ site a, job.location.handle site = some a → job.location.address a = site)
    (install : ∀ a, job.handles.Owns a → NativeCalendarCoverage.Installed job.location a)
    (complete : NativeCalendarCoverage.Sweep (State A T job.tree)
      (NativeSchedule.compile (job.layout book) (job.opening book) (job.cap book) (job.window_bounds book))) :
    let registered := (collect job.tree job.location.handle []).map (p.depth ∘ job.location.address)
    let arrivals := (job.run rows book).readings.map (p.depth ∘ Reading.address)
    let online := WarmCursor.replay (WarmCursor.prepare p.width registered) arrivals
    online.sweep = WarmDepths.run arrivals ∧ online.probes ≤ arrivals.length+p.width := by
  have covers := NativeCalendarCoverage.covers_of_sweep job rows book inverse install complete
  let log : List (Reading job.tree) := (job.run rows book).readings
  let handles := collect job.tree job.location.handle []
  have perm := registered_sites job rows book inverse covers
  change (handles.map job.location.address).Perm (log.map Reading.address) at perm
  have eq : (handles.map (p.depth ∘ job.location.address)).Perm (log.map (p.depth ∘ Reading.address)) := by
    simpa only [List.map_map] using perm.map p.depth
  refine WarmCursor.registered_replay p.width _ _ ?_ eq
  intro d member
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp member
  exact Nat.min_le_right _ _

end UndirectedSSSP.NativeWarmRegistration
