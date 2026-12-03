import NativeRootLayout
import TightTreeRecovery

/-! Exact output of the positive, connected one-root reference execution.
Replay is a proof about its actual observations, not an extra solver step. -/

noncomputable section

namespace UndirectedSSSP.NativeRootExact

open scoped NNReal
open NativeRootLayout (Input)
open NativePhysicalCalendar (Addressing State Sample)
open NativeSchedule (Plan Reading lowerCut)
open NativeCuts (Clock Cut)
open MarkTree (Site)
open LocalCopies (Copy)
open RawRetirement (Bank Event)

local instance : Clock ℝ := ProxyCalendar.realClock

variable {A T V Id : Type*} [DecidableEq A] [DecidableEq T]
variable {g : OriginalOutput.Graph V ℝ≥0 Id} {point : T → V}

def rawEvent {tree : MarkTree.Tree ℝ} (loc : Addressing A T tree) (r : Reading tree) : Event T ℝ≥0 :=
  ⟨[],ClosedPhysicalRoot.gate loc.ports (NativePhysicalCalendar.cutsFor loc r.cut) r.event⟩

def replay {tree : MarkTree.Tree ℝ} (loc : Addressing A T tree) (rows : PhysicalBusiness.GraphRows g point)
    (b : Bank T ℝ≥0) (readings : List (Reading tree)) : Bank T ℝ≥0 :=
  readings.foldl (fun bank r => RawRetirement.observe bank rows.internal rows.tickets (rawEvent loc r)) b

theorem action_raw {tree : MarkTree.Tree ℝ} (loc : Addressing A T tree) (rows : PhysicalBusiness.GraphRows g point)
    (quiet : rows.batches = []) (site : Site tree) (handle : A) (cuts : Site tree → Cut ℝ)
    (fire : ProxyCalendar.Fire) (state : State A T tree) :
    (NativePhysicalCalendar.act loc rows site handle cuts fire state).book.physical.bank =
      RawRetirement.observe state.book.physical.bank rows.internal rows.tickets (rawEvent loc ⟨fire,site,cuts⟩) := by
  rw [NativePhysicalCalendar.act_book]
  unfold ClosedPhysicalRoot.work PhysicalBusiness.GraphRows.deliver
  rw [quiet]
  rfl

private theorem liftLeft {l r full : MarkTree.Tree ℝ} (cell : NativeCuts.Slice ℝ)
    (embed : Site (.join l cell.width r) → Site full)
    (lift : (Site (.join l cell.width r) → Cut ℝ) → Site full → Cut ℝ) (reading : Reading l) :
    NativePhysicalCalendar.liftReading embed lift (NativeSchedule.fromLeft (r := r) cell reading) =
      NativePhysicalCalendar.liftReading (embed ∘ Site.left) (fun cuts => lift (PhysicalBusiness.leftView cell cuts)) reading :=
  rfl

private theorem liftRight {l r full : MarkTree.Tree ℝ} (cell : NativeCuts.Slice ℝ)
    (embed : Site (.join l cell.width r) → Site full)
    (lift : (Site (.join l cell.width r) → Cut ℝ) → Site full → Cut ℝ) (reading : Reading r) :
    NativePhysicalCalendar.liftReading embed lift (NativeSchedule.fromRight (l := l) cell reading) =
      NativePhysicalCalendar.liftReading (embed ∘ Site.right) (fun cuts => lift (PhysicalBusiness.rightView cell cuts)) reading :=
  rfl

/-- With no business rows, the native callbacks' physical banks are exactly
the raw callbacks from their actual typed cut readings. -/
theorem replay_decorated {full tree : MarkTree.Tree ℝ} (loc : Addressing A T full) (rows : PhysicalBusiness.GraphRows g point)
    (quiet : rows.batches = []) {lo : ℝ} {hi : Cut ℝ} (plan : Plan (State A T full) tree lo hi)
    (embed : Site tree → Site full) (lift : (Site tree → Cut ℝ) → Site full → Cut ℝ)
    (serial : Nat) (state : State A T full) :
    let out := NativeSchedule.run (NativePhysicalCalendar.decorate loc rows plan embed lift) serial state
    out.1.book.physical.bank = replay loc rows state.book.physical.bank
      (out.2.map (NativePhysicalCalendar.liftReading embed lift)) := by
  classical
  induction plan generalizing serial state with
  | skip => rfl
  | choose _ current ih => exact ih state embed lift serial state
  | @leaf m lo hi bounds template =>
    let site := embed (.vertex m)
    let cuts := lift (fun _ => hi)
    cases chosen : loc.handle site with
    | none => simp [NativePhysicalCalendar.decorate, NativeSchedule.run, site, chosen, replay]
    | some handle =>
      have installed : NativePhysicalCalendar.decorate loc rows (.leaf m bounds template) embed lift =
          .leaf m bounds (NativePhysicalCalendar.leafAction loc rows site handle cuts) := by
        have named : loc.handle (embed (.vertex m)) = some handle := chosen
        simp only [NativePhysicalCalendar.decorate,named]
        rfl
      rw [installed]
      by_cases done : state.machine.finished handle = true
      · simp [NativeSchedule.run, NativePhysicalCalendar.leafAction, done, replay]
      · let f := ClosedPhysicalRoot.event loc.ports handle (state.machine.key handle) state.book.next
        have pending : (NativePhysicalCalendar.leafAction loc rows site handle cuts).pending state = some f := by
          simp [NativePhysicalCalendar.leafAction, done, f]
        by_cases inside : NativeSchedule.Contains lo hi f.key
        · simp only [NativeSchedule.run, pending, ite_eq_left inside, List.map_cons, List.map_nil]
          exact action_raw loc rows quiet site handle cuts {f with serial := serial} state
        · simp [NativeSchedule.run, pending, inside, replay]
  | cell cell left right il ir =>
    let early := NativeSchedule.run (NativePhysicalCalendar.decorate loc rows left (embed ∘ Site.left)
      (fun c => lift (PhysicalBusiness.leftView cell c))) serial state
    let late := NativeSchedule.run (NativePhysicalCalendar.decorate loc rows right (embed ∘ Site.right)
      (fun c => lift (PhysicalBusiness.rightView cell c))) (serial+early.2.length) early.1
    have first := il (embed ∘ Site.left) (fun c => lift (PhysicalBusiness.leftView cell c)) serial state
    have last := ir (embed ∘ Site.right) (fun c => lift (PhysicalBusiness.rightView cell c)) (serial+early.2.length) early.1
    change late.1.book.physical.bank = replay loc rows state.book.physical.bank
      (((early.2.map (NativeSchedule.fromLeft cell)) ++ (late.2.map (NativeSchedule.fromRight cell))).map
        (NativePhysicalCalendar.liftReading embed lift))
    rw [last,first]
    simp only [replay,List.map_append,List.map_map,Function.comp_def,liftLeft,liftRight,List.foldl_append]
    rfl
  | within _ _ _ ih => exact ih embed lift serial state
  | next first _ rest il ir =>
    let early := NativeSchedule.run (NativePhysicalCalendar.decorate loc rows first embed lift) serial state
    let late := NativeSchedule.run (NativePhysicalCalendar.decorate loc rows rest embed lift) (serial+early.2.length) early.1
    change late.1.book.physical.bank = replay loc rows state.book.physical.bank
      ((early.2 ++ late.2).map (NativePhysicalCalendar.liftReading embed lift))
    rw [ir embed lift (serial+early.2.length) early.1,il embed lift serial state]
    simp only [replay,List.map_append,List.foldl_append]
    rfl


omit [DecidableEq A] in
private theorem replay_last {tree : MarkTree.Tree ℝ} (loc : Addressing A T tree) (rows : PhysicalBusiness.GraphRows g point)
    (b : Bank T ℝ≥0) {last : Reading tree} {rs : List (Reading tree)} (tail : rs.getLast? = some last) :
    (rawEvent loc last,replay loc rows b rs) ∈
      RawRetirement.stream rows.internal rows.tickets (rs.map (rawEvent loc)) b := by
  induction rs generalizing b with
  | nil => contradiction
  | cons first rest ih =>
    cases rest with
    | nil =>
      have same : first = last := Option.some.inj tail
      subst last
      exact List.mem_cons_self ..
    | cons second later =>
      exact List.mem_cons_of_mem _ (ih (RawRetirement.observe b rows.internal rows.tickets (rawEvent loc first))
        (List.getLast?_cons_cons ▸ tail))

private theorem earlier_last {α : Type*} {rel : α → α → Prop} (refl : ∀ a, rel a a)
    {seq : List α} (order : seq.Pairwise rel) {a b : α} (member : a ∈ seq) (last : seq.getLast? = some b) : rel a b := by
  induction seq with
  | nil => contradiction
  | cons head rest ih =>
    cases rest with
    | nil =>
      have same : head = b := Option.some.inj last
      have aa : a = head := by simpa using member
      rw [aa,← same]
      exact refl _
    | cons next later =>
      have tail : (next :: later).getLast? = some b := List.getLast?_cons_cons ▸ last
      rcases List.mem_cons.mp member with rfl | later
      · exact (List.pairwise_cons.mp order).1 b (List.mem_of_getLast? tail)
      · exact ih (List.pairwise_cons.mp order).2 later tail

variable {n m : Nat}

private theorem start_bank (input : Input n m) :
    input.start.book.physical.bank = RawRetirement.initial (ExecutionBridge.sourceOffers input.source) := by
  simp only [Input.start, NativePhysicalCalendar.initial, GraphForest.initial, PhysicalBusiness.initial,
    PhysicalBusiness.put, RawRetirement.emptyBank, RawRetirement.initial, ExecutionBridge.sourceOffers, Input.sourceCopy,
    RawRetirement.relax, Hardening.Length.zero_add]

private theorem replay_input (input : Input n m) :
    input.run.1.book.physical.bank = replay input.addressing input.rows
      (RawRetirement.initial (ExecutionBridge.sourceOffers input.source)) input.run.2 := by
  have h := replay_decorated input.addressing input.rows rfl
    (NativeSchedule.compile input.layout 0 input.upperCut input.bounds) id id input.start.book.next input.start
  have same : (NativePhysicalCalendar.liftReading (id : Site input.tree → Site input.tree) id) = id := by
    funext r
    cases r
    rfl
  change input.run.1.book.physical.bank = replay input.addressing input.rows input.start.book.physical.bank
    (input.run.2.map (NativePhysicalCalendar.liftReading id id)) at h
  simpa only [same,List.map_id_fun,id_eq,start_bank] using h

private theorem calendar (input : Input n m) :
    ExecutionBridge.CheckedCalendar input.edges (OriginalLocal.graph input.edges input.marked)
      (LocalAdmission.macroRow input.edges (OriginalLocal.forest input.edges input.marked)) input.source
      (input.run.2.map (rawEvent input.addressing)) := by
  intro e seen
  obtain ⟨r,actual,rfl⟩ := List.mem_map.mp seen
  have position := (NativePhysicalCalendar.run_spec input.addressing input.rows input.layout 0 input.upperCut
    input.bounds input.start input.source input.start_sound).2.2.2.1 r actual
  refine ⟨fun _ _ h => False.elim (List.not_mem_nil h), ?_, ?_⟩
  · intro x w y leg due
    exact NativePhysicalCalendar.gate_predecessor input.addressing input.nonnegative position
      (x := x) (y := y) (.inr ⟨rfl,input.tight_paid leg⟩) due
  · intro x a z lower due
    exact ExecutionBridge.gate_down input.ports (NativePhysicalCalendar.cutsFor input.addressing r.cut) r.event
      (fun _ d e hd => by exact_mod_cast hd) lower due

private theorem final_exists (input : Input n m) : ∃ r, input.run.2.getLast? = some r := by
  cases found : input.run.2.getLast? with
  | none =>
    obtain ⟨o,_,_,_,present⟩ := input.observed input.source
    rw [List.getLast?_eq_none_iff.mp found] at present
    exact False.elim (List.not_mem_nil present)
  | some r => exact ⟨r,rfl⟩

/-- The last actual callback admits every original distance. Each handle
fired at its physical tree-route force, and every later cut includes the
cut of that handle's own firing. -/
theorem final_admits (input : Input n m) {r : Reading input.tree} (last : input.run.2.getLast? = some r)
    {v : Fin n} {d : ℝ≥0} (label : OriginalSSSP.labels input.edges input.source v = some d) :
    (r.cut (input.address v)).Admits d := by
  obtain ⟨o,seen,handle,price,observed⟩ := input.observed v
  have spec := NativePhysicalCalendar.run_spec input.addressing input.rows input.layout 0 input.upperCut
    input.bounds input.start input.source input.start_sound
  have logged := spec.1.2 o seen
  have site : o.reading.address = input.address v := by
    have assigned : some (input.address.symm o.reading.address) = some o.handle := logged.assigned
    rw [handle] at assigned
    simpa only [Equiv.apply_symm_apply] using (congrArg input.address (Option.some.inj assigned))
  have order : input.run.2.Pairwise (fun a b => (a.cut (input.address v)).Included (b.cut (input.address v))) := by
    apply List.pairwise_map.mp
    exact (spec.2.2.1 (input.address v)).chronological
  have inclusion := earlier_last (fun a => (a.cut (input.address v)).inc_refl) order observed last
  obtain ⟨_,a,b,cur,_,_,lookup,own,place⟩ := spec.2.2.2.1 o.reading observed
  have allows : (o.reading.cut (input.address v)).Admits (input.force v) := by
    rw [← site,lookup,← place,← price]
    exact own
  have le := (OriginalSSSP.exact_label label).2 _ (input.tree_walk input.source v)
  exact (r.cut (input.address v)).downward (by exact_mod_cast le) (inclusion allows)

private theorem final_post (input : Input n m) {r : Reading input.tree} (last : input.run.2.getLast? = some r) :
    RawRetirement.Postcondition (fun t => t = input.sourceCopy)
      (ExecutionBridge.Tight input.edges (OriginalLocal.graph input.edges input.marked)
        (LocalAdmission.macroRow input.edges (OriginalLocal.forest input.edges input.marked)) input.source)
      (ExecutionBridge.truth input.edges input.source) (rawEvent input.addressing r) input.run.1.book.physical.bank := by
  have listed := replay_last input.addressing input.rows
    (RawRetirement.initial (ExecutionBridge.sourceOffers input.source)) last
  rw [← replay_input] at listed
  exact ExecutionBridge.execute_protected (calendar input) listed

/-- A legal native copy of every original vertex has the exact original
shortest distance in the completed reference execution. -/
theorem retired_label (input : Input n m) {v : Fin n} {d : ℝ≥0}
    (label : OriginalSSSP.labels input.edges input.source v = some d) :
    ∃ c : Copy n, c.site = v ∧ input.run.1.book.physical.bank.done c = some d := by
  let mesh := OriginalLocal.graph input.edges input.marked
  let mac := LocalAdmission.macroRow input.edges (OriginalLocal.forest input.edges input.marked)
  have hasPath : ∃ c : Copy n, c.site = v ∧ RawRetirement.Protected (fun t => t = input.sourceCopy)
      (ExecutionBridge.Tight input.edges mesh mac input.source) c := by
    by_cases large : 2 ≤ n
    · obtain ⟨c,atV,_,path⟩ := ExecutionBridge.reachable_registered input.marked large label
      have atC : OriginalSSSP.labels input.edges input.source c.site = some d := atV ▸ label
      exact ⟨c,atV,path.protected atC⟩
    · have small : v = input.source := Fin.ext (by have hv := v.isLt; have hs := input.source.isLt; omega)
      exact ⟨input.sourceCopy,small.symm,.entry rfl⟩
  obtain ⟨c,site,good⟩ := hasPath
  obtain ⟨r,last⟩ := final_exists input
  have exactPrice : ExecutionBridge.truth input.edges input.source c = d := by
    simp only [ExecutionBridge.truth,site,label,Option.getD_some]
  refine ⟨c,site,?_⟩
  rw [← exactPrice]
  apply (final_post input last).2 good
  change ClosedPhysicalRoot.gate input.ports (NativePhysicalCalendar.cutsFor input.addressing r.cut)
    r.event c (ExecutionBridge.truth input.edges input.source c) = true
  rw [exactPrice]
  classical
  unfold ClosedPhysicalRoot.gate
  apply decide_eq_true
  refine .inr ⟨rfl,?_⟩
  change (r.cut (input.address c.site)).Admits (d : ℝ)
  rw [site]
  exact final_admits input last label


/-- Read the smallest retired physical value among the four copies at each
original vertex. The label producer never queries a reference distance. -/
def labels (input : Input n m) : Vector (Option ℝ≥0) n :=
  let done := input.run.1.book.physical.bank.done
  Vector.ofFn fun v => (RawRetirement.minimum done (LocalCopies.copies v)).map Prod.snd

theorem labels_exact (input : Input n m) (v : Fin n) :
    (labels input).get v = OriginalSSSP.labels input.edges input.source v := by
  let bank := input.run.1.book.physical.bank
  obtain ⟨d,ref,_⟩ := input.label_covered v
  obtain ⟨witness,owner,retired⟩ := retired_label input ref
  have witnessIn : witness ∈ LocalCopies.copies v := (LocalCopies.copies_mem v witness).mpr owner
  rw [ref]
  have read : (labels input).get v = (RawRetirement.minimum bank.done (LocalCopies.copies v)).map Prod.snd :=
    Vector.getElem_ofFn v.isLt
  rw [read]
  have spec := RawRetirement.minimum_spec bank.done (LocalCopies.copies v)
  cases chosen : RawRetirement.minimum bank.done (LocalCopies.copies v) with
  | none =>
    rw [chosen] at spec
    have impossible := spec witness witnessIn
    rw [retired] at impossible
    contradiction
  | some pair =>
    obtain ⟨c,z⟩ := pair
    rw [chosen] at spec
    have owner' := (LocalCopies.copies_mem v c).mp spec.1
    have original := ExecutionBridge.original_of_augmented (input.run_valid.1.1.2 c z spec.2.1)
    have lower := (OriginalSSSP.exact_label ref).2 z (owner' ▸ original)
    have upper := spec.2.2 witness witnessIn d retired
    exact congrArg some (le_antisymm upper lower)

theorem labels_correct (input : Input n m) : TightTreeRecovery.LabelsCorrect input.edges input.source (labels input) := by
  refine ⟨?_,?_⟩
  · intro v d read
    rw [labels_exact input v] at read
    exact OriginalSSSP.exact_label read
  · intro v d walk
    obtain ⟨value,read,_⟩ := OriginalSSSP.reachable_label walk
    exact ⟨value,(labels_exact input v).trans read⟩

/-- Exact original distances and an original-edge shortest-path tree from
one positive, connected, native reference run. -/
def finish (input : Input n m) : OutputChecker.Arrays n m ℝ≥0 :=
  TightTreeRecovery.finish input.edges input.source (labels input)

theorem finish_checked (input : Input n m) : OutputChecker.check (finish input) input.source = true :=
  TightTreeRecovery.finish_checked (labels_correct input) (fun a b => le_antisymm a b)

end UndirectedSSSP.NativeRootExact
