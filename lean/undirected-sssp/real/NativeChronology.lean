import NativeOfferDeadlines

/-! The actual native plan orders callbacks by the directed barrier at
their typed LCA. A receiver already fired before the analytical writer
has a bounded key without assigning a later offer to the receiver. -/

noncomputable section

namespace UndirectedSSSP.NativeChronology

open NativeCuts (Clock Cut Slice)
open NativeSchedule (Plan Reading lowerCut)
open ProxyCalendar.ObservedForest (Nonnegative barrier barrier_nonneg)

local instance : Clock ℝ := ProxyCalendar.realClock

/-- The concrete consecutive child runs have strictly separated serial
ranges, even when their keys fall in the same tagged slice. -/
private theorem serial_before {σ : Type*} {g h : MarkTree.Tree ℝ} {lo lo' : ℝ} {hi hi' : Cut ℝ}
    (first : Plan σ g lo hi) (second : Plan σ h lo' hi') (n : Nat) (state : σ)
    {x : Reading g} (prior : x ∈ (NativeSchedule.run first n state).2)
    {y : Reading h} (later : y ∈ (NativeSchedule.run second
      (n + (NativeSchedule.run first n state).2.length) (NativeSchedule.run first n state).1).2) :
    x.event.serial < y.event.serial := by
  let run := NativeSchedule.run first n state
  have firstRange := NativeSchedule.serials first n state
  have secondRange := NativeSchedule.serials second (n + run.2.length) run.1
  have before := (firstRange.range x.event (List.mem_map.mpr ⟨x,prior,rfl⟩)).2
  have after := (secondRange.range y.event (List.mem_map.mpr ⟨y,later,rfl⟩)).1
  exact before.trans_le (by simpa only [List.length_map,run] using after)

/-- Any earlier real visit is bounded by a later observation plus the
directed barrier from the later observation to the earlier one. The
proof uses that plan's actual child order and tagged slice bounds. -/
theorem already_fired {σ : Type*} {g : MarkTree.Tree ℝ} {lo : ℝ} {hi : Cut ℝ}
    (plan : Plan σ g lo hi) (positive : Nonnegative g) (n : Nat) (state : σ)
    {c y : Reading g} (current : c ∈ (NativeSchedule.run plan n state).2)
    (past : y ∈ (NativeSchedule.run plan n state).2) (serial : y.event.serial ≤ c.event.serial) :
    y.event.key ≤ c.event.key + barrier c.address y.address := by
  induction plan generalizing n state with
  | skip => simp [NativeSchedule.run] at current
  | choose _ _ ih => exact ih state positive n state current past serial
  | @leaf marked lo hi bounds action =>
    classical
    cases pending : action.pending state with
    | none => simp [NativeSchedule.run,pending] at current
    | some event =>
      by_cases fits : NativeSchedule.Contains lo hi event.key
      · have same : c = y := by
          simp only [NativeSchedule.run,pending,fits,ite_true,List.mem_singleton] at current past
          exact current.trans past.symm
        subst y
        exact le_add_of_nonneg_right (barrier_nonneg positive _ _)
      · simp [NativeSchedule.run,pending,fits] at current
  | @cell l r slice first second il ir =>
    let left := NativeSchedule.run first n state
    let right := NativeSchedule.run second (n + left.2.length) left.1
    change c ∈ left.2.map (NativeSchedule.fromLeft slice) ++ right.2.map (NativeSchedule.fromRight slice) at current
    change y ∈ left.2.map (NativeSchedule.fromLeft slice) ++ right.2.map (NativeSchedule.fromRight slice) at past
    rcases List.mem_append.mp current with earlier | later
    · obtain ⟨c,atLeft,rfl⟩ := List.mem_map.mp earlier
      rcases List.mem_append.mp past with firstPast | secondPast
      · obtain ⟨y,atLeft',rfl⟩ := List.mem_map.mp firstPast
        exact il positive.2.1 n state atLeft atLeft' serial
      · obtain ⟨y,atRight,rfl⟩ := List.mem_map.mp secondPast
        exact (Nat.not_lt_of_ge serial (serial_before first second n state atLeft atRight)).elim
    · obtain ⟨c,atRight,rfl⟩ := List.mem_map.mp later
      rcases List.mem_append.mp past with firstPast | secondPast
      · obtain ⟨y,atLeft,rfl⟩ := List.mem_map.mp firstPast
        have before := (NativeSchedule.positioned first n state y atLeft).1.2
        have after := (NativeSchedule.positioned second (n + left.2.length) left.1 c atRight).1.1
        have endBound : y.event.key < slice.nominal + slice.width := lt_of_not_ge (slice.below_nominal_end before)
        have startBound := slice.start_le.trans after
        change y.event.key ≤ c.event.key + slice.width
        linarith
      · obtain ⟨y,atRight',rfl⟩ := List.mem_map.mp secondPast
        exact ir positive.2.2 (n + left.2.length) left.1 atRight atRight' serial
  | within _ _ _ ih => exact ih positive n state current past serial
  | @next g lo mid next hi first separate later il ir =>
    let before := NativeSchedule.run first n state
    let after := NativeSchedule.run later (n + before.2.length) before.1
    change c ∈ before.2 ++ after.2 at current
    change y ∈ before.2 ++ after.2 at past
    rcases List.mem_append.mp current with cEarly | cLate
    · rcases List.mem_append.mp past with yEarly | yLate
      · exact il positive n state cEarly yEarly serial
      · exact (Nat.not_lt_of_ge serial (serial_before first later n state cEarly yLate)).elim
    · rcases List.mem_append.mp past with yEarly | yLate
      · have below := separate (NativeSchedule.positioned first n state y yEarly).1.2
        have above := (NativeSchedule.positioned later (n + before.2.length) before.1 c cLate).1.1
        have older : y.event.key < next := lt_of_not_ge below
        exact ((older.le.trans above).trans (le_add_of_nonneg_right (barrier_nonneg positive _ _)))
      · exact ir positive (n + before.2.length) before.1 cLate yLate serial

private theorem chronological_cut {g : MarkTree.Tree ℝ} (reads : List (Reading g)) (site : MarkTree.Site g)
    (times : reads.Pairwise (fun x y => x.event.serial < y.event.serial))
    (cuts : (reads.map fun r => r.cut site).Pairwise (fun a b => a.Included b))
    {x y : Reading g} (past : x ∈ reads) (later : y ∈ reads) (before : x.event.serial ≤ y.event.serial) :
    (x.cut site).Included (y.cut site) := by
  induction reads with
  | nil => contradiction
  | cons first tail ih =>
    have clock := List.pairwise_cons.mp times
    have windows := List.pairwise_cons.mp cuts
    rcases List.mem_cons.mp past with rfl | xPast
    · rcases List.mem_cons.mp later with rfl | yLater
      · exact Cut.inc_refl _
      · exact windows.1 _ (List.mem_map.mpr ⟨y,yLater,rfl⟩)
    · rcases List.mem_cons.mp later with rfl | yLater
      · exact False.elim (Nat.not_lt_of_ge before (clock.1 x xPast))
      · exact ih clock.2 windows.2 xPast yLater

/-- Cut inclusion and the numeric frontier seen by a fixed real receiver
are nondecreasing over actual callback serials. -/
theorem cut_included {σ : Type*} {g : MarkTree.Tree ℝ} {lo : ℝ} {hi : Cut ℝ}
    (plan : Plan σ g lo hi) (serial : Nat) (state : σ) (site : MarkTree.Site g)
    {x y : Reading g} (past : x ∈ (NativeSchedule.run plan serial state).2)
    (later : y ∈ (NativeSchedule.run plan serial state).2) (before : x.event.serial ≤ y.event.serial) :
    (x.cut site).Included (y.cut site) := by
  have sorted := (NativeSchedule.serials plan serial state).sorted
  have chronological := (NativeSchedule.occurrences plan site serial state).chronological
  rw [List.pairwise_map] at sorted
  exact chronological_cut _ site sorted chronological past later before

private theorem endpoint_bound {g : MarkTree.Tree ℝ} {lo : ℝ} {hi : Cut ℝ}
    {read : Reading g} (position : NativeSchedule.Positioned lo hi read) (site : MarkTree.Site g)
    (distinct : read.address ≠ site) : (read.cut site).endpoint ≤ read.event.key + barrier read.address site := by
  by_contra! h
  have admit : (read.cut site).Admits (read.event.key + barrier read.address site) := by
    unfold Cut.Admits
    split
    · exact h.le
    · exact not_le.mpr h
  exact NativePhysicalCalendar.reading_writer_excluded position site distinct admit

section Forest

open scoped NNReal
open PhysicalBusiness (GraphRows)
open NativeRootForest (Job)

variable {A T V Id : Type*} [DecidableEq A] [DecidableEq T]
variable {graph : OriginalOutput.Graph V ℝ≥0 Id} {point : T → V}

/-- A previously emitted clamped offer of the same ideal scalar gives
the paper's two actual-receiver cases. An already-fired receiver uses
only the compiled chronology; a live receiver uses the earlier offer,
whose literal LCA cut cannot exceed the analytical writer's frontier. -/
theorem proxy_deadline (rows : GraphRows graph point) (job : Job A T) (book : ClosedPhysicalRoot.Book A T)
    (registered : NativePrices.Registered job.location.ports rows)
    (injective : Function.Injective (fun a => (job.location.ports.template a).address))
    (nonnegative : Nonnegative job.tree) {actual ideal receiver : Reading job.tree}
    (past : actual ∈ (job.run rows book).readings) (current : ideal ∈ (job.run rows book).readings)
    (seen : receiver ∈ (job.run rows book).readings) (ordered : actual.event.serial ≤ ideal.event.serial)
    (distinct : ideal.address ≠ receiver.address)
    (target : ProxyCalendar.Fire) (targetRoot : target.root = job.id) (address : target.address = receiver.event.address)
    (candidate limit : ℝ) (paid : ideal.event.key + barrier ideal.address receiver.address ≤ limit)
    (scalarBound : candidate ≤ limit)
    (emitted : ProxyCalendar.emit actual.event target candidate (fun _ => actual.cut receiver.address) ∈
      (job.run rows book).after.offers) :
    receiver.event.key ≤ limit := by
  let plan := NativePhysicalCalendar.compile job.location rows (job.layout book) (job.opening book)
    (job.cap book) (job.window_bounds book)
  let n := book.next
  let start := job.initial book
  by_cases already : receiver.event.serial ≤ ideal.event.serial
  · exact (already_fired plan nonnegative n start current seen already).trans paid
  · let offer := ProxyCalendar.emit actual.event target candidate (fun _ => actual.cut receiver.address)
    have older : offer.sentAt < receiver.event.serial := ordered.trans_lt (Nat.lt_of_not_ge already)
    have included := cut_included plan n start receiver.address past current ordered
    have middle := (ProxyCalendar.endpoint_mono included).trans
      (endpoint_bound (NativeSchedule.positioned plan n start ideal current) receiver.address distinct)
    have upper : offer.scalar ≤ limit := by
      change (if actual.event.root = target.root then max candidate (actual.cut receiver.address).endpoint else candidate) ≤ limit
      split
      · exact max_le scalarBound (middle.trans paid)
      · exact scalarBound
    have opening := (NativeSchedule.positioned plan n start ideal current).1.1
    have openingBound : job.opening book ≤ limit :=
      opening.trans ((le_add_of_nonneg_right (barrier_nonneg nonnegative ideal.address receiver.address)).trans paid)
    have fired : receiver.event ∈ (job.run rows book).fires := List.mem_map.mpr ⟨receiver,seen,rfl⟩
    exact (NativeOfferDeadlines.received_bound rows job book registered injective fired offer emitted older
      targetRoot address).trans (max_le openingBound upper)

end Forest

end UndirectedSSSP.NativeChronology
