import NativeCappedMemoryForest

/-! The real ordered agenda makes later roots inherit the final book of
every predecessor. A genuine earlier-root offer observed at the end
therefore activates its target, including if the callback making the
offer belongs to a different memory copy. -/

noncomputable section
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 2600000
namespace UndirectedSSSP.NativeCappedMemoryForest
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (Parameters)
open NativeMemoryJobs (Forest Handle capacity)
open NativeCopiedRows (Copy)
open NativePhysicalCalendar (Sample)
open ClosedPhysicalRoot (Book)
open GraphActivation (Extension)
variable {n m : Nat} {source : Fin n} {es : InputEdges n m ℝ≥0} {mask : SourceMask es source}
variable {q : mask.Quotient} {p : Parameters} {D : Forest q.addresses.size} {δ ε : ℝ} {slot : Fin (capacity q D)}
local notation "G" => OriginalRows.graph (HardeningPipeline.edges q.numerical)
local notation "H" => Handle q D
local notation "L" => NativeMemoryRegistration.raw q p D δ ε slot
local notation "R" => NativeCopiedReceipts.compiled L
local notation "J" => NativeCopiedForest.Job q.addresses.size (2*capacity q D) D.count
local notation "E" => Entry q p D δ ε slot
variable {js : List (NativeCopiedForest.Job q.addresses.size (2*capacity q D) D.count)}
  {start final_ : Book (Handle q D) (Handle q D)} {log : List (Entry q p D δ ε slot)}
variable (tr : Trace q p D δ ε slot js start log final_)

include tr in
theorem Trace.extends : Extension start final_ ∧ ∀o∈final_.offers,o∈start.offers ∨ ∃e∈log,o.sourceRoot=e.job.original.id := by
  induction tr with
  | nil => exact ⟨.refl _,fun _ old => .inl old⟩
  | skip _ _ _ ih => exact ih
  | step e _ ih =>
    have now := e.segment.2
    refine ⟨now.1.trans ih.1,?_⟩
    intro o member
    rcases ih.2 o member with early|⟨later,seen,id⟩
    · rcases now.2 o early with before|from_
      · exact .inl before
      · exact .inr ⟨e,List.mem_cons_self,from_⟩
    · exact .inr ⟨later,List.mem_cons_of_mem _ seen,id⟩

include tr in
theorem Trace.sublist : (log.map (·.job)).Sublist js := by
  induction tr with
  | nil => exact .slnil
  | skip j _ _ ih => exact ih.cons j
  | step e _ ih => exact ih.cons_cons e.job

include tr in
theorem Trace.contains (e : E) (included : e∈log) : Extension start e.before ∧ Extension e.after final_ := by
  induction tr with
  | nil => contradiction
  | skip _ _ _ ih => exact ih included
  | step head tail ih =>
    rcases List.mem_cons.mp included with rfl|mem
    · exact ⟨.refl _,tail.extends.1⟩
    · obtain ⟨before,after_⟩ := ih mem
      exact ⟨head.segment.2.1.trans before,after_⟩

include tr in
theorem Trace.chronological : log.Pairwise (fun a b => Extension a.after b.before) := by
  induction tr with
  | nil => exact .nil
  | skip _ _ _ ih => exact ih
  | step e tail ih => exact List.pairwise_cons.mpr ⟨fun j inside => (tail.contains j inside).1,ih⟩

include tr in
theorem Trace.active (sorted : js.Pairwise (fun x y => x.original.id<y.original.id)) (j : J) (member : j∈js)
    (on : GraphForest.rootEnabled (L).seeds final_ j.original.id=true) : ∃e∈log,e.job=j := by
  induction tr with
  | nil => contradiction
  | skip x cold tail ih =>
    rcases List.mem_cons.mp member with rfl|later
    · exfalso
      apply Bool.false_ne_true
      refine cold.symm.trans ?_
      apply (GraphActivation.enabled_iff ..).mpr
      rcases (GraphActivation.enabled_iff ..).mp on with seed|⟨o,offer,dest,from_⟩
      · exact .inl seed
      · rcases tail.extends.2 o offer with early|⟨e,found,id⟩
        · exact .inr ⟨o,early,dest,from_⟩
        · have listed := tail.sublist.subset (List.mem_map_of_mem (f:=fun e => e.job) found)
          have high := (List.pairwise_cons.mp sorted).1 e.job listed
          omega
    · exact ih sorted.tail later on
  | step head tail ih =>
    rcases List.mem_cons.mp member with rfl|later
    · exact ⟨head,List.mem_cons_self,rfl⟩
    · obtain ⟨e,mem,eq⟩ := ih sorted.tail later on
      exact ⟨e,List.mem_cons_of_mem _ mem,eq⟩

theorem Entry.serial (e : E) (x : Sample H H e.job.original.tree) (used : x∈e.samples) :
    e.before.next≤x.reading.event.serial ∧ x.reading.event.serial<e.after.next := by
  have archive := e.archive.1
  have there : x.reading.event∈NativeColdArchive.events e.samples := by
    simp only [NativeColdArchive.events,List.mem_reverse];exact List.mem_map_of_mem (f:=fun x => x.reading.event) used
  have placed := archive.serial.range x.reading.event there
  change e.before.next≤x.reading.event.serial ∧ x.reading.event.serial<(NativeColdPhysical.physical e.state).book.next
  rw [archive.count]
  simpa only [NativeColdArchive.events,List.length_reverse,List.length_map] using placed

include tr in
theorem Trace.logged (e : E) (found : e∈log) (x : Sample H H e.job.original.tree) (used : x∈e.samples) :
    NativePhysicalCalendar.Logged e.job.original.location R x final_ := by
  have source := e.archive.1.logged x used
  have extends_ := (tr.contains e found).2
  exact ⟨source.assigned,extends_.event _ source.event,extends_.sample _ source.sample,source.template,source.passive⟩

variable (q p D δ ε slot)

theorem registered_order : (L).jobs.Pairwise (fun x y => x.original.id<y.original.id) := by
  let family := NativeMemoryJobs.family q p D δ ε (NativeMemoryRegistration.micro q) (NativeMemoryRegistration.micro_positive q)
  let data := NativeRoles.table (NativeGroupedSolve.geometry q p)
  apply (List.pairwise_filterMap (f:=NativeFiberJobs.rootJob family data (L).source)).mpr
  apply (List.pairwise_lt_finRange D.count).imp
  intro i j less x hitX y hitY
  obtain ⟨_,_,rfl⟩ := (NativeFiberJobs.shape ..).mp hitX
  obtain ⟨_,_,rfl⟩ := (NativeFiberJobs.shape ..).mp hitY
  exact less

theorem routed (j : J) (listed : j∈(L).jobs) (a : H) (here : NativeCappedShape.Own j.original.location.handle a) :
    j.original.id=(L).placement.root a := by
  obtain ⟨x,hx⟩ := here
  obtain ⟨i,_,found⟩ := List.mem_filterMap.mp listed
  obtain ⟨sites,stored,rfl⟩ := (NativeFiberJobs.shape ..).mp found
  exact (congrArg Prod.fst ((NativeFiberJobs.handle_iff ..).mp hx).2.2.2).symm

variable (compare : DecidableLE ℝ)

theorem seen (j : J) (listed : j∈(L).jobs) (a : H) (here : NativeCappedShape.Own j.original.location.handle a)
    (on : GraphForest.rootEnabled (L).seeds (run q p D δ ε slot compare).book j.original.id=true) :
    Nonempty (Seen q p D δ ε slot compare a) := by
  let result := run q p D δ ε slot compare
  obtain ⟨e,in_,rfl⟩ := result.trace.active (registered_order ..) j listed on
  obtain ⟨x,used,handle⟩ := List.mem_map.mp (e.archive.2 a here)
  exact ⟨⟨e,in_,x,used,result.trace.logged e in_ x used,handle,routed q p D δ ε slot e.job listed a here⟩⟩

end UndirectedSSSP.NativeCappedMemoryForest
