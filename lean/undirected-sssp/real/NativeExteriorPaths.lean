import NativeExteriorWriters

/-! Complete the actual native run when all selected exterior steps
advance between roots. In particular, a shortest path can pass from one
soft body to another and continue to a hard station. -/

noncomputable section

namespace UndirectedSSSP.NativeExteriorPaths

open scoped NNReal
open NativeRoles (Address Placement Role)
open NativeSelectedPaths (Context Seen CoversSite hard entry graph)
open NativeExteriorWriters (Writer cache input late)
open OriginalOutput (Walk OriginalWalk Incident IsDistance LocalCandidate Reachable)
open PhysicalBusiness (Sound)

variable {n m k : Nat} {s : Fin n} {es : OriginalMarks.Original n m}
variable {p : OriginalMarks.Prepared es s k} {geometry : HardeningPipeline.Geometry es p}

def clock (geometry : HardeningPipeline.Geometry es p) (v : Fin n) : Role :=
  if ((cache geometry).get v).hard then .hard else .late

abbrev ticket (geometry : HardeningPipeline.Geometry es p) (v : Fin n) : Address n :=
  ⟨v,clock geometry v⟩

private theorem ticket_hard {v : Fin n} (h : ((cache geometry).get v).hard = true) : ticket geometry v = hard v := by
  simp [ticket,clock,h]

private theorem ticket_soft {v : Fin n} (h : ((cache geometry).get v).hard = false) : ticket geometry v = late v := by
  simp [ticket,clock,h]

private theorem eligible {C : Context geometry} {v y : Fin n} {d w : ℝ≥0}
    (seen : Seen C (ticket geometry v)) (raw : seen.record.2.direct (ticket geometry v) = some d) :
    NativeExteriorWriters.Eligible (Writer.direct seen raw) y w := by
  change (⟨clock geometry v,.direct (ticket geometry v)⟩ : NativeRoles.Source n) ∈ _
  cases h : ((cache geometry).get v).hard with
  | false => simpa only [ticket,clock,h,ite_false,Bool.false_eq_true] using
      (NativeRoles.exterior_late_direct_source (cache geometry) C.factor (x := v) (y := y) (w := w) h)
  | true => simpa only [ticket,clock,h,ite_true] using
      (NativeRoles.exterior_hard_source (cache geometry) C.factor (x := v) (y := y) (w := w) h)

/-- A tight original crossing is selected between its actual real roles.
The permitted routes include zero-internal-edge visits to soft bodies. -/
inductive Route (C : Context geometry) : Fin n → ℝ≥0 → Prop where
  | source (hardSource : ((cache geometry).get s).hard = true)
      (seed : C.placed.root (hard s) ∈ C.seeds)
      (cover : CoversSite C (hard s)) : Route C s 0
  | snoc {x y : Fin n} {d : ℝ≥0} (prior : Route C x d) (i : Fin m)
      (edge : Incident (graph es) i x ((input es).get i).weight y)
      (boundary : NativeRoles.Boundary (cache geometry) x y)
      (forward : C.placed.root (ticket geometry x) < C.placed.root (ticket geometry y))
      (cover : CoversSite C (ticket geometry y))
      (tight : IsDistance (graph es) s y (d+((input es).get i).weight)) :
      Route C y (d+((input es).get i).weight)

def ClockExact (C : Context geometry) (a : Address n) (d : ℝ≥0) : Prop :=
  ∃ seen : Seen C a, seen.record.2.direct a = some d

/-- The selected routes reach genuine physical callbacks and write the
final hard slot or the distinct exterior entry, as appropriate. -/
theorem Route.exact {C : Context geometry} {v : Fin n} {d : ℝ≥0} (route : Route C v d) :
    ClockExact C (ticket geometry v) d ∧
    (if ((cache geometry).get v).hard then C.run.book.physical.direct (hard v)
      else C.run.book.physical.exterior (entry v)) = some d := by
  induction route with
  | source hardSource seed cover =>
    rw [ticket_hard hardSource]
    simpa [ClockExact,hardSource] using NativeSelectedPaths.source_exact C seed cover
  | @snoc x y d prior i edge boundary forward cover tight ih =>
    obtain ⟨read,raw⟩ := ih.1
    have selected := eligible (y := y) (w := ((input es).get i).weight) read raw
    let writer := Writer.direct read raw
    cases h : ((cache geometry).get y).hard with
    | false =>
      have headed := ticket_soft h
      have result := NativeExteriorWriters.into_soft C writer i edge boundary h selected
        (by change C.placed.root (ticket geometry x) < _; simpa only [headed] using forward)
        (by simpa only [headed] using cover) tight
      rw [headed]
      simpa [ClockExact] using result
    | true =>
      have headed := ticket_hard h
      have result := NativeExteriorWriters.into_hard C writer i edge h selected
        (by change C.placed.root (ticket geometry x) < _; simpa only [headed] using forward)
        (by simpa only [headed] using cover) tight
      rw [headed]
      simpa [ClockExact] using result

/-- Sufficient selected-path coverage for the mixed hard/soft case.
Soft entries combine a physical exterior route with any remaining
shortest suffix entirely within that body. -/
structure Cover (C : Context geometry) : Prop where
  owner : ∀ v, geometry.owner.get v = none ↔ ((cache geometry).get v).hard = true
  hardRoutes : ∀ v d, geometry.owner.get v = none → IsDistance (graph es) s v d → Route C v d
  softRoutes : ∀ v j d, geometry.owner.get v = some j → IsDistance (graph es) s v d →
    ∃ x a b, geometry.owner.get x = some j ∧ Route C x a ∧
      Walk (graph es) (fun u _ w => geometry.owner.get u = some j ∧ geometry.owner.get w = some j) x v b ∧ a+b=d

private theorem cover_entry {C : Context geometry} (cover : Cover C)
    {v : Fin n} {j : Fin geometry.bodyCount} {d : ℝ≥0}
    (owner : geometry.owner.get v = some j) (best : IsDistance (graph es) s v d) :
    LocalCandidate (graph es) geometry.owner.get (fun x => C.run.book.physical.exterior (entry x)) (some j) v d := by
  obtain ⟨x,a,b,atEntry,path,suffix,total⟩ := cover.softRoutes v j d owner best
  have soft : ((cache geometry).get x).hard = false := by
    apply Bool.eq_false_of_not_eq_true
    intro hardX
    have excluded := (cover.owner x).mpr hardX
    rw [atEntry] at excluded
    contradiction
  exact ⟨x,a,b,atEntry,by simpa only [soft,Bool.false_eq_true,ite_false] using path.exact.2,suffix,total⟩

private theorem honest (C : Context geometry) :
    Sound (graph es) s Address.site C.run.book.physical :=
  (NativeRootReceipts.honest C.rows C.seeds C.jobs (NativeSelectedPaths.initial (s := s)) s
    ⟨PhysicalBusiness.initial_sound (graph es) s Address.site (hard s) rfl,fun _ h => by contradiction⟩).1

/-- Exact finite labels and unreachable labels from the actual mixed
exterior routes, followed by induced body solves. -/
theorem answer_of_receipts (C : Context geometry)
    (hardReceipt : ∀ v d, geometry.owner.get v = none → IsDistance (graph es) s v d →
      C.run.book.physical.direct (hard v) = some d)
    (softReceipt : ∀ v (j : Fin geometry.bodyCount) d, geometry.owner.get v = some j → IsDistance (graph es) s v d →
      LocalCandidate (graph es) geometry.owner.get (fun x => C.run.book.physical.exterior (entry x)) (some j) v d) :
    (∀ v d, C.answer v = some d ↔ IsDistance (graph es) s v d) ∧
    (∀ v, C.answer v = none ↔ ¬ Reachable (graph es) s v) := by
  rw [Context.answer_eq]
  refine BodyAssembly.assemble_spec le_antisymm (BodyAssembly.weightedRows_match _)
    (fun v => C.run.book.physical.direct (hard v)) s geometry.owner.get _
    (fun j x => (BodyAssembly.bodySites_mem geometry.owner.get j x).mpr) ?_ ?_ ?_ ?_
  · rintro v ⟨d,walk⟩
    obtain ⟨q,atV,_⟩ := OriginalSSSP.reachable_label walk
    exact ⟨q,OriginalSSSP.exact_label atV⟩
  · exact fun v d equal => (honest C).2.2 (entry v) d equal
  · intro v unowned d
    have exactAt := fun q => hardReceipt v q unowned
    refine ⟨?_,exactAt d⟩
    intro found
    have walk := (honest C).2.1 (hard v) d found
    obtain ⟨q,atV,_⟩ := OriginalSSSP.reachable_label walk
    have best := OriginalSSSP.exact_label atV
    exact Option.some.inj ((exactAt q best).symm.trans found) ▸ best
  · exact softReceipt


theorem answer_exact (C : Context geometry) (cover : Cover C) :
    (∀ v d, C.answer v = some d ↔ IsDistance (graph es) s v d) ∧
    (∀ v, C.answer v = none ↔ ¬ Reachable (graph es) s v) := by
  apply answer_of_receipts C _ (fun _ _ _ owner best => cover_entry cover owner best)
  intro v d unowned best
  have hardV := (cover.owner v).mp unowned
  simpa only [hardV,ite_true] using (cover.hardRoutes v d unowned best).exact.2

theorem finish_of_answer (C : Context geometry)
    (answers : ∀ v d, C.answer v = some d ↔ IsDistance (graph es) s v d) :
    OutputChecker.check C.finish s = true := by
  apply TightTreeRecovery.finish_checked _ le_antisymm
  constructor
  · intro v d found
    exact (answers v d).mp ((Vector.getElem_ofFn v.isLt).symm.trans found)
  · intro v d walk
    obtain ⟨q,atV,_⟩ := OriginalSSSP.reachable_label walk
    exact ⟨q,(Vector.getElem_ofFn v.isLt).trans ((answers v q).mpr (OriginalSSSP.exact_label atV))⟩


theorem finish_checked (C : Context geometry) (cover : Cover C) :
    OutputChecker.check C.finish s = true :=
  finish_of_answer C (answer_exact C cover).1

end UndirectedSSSP.NativeExteriorPaths
