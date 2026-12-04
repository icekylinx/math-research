import NativeCopiedAdmission
import NativeCopiedSourceStar

/-! On the positive source quotient, select one numbered tight parent
at every non-source site. The copied forest needs an actual writer only
where that parent crosses a body boundary or reaches a hard vertex.
In-body parents are completed by the induced-body solve. -/

noncomputable section

namespace UndirectedSSSP.NativeCopiedBoundary

open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (Parameters geometry)
open NativeCopiedSolve (Layout)
open NativeCopiedRows (Copy Registered)
open NativeRoles (Address Operation Role Source Target)
open NativeOldRegistration (base Demand Fibers)
open NativeCopiedReceipts (Callback Local Observed Potential compiled finalBook)
open NativeCopiedAdmission (Seen)
open OriginalOutput (IsDistance Incident)

variable {n m c r : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s}
  {q : mask.Quotient} {params : Parameters}

abbrev edges (q : mask.Quotient) := HardeningPipeline.edges q.numerical
abbrev cache (q : mask.Quotient) (params : Parameters) := NativeRoles.table (geometry q params)
abbrev owner (q : mask.Quotient) (params : Parameters) := (geometry q params).owner.get
abbrev label (q : mask.Quotient) (v : Fin q.addresses.size) := (NativeGroupedSolve.covered q v).choose

theorem metric (q : mask.Quotient) (v : Fin q.addresses.size) :
    IsDistance (OriginalRows.graph (edges q)) q.source v (label q v) :=
  (NativeGroupedSolve.covered q v).choose_spec

theorem potential (q : mask.Quotient) : Potential (edges q) q.source (label q) :=
  ⟨le_antisymm ((metric q q.source).2 _ .nil) zero_le,
   fun {_ v _ _} step => (metric q v).2 _ ((metric q _).1.snoc step trivial)⟩

structure Parent (q : mask.Quotient) (v : Fin q.addresses.size) where
  tail : Fin q.addresses.size
  id : Fin q.packed.size
  edge : Incident (OriginalRows.graph (edges q)) id tail ((edges q).get id).weight v
  tight : label q tail + ((edges q).get id).weight = label q v

/-- Parent selection is used only by the proof; the registered program
already contains every eligible orientation of every original edge. -/
def parent (q : mask.Quotient) (v : Fin q.addresses.size) (away : v ≠ q.source) : Parent q v :=
  Classical.choice (by
    have positive i : 0 < ((edges q).get i).weight := by
      simpa only [edges,HardeningPipeline.edges_get] using NativeGroupedSolve.positive q i
    obtain ⟨u,i,step,_,tight⟩ := NativeCopiedSourceStar.predecessor (metric q) positive away
    exact ⟨⟨u,i,step,tight⟩⟩)

private theorem owners (q : mask.Quotient) (params : Parameters) (v : Fin q.addresses.size) :
    owner q params v = none ↔ ((cache q params).get v).hard = true := by
  rw [NativeRoles.table_read]
  exact NativeGeometryWords.owners_exact (NativeGroupedSolve.prepared q params) (NativeGroupedSolve.positive q)
    params.blockPositive params.half params.halfPositive params.candidate params.comparable params.guard
    params.envelopeDenominator params.floor v

private theorem source_owner (q : mask.Quotient) (params : Parameters) : owner q params q.source = none := by
  apply (owners q params q.source).mpr
  rw [NativeRoles.table_read]
  exact HardeningPipeline.source_hard (NativeGroupedSolve.prepared q params) (NativeGroupedSolve.positive q)
    params.blockPositive params.half params.halfPositive params.candidate params.comparable params.guard

structure Boundary (q : mask.Quotient) (params : Parameters) where
  head : Fin q.addresses.size
  away : head ≠ q.source
  outside : ∀ j, owner q params head = some j → owner q params (parent q head away).tail ≠ some j

abbrev Boundary.pred (e : Boundary q params) := parent q e.head e.away

structure Choice (e : Boundary q params) where
  source : Source q.addresses.size
  eligible : source ∈ NativeRoles.externalSources (cache q params) params.guard e.pred.tail e.head
    ((edges q).get e.pred.id).weight

def target (q : mask.Quotient) (params : Parameters) (v : Fin q.addresses.size) : Target :=
  if (owner q params v).isNone then ⟨.hard,.write .direct⟩ else ⟨.entry,.write .exterior⟩

def command (e : Boundary q params) (w : Choice e) : Operation (edges q) :=
  NativeRoles.attach (edges q) e.pred.id e.pred.tail e.head e.pred.edge w.source (target q params e.head)

theorem generated (e : Boundary q params) (w : Choice e) :
    command e w ∈ NativeRoles.operations (edges q) (cache q params) params.guard := by
  cases body : owner q params e.head with
  | none =>
    simp only [command,target,body,Option.isNone_none,ite_true]
    exact (NativeRoles.exterior_hard_target _ _ _ _ ((owners q params _).mp body) w.eligible).1
  | some j =>
    have soft : ((cache q params).get e.head).hard = false := by
      apply Bool.eq_false_of_not_eq_true
      intro hard
      exact (Option.some_ne_none j) (body.symm.trans ((owners q params _).mpr hard))
    have apart : ((cache q params).get e.pred.tail).body ≠ ((cache q params).get e.head).body := by
      simp only [cache,NativeRoles.table_read]
      exact fun eq => e.outside j body (eq.trans body)
    simp only [command,target,body,Option.isNone_some,Bool.false_eq_true,ite_false]
    exact (NativeRoles.exterior_late_target _ _ _ _ (NativeRoles.boundary_of_apart _ apart) soft w.eligible).2.2

private def occurrence {α : Type*} {op : α} {ops : List α} (present : op ∈ ops) :
    {i : Nat // (op,i) ∈ ops.zipIdx} := by
  classical
  let h : ∃ i, (op,i) ∈ ops.zipIdx := by
    obtain ⟨j,bound,eq⟩ := List.mem_iff_getElem.mp present
    exact ⟨j,List.mk_mem_zipIdx_iff_getElem?.mpr ((List.getElem?_eq_getElem bound).trans (congrArg some eq))⟩
  exact ⟨h.choose,h.choose_spec⟩

def request (e : Boundary q params) (w : Choice e) : Demand (edges q) :=
  .original (occurrence (generated e w)).val (command e w)

theorem request_generated (e : Boundary q params) (w : Choice e) :
    (request e w).Generated params.guard (cache q params) := (occurrence (generated e w)).property

def row (pick : Address q.addresses.size → Fin c) (e : Boundary q params) (w : Choice e) : Registered (edges q) c :=
  let op := command e w
  ⟨(occurrence (generated e w)).val,op,pick (base op.tail),pick (base op.head),pick (base op.tail)⟩

/-- An exterior writer identifies one sampled direct or terminal donor.
Its incoming physical value is attached to its own copy and own bank. -/
structure Writer (L : Layout q params c r) (pick : Address q.addresses.size → Fin c)
    (e : Boundary q params) (w : Choice e) where
  launch : Address q.addresses.size
  seen : Seen L ⟨launch,(row pick e w).fromSlot⟩
  live : L.placement.live ⟨launch,(row pick e w).fromSlot⟩ = true
  raw : (w.source.launch = .direct launch ∧ seen.record.2.direct (row pick e w).tail = some (label q e.pred.tail)) ∨
    (w.source.launch = .terminal launch ∧ seen.record.2.bank.done (row pick e w).tail = some (label q e.pred.tail))

theorem Writer.callback {L : Layout q params c r} {pick : Address q.addresses.size → Fin c}
    {e : Boundary q params} {w : Choice e} (x : Writer L pick e w) :
    Callback L.placement (row pick e w) x.seen.record (label q e.pred.tail) := by
  rcases x.raw with ⟨dispatch,read⟩ | ⟨dispatch,read⟩
  · exact .direct x.launch dispatch x.live x.seen.address.symm read
  · exact .terminal x.launch dispatch x.live x.seen.address.symm read

/-- The run recovers every original distance and parent tree from one
chosen write per boundary parent; all within-body predecessors and the
Bellman inequalities come from the source quotient. -/
theorem checked (compare : DecidableLE ℝ) (L : Layout q params c r) (pick : Address q.addresses.size → Fin c)
    (choose : (e : Boundary q params) → Choice e)
    (registered : ∀ e, row pick e (choose e) ∈ NativeCopiedRows.register
      (NativeRoles.operations (edges q) (cache q params) params.guard) L.placement L.permits)
    (issued : ∀ e, Nonempty (Writer L pick e (choose e))) :
    OutputChecker.check (NativeCopiedSolve.finish compare L) s = true := by
  apply NativeCopiedReceipts.checked compare L (label := label q)
  refine ⟨potential q,?_,?_⟩
  · intro v away hard
    change owner q params v = none at hard
    let e : Boundary q params := ⟨v,away,fun j isSoft => by rw [hard] at isSoft; contradiction⟩
    obtain ⟨x⟩ := issued e
    have dest : target q params v = ⟨.hard,.write .direct⟩ := by simp [target,hard]
    have lane : (row pick e (choose e)).op.effect = .write .direct := by
      change (target q params v).effect = @NativeRoles.Effect.write (target q params v).role .direct
      rw [dest]
    have head : (row pick e (choose e)).head.role = ⟨v,.hard⟩ := by
      change (⟨v,(target q params v).role⟩ : Address _) = _
      simp [target,hard]
    have output := x.callback.written (registered e) lane
    rw [show (edges q).get (row pick e (choose e)).op.id = (edges q).get e.pred.id from rfl,e.pred.tight] at output
    refine ⟨(row pick e (choose e)).toSlot,x.seen.record,x.seen.sampled compare,?_⟩
    simpa only [show (row pick e (choose e)).head = ⟨⟨v,.hard⟩,(row pick e (choose e)).toSlot⟩ from
      congrArg (fun a => Copy.mk a _) head] using output
  · intro v j body
    change owner q params v = some j at body
    have away : v ≠ q.source := by
      rintro rfl
      exact (Option.some_ne_none j) (body.symm.trans (source_owner q params))
    let p := parent q v away
    by_cases internal : owner q params p.tail = some j
    · exact .inr ⟨p.tail,p.id,internal,p.edge,p.tight⟩
    · let e : Boundary q params := ⟨v,away,fun k atHead => by
        obtain rfl : j = k := Option.some.inj (body.symm.trans atHead)
        exact internal⟩
      obtain ⟨x⟩ := issued e
      have dest : target q params v = ⟨.entry,.write .exterior⟩ := by simp [target,body]
      have lane : (row pick e (choose e)).op.effect = .write .exterior := by
        change (target q params v).effect = @NativeRoles.Effect.write (target q params v).role .exterior
        rw [dest]
      have head : (row pick e (choose e)).head.role = ⟨v,.entry⟩ := by
        change (⟨v,(target q params v).role⟩ : Address _) = _
        simp [target,body]
      have output := x.callback.written (registered e) lane
      rw [show (edges q).get (row pick e (choose e)).op.id = (edges q).get e.pred.id from rfl,e.pred.tight] at output
      refine .inl ⟨(row pick e (choose e)).toSlot,x.seen.record,x.seen.sampled compare,?_⟩
      simpa only [show (row pick e (choose e)).head = ⟨⟨v,.entry⟩,(row pick e (choose e)).toSlot⟩ from
        congrArg (fun a => Copy.mk a _) head] using output

/-- Word lifts of the full selected dependency graph jointly install every
boundary operation at one choice of old copy per role. The physical
hypothesis concerns only the chosen senders' live banks at their own
real observations. No final output receipt is supplied. -/
theorem checked_of_word_lifts {trees : Nat → MarkTree.Tree ℝ}
    (compare : DecidableLE ℝ) (L : Layout q params c r)
    (F : Fibers q.addresses.size c trees) (hierarchy : ∀ i, OrderedCuts.Hierarchy (trees i))
    (container : Copy q.addresses.size c → Nat) (ε : ℝ)
    (location : L.placement = F.placement container)
    (permissions : L.permits = NativeOldRegistration.permits F ε params.guard (cache q params))
    (selected : Demand (edges q) → Prop)
    (generated : ∀ d, selected d → d.Generated params.guard (cache q params))
    (choose : (e : Boundary q params) → Choice e)
    (needed : ∀ e, selected (request e (choose e)))
    (reachable : ∀ e, Nonempty (Addresses.Word
      (NativeOldRegistration.Rows F ε params.guard (cache q params) selected)
      ⟨q.source,.hard⟩ (request e (choose e)).tail))
    (lifts : ∀ {v} (w : Addresses.Word (NativeOldRegistration.Rows F ε params.guard (cache q params) selected)
      ⟨q.source,.hard⟩ v), ∃ i ≤ NativeOldRegistration.capacity F ⟨q.source,.hard⟩ v, Addresses.Lift 0 w i)
    (issued : ∀ pick : Address q.addresses.size → Fin c, (pick ⟨q.source,.hard⟩).val = 0 →
      (∀ a, pick a ≤ F.last a) →
      (∀ d, selected d → Nonempty (Addresses.Word (NativeOldRegistration.Rows F ε params.guard (cache q params) selected)
        ⟨q.source,.hard⟩ d.tail) → NativeOldRegistration.Installed F container ε params.guard (cache q params) pick d) →
      ∀ e, Nonempty (Writer L pick e (choose e))) :
    OutputChecker.check (NativeCopiedSolve.finish compare L) s = true := by
  obtain ⟨pick,zero,live,common⟩ := NativeOldRegistration.common_installed F hierarchy container ε params.guard
    (cache q params) selected generated ⟨q.source,.hard⟩ lifts
  have has := fun d member path => (common d member path).2
  apply checked compare L pick choose _ (issued pick zero live has)
  intro e
  rw [location,permissions]
  exact has _ (needed e) (reachable e)

end UndirectedSSSP.NativeCopiedBoundary
