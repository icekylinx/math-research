import NativeSelectedPaths

/-! Literal exterior sends from hard stations and actual E/H observations.
A direct donor covers the zero-internal-edge case; a matured terminal
uses its own separate retired clone. Each route retains its original ID. -/

noncomputable section

namespace UndirectedSSSP.NativeExteriorWriters

open scoped NNReal
open NativeCuts (Clock Cut)
open NativeRoles (Address Role Source Target Operation Dispatch)
open NativeSelectedPaths (Context Seen CoversSite hard entry initial graph)
open OriginalOutput (Incident IsDistance)
open PhysicalBusiness (Batch Body Donor Row Order)
open ProxyCalendar (Fire)

local instance : Clock ℝ := ProxyCalendar.realClock

variable {n m k : Nat} {s : Fin n} {es : OriginalMarks.Original n m}
variable {p : OriginalMarks.Prepared es s k} {geometry : HardeningPipeline.Geometry es p}

abbrev late (v : Fin n) : Address n := ⟨v,.late⟩
abbrev cache (geometry : HardeningPipeline.Geometry es p) := NativeRoles.table geometry
abbrev input (es : OriginalMarks.Original n m) := HardeningPipeline.edges es

/-- An actual exterior writer can read its real direct slot or the
separate matured clone registered to this particular terminal. -/
structure Writer (C : Context geometry) (x : Fin n) (d : ℝ≥0) where
  clock : Role
  seen : Seen C ⟨x,clock⟩
  source : Source n
  raw : (source.launch = .direct ⟨x,clock⟩ ∧ seen.record.2.direct ⟨x,source.role⟩ = some d) ∨
    (source.launch = .terminal ⟨x,clock⟩ ∧ seen.record.2.bank.done ⟨x,source.role⟩ = some d)

def Writer.direct {C : Context geometry} {x : Fin n} {role : Role} {d : ℝ≥0}
    (seen : Seen C ⟨x,role⟩) (price : seen.record.2.direct ⟨x,role⟩ = some d) : Writer C x d :=
  ⟨role,seen,⟨role,.direct ⟨x,role⟩⟩,.inl ⟨rfl,price⟩⟩

def Writer.terminal {C : Context geometry} {x : Fin n} {role : Role} {d : ℝ≥0}
    (seen : Seen C ⟨x,role⟩) (clone : Role)
    (price : seen.record.2.bank.done ⟨x,clone⟩ = some d) : Writer C x d :=
  ⟨role,seen,⟨clone,.terminal ⟨x,role⟩⟩,.inr ⟨rfl,price⟩⟩

abbrev Eligible {C : Context geometry} {x : Fin n} {d : ℝ≥0} (writer : Writer C x d) (y : Fin n) (w : ℝ≥0) :=
  writer.source ∈ NativeRoles.externalSources (cache geometry) C.factor x y w

theorem Writer.hard_eligible {C : Context geometry} {x y : Fin n} {d w : ℝ≥0}
    (seen : Seen C (hard x)) (raw : seen.record.2.direct (hard x) = some d)
    (hardX : ((cache geometry).get x).hard = true) : Eligible (Writer.direct seen raw) y w :=
  NativeRoles.exterior_hard_source (cache geometry) C.factor hardX

theorem Writer.late_eligible {C : Context geometry} {x y : Fin n} {d w : ℝ≥0}
    (seen : Seen C (late x)) (raw : seen.record.2.direct (late x) = some d)
    (softX : ((cache geometry).get x).hard = false) : Eligible (Writer.direct seen raw) y w :=
  NativeRoles.exterior_late_direct_source (cache geometry) C.factor softX

theorem Writer.late_terminal_eligible {C : Context geometry} {x y : Fin n} {d w : ℝ≥0}
    (seen : Seen C (late x)) (raw : seen.record.2.bank.done ⟨x,.lateClone⟩ = some d)
    (softX : ((cache geometry).get x).hard = false) :
    Eligible (Writer.terminal seen .lateClone raw) y w :=
  NativeRoles.exterior_late_terminal_source (cache geometry) C.factor softX

theorem Writer.early_terminal_eligible {C : Context geometry} {x y : Fin n} {d w : ℝ≥0}
    (seen : Seen C ⟨x,.early⟩) (raw : seen.record.2.bank.done ⟨x,.earlyClone⟩ = some d)
    (softX : ((cache geometry).get x).hard = false)
    (allowed : NativeRoles.earlyEligible (cache geometry) C.factor x y w = true) :
    Eligible (Writer.terminal seen .earlyClone raw) y w :=
  NativeRoles.exterior_early_terminal_source (cache geometry) C.factor softX allowed

private def Writer.donor {C : Context geometry} {x : Fin n} {d : ℝ≥0} (writer : Writer C x d) : Donor :=
  match writer.source.launch with
  | .direct address => .direct address.index.val
  | .terminal address => .terminal address.index.val
  | _ => .direct 0

private def Writer.batch {C : Context geometry} {x : Fin n} {d : ℝ≥0} (writer : Writer C x d)
    (op : Operation (input es)) : Batch (graph es) Address.site :=
  ⟨op.tail,writer.donor,[op.row (cache geometry) C.placed]⟩

private theorem Writer.installed {C : Context geometry} {x : Fin n} {d : ℝ≥0} (writer : Writer C x d)
    {op : Operation (input es)} (kind : op.dispatch = writer.source.launch)
    (registered : op ∈ NativeRoles.operations (input es) (cache geometry) C.factor) :
    writer.batch op ∈ C.rows.batches := by
  change writer.batch op ∈ (NativeRoles.operations _ _ _).filterMap _ ++ _
  apply List.mem_append_left
  apply List.mem_filterMap.mpr
  refine ⟨op,registered,?_⟩
  rcases writer.raw with ⟨dispatch,_⟩ | ⟨dispatch,_⟩ <;>
    simp only [NativeRoles.Operation.batch,Writer.batch,Writer.donor,kind,dispatch]

private theorem Writer.available {C : Context geometry} {x : Fin n} {d : ℝ≥0} (writer : Writer C x d)
    (op : Operation (input es)) (ticket : op.tail = ⟨x,writer.source.role⟩) :
    ExteriorWrites.FixedSource (writer.batch op) writer.seen.record.1 writer.seen.record.2 d := by
  rcases writer.raw with ⟨launch,price⟩ | ⟨launch,price⟩
  · apply ExteriorWrites.direct_source
    · change writer.donor = _
      simp only [Writer.donor,launch]
      exact congrArg PhysicalBusiness.Donor.direct writer.seen.address.symm
    · simpa only [Writer.batch,ticket] using price
  · apply ExteriorWrites.terminal_source
    · change writer.donor = _
      simp only [Writer.donor,launch]
      exact congrArg PhysicalBusiness.Donor.terminal writer.seen.address.symm
    · simpa only [Writer.batch,ticket] using price

private theorem honors (C : Context geometry) : RegisteredReceivers.Honors C.rows C.run.book :=
  NativeRootReceipts.preserves C.rows (RegisteredReceivers.Honors C.rows) C.seeds C.jobs
    (fun j _ => RegisteredReceivers.commit j.location.ports C.rows) (initial (s := s)) (fun _ absent => by contradiction)

private theorem Writer.written {C : Context geometry} {x y : Fin n} {d : ℝ≥0} (writer : Writer C x d)
    (i : Fin m) (role : Role) (order : Order) (edge : Incident (graph es) i x ((input es).get i).weight y)
    (registered : NativeRoles.attach (input es) i x y edge writer.source ⟨role,.write order⟩ ∈
       NativeRoles.operations (input es) (cache geometry) C.factor) :
    DirectReceipts.Written C.rows writer.seen.record ⟨y,role⟩ order (d+((input es).get i).weight) := by
  let op := NativeRoles.attach (input es) i x y edge writer.source ⟨role,.write order⟩
  exact ⟨writer.batch op,writer.installed rfl registered,d,writer.available op rfl,i,_,edge,List.mem_singleton_self _,rfl⟩

private theorem Writer.offered {C : Context geometry} {x y : Fin n} {d : ℝ≥0} (writer : Writer C x d)
    (i : Fin m) (role : Role) (actual : role.real = true) (edge : Incident (graph es) i x ((input es).get i).weight y)
    (registered : NativeRoles.attach (input es) i x y edge writer.source ⟨role,.scalar actual⟩ ∈
       NativeRoles.operations (input es) (cache geometry) C.factor) :
    let q : Address n := ⟨y,role⟩
    RegisteredReceivers.Archived C.run.book writer.seen.record.1 (NativeRoles.fire (cache geometry) C.placed q)
      ((d : ℝ) + ((input es).get i).weight + (NativeRoles.phase (cache geometry) q).offset) := by
  let op := NativeRoles.attach (input es) i x y edge writer.source ⟨role,.scalar actual⟩
  exact honors C writer.seen.record writer.seen.logged.sample (writer.batch op) (writer.installed rfl registered) d
    (writer.available op rfl) (op.row (cache geometry) C.placed) (List.mem_singleton_self _) _ _ rfl

private theorem Writer.receiver {C : Context geometry} {x y : Fin n} {d : ℝ≥0} (writer : Writer C x d)
    (i : Fin m) (role : Role) (actual : role.real = true) (edge : Incident (graph es) i x ((input es).get i).weight y)
    (registered : NativeRoles.attach (input es) i x y edge writer.source ⟨role,.scalar actual⟩ ∈
       NativeRoles.operations (input es) (cache geometry) C.factor)
    (forward : C.placed.root ⟨x,writer.clock⟩ < C.placed.root ⟨y,role⟩)
    (cover : CoversSite C ⟨y,role⟩) : Nonempty (Seen C ⟨y,role⟩) := by
  obtain ⟨frontier,sent⟩ := writer.offered i role actual edge registered
  apply NativeSelectedPaths.seen_of_enabled C _ cover
  apply (GraphActivation.enabled_iff ..).mpr
  exact .inr ⟨_,sent,rfl,by change writer.seen.record.1.root < _; rwa [writer.seen.root]⟩

private theorem Writer.read_exact {C : Context geometry} {x y : Fin n} {d : ℝ≥0} (writer : Writer C x d)
    {role : Role} (seen : Seen C ⟨y,role⟩) (forward : C.placed.root ⟨x,writer.clock⟩ < C.placed.root ⟨y,role⟩)
    {price : ℝ≥0} (raw : DirectReceipts.Written C.rows writer.seen.record ⟨y,role⟩ .direct price)
    (tight : IsDistance (graph es) s y price) : seen.record.2.direct ⟨y,role⟩ = some price := by
  have serial := NativeRootReceipts.cross_serial C.rows C.seeds C.jobs C.ordered (initial (s := s))
    writer.seen.opened seen.opened (by rwa [writer.seen.home,seen.home]) writer.seen.firing seen.firing
  exact NativeRootReceipts.exact_later C.rows C.seeds C.jobs s (hard s) rfl writer.seen.record seen.record
    writer.seen.logged.sample seen.logged.sample serial ⟨y,role⟩ .direct price raw tight

private theorem Writer.final_exact {C : Context geometry} {x y : Fin n} {d : ℝ≥0} (writer : Writer C x d)
    (role : Role) (order : Order) {price : ℝ≥0}
    (raw : DirectReceipts.Written C.rows writer.seen.record ⟨y,role⟩ order price)
    (tight : IsDistance (graph es) s y price) :
    ExteriorWrites.slot C.run.book.physical order ⟨y,role⟩ = some price := by
  have history := NativeRootReceipts.history C.rows C.seeds C.jobs (initial (s := s))
    ⟨fun _ h => by contradiction,fun _ h => by contradiction,fun _ h => by contradiction⟩
  have honest := NativeRootReceipts.honest C.rows C.seeds C.jobs (initial (s := s)) s
    ⟨PhysicalBusiness.initial_sound (graph es) s Address.site (hard s) rfl,fun _ h => by contradiction⟩
  exact ExteriorWrites.exact_slot honest.1 order tight
    (history.delivered writer.seen.record writer.seen.logged.sample ⟨y,role⟩ order price raw)

/-- A registered exterior edge out of a direct or matured terminal E/H
writer delivers both a cold soft H and its separate exact I entry. -/
theorem into_soft (C : Context geometry) {x y : Fin n} {d : ℝ≥0} (writer : Writer C x d)
    (i : Fin m) (edge : Incident (graph es) i x ((input es).get i).weight y)
    (outside : NativeRoles.Boundary (cache geometry) x y) (soft : ((cache geometry).get y).hard = false)
    (eligible : Eligible writer y ((input es).get i).weight)
    (forward : C.placed.root ⟨x,writer.clock⟩ < C.placed.root (late y)) (cover : CoversSite C (late y))
    (tight : IsDistance (graph es) s y (d+((input es).get i).weight)) :
    (∃ seen : Seen C (late y), seen.record.2.direct (late y) = some (d+((input es).get i).weight)) ∧
    C.run.book.physical.exterior (entry y) = some (d+((input es).get i).weight) := by
  have rows := NativeRoles.exterior_late_target (cache geometry) C.factor i edge outside soft eligible
  obtain ⟨seen⟩ := writer.receiver i .late rfl edge rows.2.1 forward cover
  exact ⟨⟨seen,writer.read_exact seen forward (writer.written i .late .direct edge rows.1) tight⟩,
    writer.final_exact .entry .exterior (writer.written i .entry .exterior edge rows.2.2) tight⟩

/-- A registered exterior edge out of a direct or matured terminal E/H
writer also opens a later hard station and writes its exact direct slot. -/
theorem into_hard (C : Context geometry) {x y : Fin n} {d : ℝ≥0} (writer : Writer C x d)
    (i : Fin m) (edge : Incident (graph es) i x ((input es).get i).weight y)
    (hardY : ((cache geometry).get y).hard = true)
    (eligible : Eligible writer y ((input es).get i).weight)
    (forward : C.placed.root ⟨x,writer.clock⟩ < C.placed.root (hard y)) (cover : CoversSite C (hard y))
    (tight : IsDistance (graph es) s y (d+((input es).get i).weight)) :
    (∃ seen : Seen C (hard y), seen.record.2.direct (hard y) = some (d+((input es).get i).weight)) ∧
    C.run.book.physical.direct (hard y) = some (d+((input es).get i).weight) := by
  have rows := NativeRoles.exterior_hard_target (cache geometry) C.factor i edge hardY eligible
  obtain ⟨seen⟩ := writer.receiver i .hard rfl edge rows.2 forward cover
  have written := writer.written i .hard .direct edge rows.1
  exact ⟨⟨seen,writer.read_exact seen forward written tight⟩,writer.final_exact .hard .direct written tight⟩



theorem Writer.walk {C : Context geometry} {x : Fin n} {d : ℝ≥0} (writer : Writer C x d) :
    OriginalOutput.OriginalWalk (graph es) s x d := by
  have valid := (NativeRootReceipts.honest C.rows C.seeds C.jobs (initial (s := s)) s
    ⟨PhysicalBusiness.initial_sound (graph es) s Address.site (hard s) rfl,fun _ h => by contradiction⟩).2
    writer.seen.record writer.seen.logged.sample
  rcases writer.raw with ⟨_,got⟩ | ⟨_,got⟩
  · exact valid.2.1 _ _ got
  · exact valid.1.2 _ _ got

/-- The final exterior slot retains the exact selected incoming price
across roots or within one root. This write does not depend on the soft
head having its own successful real observation. -/
theorem exterior_retained (C : Context geometry) {x y : Fin n} {d : ℝ≥0} (writer : Writer C x d)
    (i : Fin m) (edge : Incident (graph es) i x ((input es).get i).weight y)
    (outside : NativeRoles.Boundary (cache geometry) x y) (soft : ((cache geometry).get y).hard = false)
    (eligible : Eligible writer y ((input es).get i).weight)
    (tight : IsDistance (graph es) s y (d+((input es).get i).weight)) :
    C.run.book.physical.exterior (entry y) = some (d+((input es).get i).weight) :=
  writer.final_exact .entry .exterior
    (writer.written i .entry .exterior edge (NativeRoles.exterior_late_target
      (cache geometry) C.factor i edge outside soft eligible).2.2) tight

/-- Any later observation sees the exact direct slot from the actual
exterior write. Serial order can be established within a root as well as
by the ordering of different roots. -/
theorem soft_direct_after (C : Context geometry) {x y : Fin n} {d : ℝ≥0} (writer : Writer C x d)
    (i : Fin m) (edge : Incident (graph es) i x ((input es).get i).weight y)
    (outside : NativeRoles.Boundary (cache geometry) x y) (soft : ((cache geometry).get y).hard = false)
    (eligible : Eligible writer y ((input es).get i).weight)
    (receiver : Seen C (late y)) (order : writer.seen.record.1.serial < receiver.record.1.serial)
    (tight : IsDistance (graph es) s y (d+((input es).get i).weight)) :
    receiver.record.2.direct (late y) = some (d+((input es).get i).weight) := by
  have raw := writer.written i .late .direct edge
    (NativeRoles.exterior_late_target (cache geometry) C.factor i edge outside soft eligible).1
  exact NativeRootReceipts.exact_later C.rows C.seeds C.jobs s (hard s) rfl writer.seen.record receiver.record
    writer.seen.logged.sample receiver.logged.sample order (late y) .direct _ raw tight

theorem hard_direct_after (C : Context geometry) {x y : Fin n} {d : ℝ≥0} (writer : Writer C x d)
    (i : Fin m) (edge : Incident (graph es) i x ((input es).get i).weight y)
    (hardY : ((cache geometry).get y).hard = true) (eligible : Eligible writer y ((input es).get i).weight)
    (receiver : Seen C (hard y)) (order : writer.seen.record.1.serial < receiver.record.1.serial)
    (tight : IsDistance (graph es) s y (d+((input es).get i).weight)) :
    receiver.record.2.direct (hard y) = some (d+((input es).get i).weight) ∧
    C.run.book.physical.direct (hard y) = some (d+((input es).get i).weight) := by
  have raw := writer.written i .hard .direct edge
    (NativeRoles.exterior_hard_target (cache geometry) C.factor i edge hardY eligible).1
  exact ⟨NativeRootReceipts.exact_later C.rows C.seeds C.jobs s (hard s) rfl writer.seen.record receiver.record
    writer.seen.logged.sample receiver.logged.sample order (hard y) .direct _ raw tight,
    writer.final_exact .hard .direct raw tight⟩

end UndirectedSSSP.NativeExteriorWriters
