import NativeBaseReentries

/-! The final exterior edge of an actual shortest body suffix may be
issued by an arbitrary previously reached hard or H station. Its true I
release is reused by the passive closure of the entire suffix. -/

noncomputable section
namespace UndirectedSSSP.NativeBaseLastEntry
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (Parameters geometry)
open NativeCopiedBoundary (cache edges label)
open NativeCopiedAdmission (Seen)
open NativeBaseJobs (placed F)
open NativeBaseTiming (layout)
open NativeBasePassive (Release key entry slot Fits lateClone)
open NativeBaseReentries (Timed rad limit width)
open NativeStationRows (Flavor)
open NativeStationOutput (Station)
open NativeOldRegistration (base Demand)
open NativeCopiedRows (Copy Registered)
open OriginalOutput (Incident OriginalWalk Walk IsDistance)

variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s}
  {q : mask.Quotient} {p : Parameters} {ε : ℝ} {ep : 0 < ε}

/-- A native entry can pay the actual zero or small contracted-order
fee, or it can use the selected edge's full support height. -/
def Pays (q : mask.Quotient) (p : Parameters) (ε time : ℝ) (u : Fin q.addresses.size) (w : ℝ≥0) (v : Fin q.addresses.size) : Prop :=
  time + width q p ε u w v ≤ key q p (entry v) ∨ ∃ δ : ℝ, 0 ≤ δ ∧ time + δ ≤ key q p (entry v) ∧
    NativeOldRegistration.test δ ((F q p ε).location (NativeBaseReentries.station q p u) 0)
      ((F q p ε).location (base (entry v).role) 0) = true

theorem release (guard : 1 ≤ p.guard) {u v : Fin q.addresses.size} (st : Station (layout q p ε ep) (fun _ => 0) u)
    (time : ℝ) (clock : st.event.record.1.key ≤ time) (i : Fin q.packed.size)
    (edge : Incident (OriginalRows.graph (edges q)) i u ((edges q).get i).weight v)
    (tight : label q u + ((edges q).get i).weight = label q v) (boundary : NativeRoles.Boundary (cache q p) u v)
    (soft : ((cache q p).get v).hard = false) (paid : Pays q p ε time u ((edges q).get i).weight v) :
    Nonempty (Release q p ε ep v) := by
  let f := st.donor
  let x := st.event
  let raw := f.command i edge ⟨.entry,.write .receipt⟩
  have found := NativeRoles.exterior_soft_slots (cache q p) p.guard i u v edge boundary soft
    (f.eligible (cache q p) p.guard _ st.valid)
  have gen : raw ∈ NativeRoles.operations (edges q) (cache q p) p.guard := NativeRoles.directed_mem_operations _ _ i edge found.1
  obtain ⟨k,numbered⟩ := NativeBaseHardPaths.numbered gen
  let row : Registered (edges q) 1 := ⟨k,raw,0,0,0⟩
  let d := Demand.original k raw
  have stored := NativeBaseForest.installed (geometry q p) ε ep.le p.guard guard (fun a => a.role.index.val) d numbered
  have donor : NativeCopiedReceipts.Callback (placed q p ε) row x.record (label q u) :=
    f.callback i edge _ (placed q p ε) k 0 0 x.record _ rfl x.address st.price
  have written := donor.written stored (order := .receipt) rfl
  change DirectReceipts.Written _ x.record (entry v) .receipt (label q u + ((edges q).get i).weight) at written
  rw [tight] at written
  have aliasRoot : (placed q p ε).root (f.handle u 0) = (placed q p ε).root (slot raw.tail) := by
    change ((F q p ε).location (base (f.handle u (0 : Fin 1)).role) 0).tree = ((F q p ε).location (base ⟨u,(f.source u).role⟩) 0).tree
    cases f <;> rfl
  have home : (placed q p ε).root (entry v) = x.root.job.id :=
    (aliasRoot.trans (NativeBasePropagation.operation_root q p ε raw gen)).symm.trans x.home.symm
  refine ⟨⟨f.handle u 0,x,written,home,?_,?_⟩⟩
  · intro eq
    change base (f.handle u (0 : Fin 1)).role = base (entry v).role at eq
    have same : u = v := congrArg NativeRoles.Address.site eq
    have weight : 0 < ((edges q).get i).weight := by simpa only [edges,HardeningPipeline.edges_get] using NativeGroupedSolve.positive q i
    exact (ne_of_lt (lt_add_of_pos_right (label q u) weight)) (tight.trans (congrArg (label q) same.symm)).symm
  · have mem := NativeBaseTiming.root_member x
    rcases paid with support | ⟨δ,nonneg,room,test⟩
    · have realTail : base (f.handle u (0 : Fin 1)).role = d.tail := by
        change base (f.handle u (0 : Fin 1)).role = base ⟨u,(f.source u).role⟩
        cases f <;> rfl
      have bound := NativeBaseTiming.pointer_barrier mem d numbered (f.handle u 0) (entry v) realTail rfl x.home.symm home
      rw [NativeBaseHardPaths.support_height] at bound
      exact (add_le_add clock bound).trans support
    · have pos := NativeBaseJobs.clock_test _ _ _ _ mem (f.handle u 0) (entry v) x.home.symm home δ
      have kind (z : Flavor) (ok : z.valid (cache q p) u) : base (z.handle u (0 : Fin 1)).role = NativeBaseReentries.station q p u := by
        cases z <;> simp [Flavor.valid] at ok <;> simp [base,Flavor.clock,NativeBaseReentries.station,NativeBasePropagation.station,ok]
      rw [kind f st.valid] at pos
      exact (add_le_add clock ((NativeOldRegistration.localTest_barrier nonneg _ _).mp (pos.trans test))).trans room

abbrev Crossing (q : mask.Quotient) (p : Parameters) (j : Fin (geometry q p).bodyCount) (v : Fin q.addresses.size) :=
  NativeShortestDependencies.Crossing (geometry q p) (label q) j v

theorem body {v : Fin q.addresses.size} {j : Fin (geometry q p).bodyCount} (owned : (geometry q p).owner.get v = some j) :
    NativeBodyPaths.BodySite (geometry q p) j v := by
  have soft : (geometry q p).stage.hard.get v = false := by
    apply Bool.eq_false_of_not_eq_true
    intro hard
    have absent := (NativeGeometryWords.owners_exact (NativeGroupedSolve.prepared q p) (NativeGroupedSolve.positive q)
      p.blockPositive p.half p.halfPositive p.candidate p.comparable p.guard p.envelopeDenominator p.floor v).mpr hard
    exact (Option.some_ne_none j) (owned.symm.trans absent)
  exact ⟨by simpa only [NativeRoles.table_read] using soft,by simpa only [NativeRoles.table_read] using owned⟩

theorem interior {j : Fin (geometry q p).bodyCount} {v : Fin q.addresses.size} (c : Crossing q p j v) :
    NativeBodyPaths.BodyWalk (geometry q p) j c.head v c.rest := by
  have convert {x y : Fin q.addresses.size} {h : ℝ≥0} (path : Walk (OriginalRows.graph (edges q))
      (fun a _ b => (geometry q p).owner.get a = some j ∧ (geometry q p).owner.get b = some j) x y h) :
      NativeBodyPaths.BodyWalk (geometry q p) j x y h := by
    induction path with
    | nil => exact .nil
    | snoc _ edge owned ih => exact .snoc ih edge ⟨body owned.1,body owned.2⟩
  exact convert c.suffix

theorem origin {j : Fin (geometry q p).bodyCount} {v : Fin q.addresses.size} (c : Crossing q p j v) :
    ((edges q).get c.id).weight = c.weight ∧ NativeRoles.Boundary (cache q p) c.tail c.head := by
  obtain ⟨e,found,w,_⟩ := c.edge
  exact ⟨(congrArg OriginalOutput.Edge.weight (Option.some.inj found)).trans w,
    NativeRoles.boundary_of_apart _ (by simpa only [NativeRoles.table_read,c.inside] using c.outside)⟩

/-- An arbitrary true final crossing issues its I entry and yields the
exact H clone after the whole positive original suffix. A distinct
hard host can provide H's time later in the causal induction. -/
theorem terminal (guard : 1 ≤ p.guard) {j : Fin (geometry q p).bodyCount} {v : Fin q.addresses.size} (c : Crossing q p j v)
    (positive : 0 < c.rest) (st : Station (layout q p ε ep) (fun _ => 0) c.tail) (time : ℝ) (clock : st.event.record.1.key ≤ time)
    (paid : Pays q p ε time c.tail c.weight c.head)
    (internal : ∀ {x w y}, NativeBodyPaths.Leg (geometry q p) j x w y → Fits q p ε (slot x) w (slot y))
    (caps : NativeSoftBudgets.EnvelopeCaps (geometry q p) v) (y : Seen (layout q p ε ep) (NativeBaseSoftClocks.late v)) :
    y.record.2.bank.done (lateClone v) = some (label q v) := by
  have e := origin c
  have soft := (body (q := q) (p := p) c.inside).1
  obtain ⟨offer⟩ := release (ep := ep) guard st time clock c.id (e.1.symm ▸ c.edge) (e.1.symm ▸ c.first) e.2 soft (e.1.symm ▸ paid)
  have actual := NativeBodyPaths.terminal_prefix (c.first ▸ c.pathToTail.snoc c.edge trivial) (interior c) positive
    (c.length.symm ▸ NativeCopiedBoundary.metric q v) (clone := .lateClone) (.inr rfl)
  exact NativeBasePassive.late_bank guard soft offer (NativeBasePassive.lift j offer actual internal) caps y

end UndirectedSSSP.NativeBaseLastEntry
