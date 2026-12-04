import NativeStationOutput
import NativeCopiedFirstWriters
import NativeCopiedRounds

/-! A finite copied layout for arbitrary grouped inputs. Each layer
contains a real H (or a hard station) at each vertex. Its raw clone's
root lies after all earlier-layer writers and just before the actual H
so its first retirement is paid without a local comparison assumption.
The physical layout and registered rows are built without distances. -/

noncomputable section
namespace UndirectedSSSP.NativeStationRounds

open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (Parameters geometry)
open NativeCopiedSolve (Layout)
open NativeCopiedRows (Copy Registered)
open NativeCopiedBoundary (cache label edges Boundary Choice)
open NativeCopiedReceipts (compiled Callback)
open NativeCopiedAdmission (Seen Ordered jobs native)
open NativeStationRows (Flavor)
open NativeStationOutput (Station)
open NativeRoles (Table Address Operation)
open NativeCopiedRounds (Slots Roots rootId)
open OriginalOutput (Incident)

variable {n m b : Nat}

abbrev count (n : Nat) := 2*Roots n + 1

def physical (n : Nat) : NativeCopiedRows.Placement n (Slots n) where
  live _ := true
  root a := 2*(rootId a).val + if a.role.role = .lateClone then 0 else 1
  container a := (rootId a).val

def permit {edges : NativeRoles.Edges n m} (row : Registered edges (Slots n)) : Bool :=
  decide (row.fromSlot < row.toSlot ∧ row.launchSlot = row.fromSlot)

def clock (data : Table n b) (v : Fin n) (k : Fin (Slots n)) : Copy n (Slots n) :=
  ⟨⟨v,if (data.get v).hard then .hard else .late⟩,k⟩

def number (i : Fin (Roots n)) : Fin (count n) := ⟨2*i.val+1,by have h := i.isLt; unfold count; omega⟩

def job (data : Table n b) (i : Fin (Roots n)) : NativeCopiedForest.Job n (Slots n) (count n) :=
  let p := finProdFinEquiv.symm i
  ⟨NativeCopiedSourceStar.leafJob data (physical n) (clock data p.2 p.1) (number i).val,number i,rfl⟩

variable {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s} {q : mask.Quotient} {params : Parameters}

def layout (q : mask.Quotient) (p : Parameters) : Layout q p (Slots q.addresses.size) (count q.addresses.size) where
  sourceSlot := 0
  placement := physical _
  permits := permit
  seeds := List.range (count q.addresses.size)
  jobs := (List.finRange (Roots q.addresses.size)).map (job (cache q p))
  templates := by intro j h; obtain ⟨i,_,rfl⟩ := List.mem_map.mp h; exact NativeCopiedForest.templates_ports _ _ _ _ _

theorem ordered (q : mask.Quotient) (p : Parameters) : Ordered (layout q p) := by
  apply List.pairwise_map.mpr
  apply List.pairwise_map.mpr
  apply (List.pairwise_lt_finRange (Roots q.addresses.size)).imp
  intro i j smaller
  change 2*i.val+1 < 2*j.val+1
  omega

private theorem handle_clock (data : Table n b) (v : Fin n) (k : Fin (Slots n)) (f : Flavor) (ok : f.valid data v) :
    f.handle v k = clock data v k := by cases f <;> simp [Flavor.valid] at ok <;> simp [Flavor.handle,Flavor.clock,clock,ok]

private theorem handle_root (f : Flavor) (v : Fin n) (k : Fin (Slots n)) :
    (physical n).root (f.handle v k) = 2*(finProdFinEquiv (k,v) : Fin (Roots n)).val+1 := by cases f <;> rfl

private theorem marker_lt {a b : Fin (Slots n)} {u v : Fin n} (advance : a < b) :
    (finProdFinEquiv (a,u) : Fin (Roots n)).val < (finProdFinEquiv (b,v) : Fin (Roots n)).val :=
  NativeCopiedRounds.earlier advance

theorem visit (q : mask.Quotient) (p : Parameters) (v : Fin q.addresses.size) (k : Fin (Slots q.addresses.size))
    (f : Flavor) (ok : f.valid (cache q p) v) : Nonempty (Seen (layout q p) (f.handle v k)) := by
  let i : Fin (Roots q.addresses.size) := finProdFinEquiv (k,v)
  let j := job (cache q p) i
  have mem : j.original ∈ jobs (layout q p) := List.mem_map.mpr ⟨j,List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩,rfl⟩
  have location : clock (cache q p) (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm i).1 = f.handle v k := by
    simp only [i,Equiv.symm_apply_apply]
    exact (handle_clock _ _ _ _ ok).symm
  have home : j.original.id = (physical _).root (f.handle v k) := (handle_root f v k).symm
  apply NativeCopiedAdmission.seen _ (ordered q p) _
  · exact ⟨j.original,mem,home,location.symm,fun book => NativeCopiedSourceStar.leaf_covers _ _ _ _ _ book⟩
  · apply (GraphActivation.enabled_iff ..).mpr
    exact .inl (List.mem_range.mpr (home ▸ (number i).isLt))

private theorem seeded_ports (q : mask.Quotient) (p : Parameters) : NativeCopiedFirstWriters.Ports (layout q p) := by
  constructor <;> intro j mem <;> obtain ⟨x,inside,rfl⟩ := List.mem_map.mp mem <;>
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp inside
  · intro _; rfl
  · exact NativeCopiedRows.adjust_order _ _

private theorem register {op : Operation (edges q)} {i : Nat} (a b : Fin (Slots q.addresses.size))
    (slot : a < b) (gen : (op,i) ∈ (NativeRoles.operations (edges q) (cache q params) params.guard).zipIdx) :
    (⟨i,op,a,b,a⟩ : Registered (edges q) (Slots q.addresses.size)) ∈ NativeCopiedRows.register
      (NativeRoles.operations (edges q) (cache q params) params.guard) (layout q params).placement (layout q params).permits := by
  apply (NativeCopiedRows.register_exact ..).mpr
  refine ⟨gen,rfl,rfl,?_,decide_eq_true ⟨slot,rfl⟩⟩
  cases how : op.dispatch <;> simp [Registered.launchFits,how]

private theorem numbered {α : Type*} {op : α} {ops : List α} (present : op ∈ ops) :
    ∃ i, (op,i) ∈ ops.zipIdx := by
  obtain ⟨i,h,eq⟩ := List.mem_iff_getElem.mp present
  exact ⟨i,List.mk_mem_zipIdx_iff_getElem?.mpr ((List.getElem?_eq_getElem h).trans (congrArg some eq))⟩

private theorem roster {v : Fin q.addresses.size} (k : Fin (Slots q.addresses.size)) (f : Flavor) (ok : f.valid (cache q params) v) :
    f.cell v k ∈ (compiled (layout q params)).tickets := by
  apply List.mem_filter.mpr
  exact ⟨List.mem_flatMap.mpr ⟨_,f.listed _ ok,List.mem_map.mpr ⟨k,List.mem_finRange _,rfl⟩⟩,rfl⟩

/-- Every tight original edge propagates the exact bank to a later
layer, for every combination of hard marks and body ownership. -/
theorem step (compare : DecidableLE ℝ) (slots : Fin q.addresses.size → Fin (Slots q.addresses.size))
    {u v : Fin q.addresses.size} (before : Station (layout q params) slots u) (i : Fin q.packed.size)
    (edge : Incident (OriginalRows.graph (edges q)) i u ((edges q).get i).weight v)
    (tight : label q u + ((edges q).get i).weight = label q v) (advance : slots u < slots v) :
    Nonempty (Station (layout q params) slots v) := by
  let L := layout q params
  let f := before.donor
  let dest := NativeStationRows.next (cache q params) u v
  let target : NativeRoles.Target := ⟨dest.ticket,.write dest.lane⟩
  let op := f.command i edge target
  have valid := NativeStationRows.next_valid (cache q params) u v
  have gen : op ∈ NativeRoles.operations (edges q) (cache q params) params.guard :=
    (NativeStationRows.generated (cache q params) params.guard f before.valid i edge).1
  obtain ⟨k,numberedOp⟩ := numbered gen
  let row : Registered (edges q) (Slots q.addresses.size) := ⟨k,op,slots u,slots v,slots u⟩
  have installed := register (slots u) (slots v) advance numberedOp
  have donor : Callback L.placement row before.event.record (label q u) :=
    f.callback i edge target L.placement k _ _ _ _ rfl before.event.address before.price
  obtain ⟨y⟩ := visit q params v (slots v) dest valid
  refine ⟨⟨dest,valid,y,?_⟩⟩
  have levels := marker_lt (u := u) (v := v) advance
  have order : L.placement.root (f.handle u (slots u)) < L.placement.root (dest.handle v (slots v)) := by
    change (physical _).root _ < (physical _).root _
    rw [handle_root,handle_root]
    omega
  have regular := NativeCopiedAdmission.read compare L (ordered q params) (NativeCopiedBoundary.potential q)
    before.event y row donor installed (lane := dest.lane) rfl tight (.forward order)
  have wrote := donor.written installed (order := dest.lane) rfl
  change DirectReceipts.Written (compiled L) before.event.record (dest.cell v (slots v)) dest.lane
    (label q u + ((edges q).get i).weight) at wrote
  rw [tight] at wrote
  by_cases usesClone : dest = .terminalH
  · have prior : L.placement.root (f.handle u (slots u)) < L.placement.root (dest.cell v (slots v)) := by
      rw [usesClone]
      change (physical _).root _ < 2*(finProdFinEquiv (slots v,v) : Fin (Roots q.addresses.size)).val + 0
      rw [handle_root]; omega
    have stage : L.placement.root (dest.cell v (slots v)) < L.placement.root (dest.handle v (slots v)) := by
      rw [usesClone]
      exact Nat.lt_succ_self _
    have due : NativePassiveReceipts.admits y.root.job.location y.sample (dest.cell v (slots v)) (label q v) := by
      classical
      unfold NativePassiveReceipts.admits ClosedPhysicalRoot.gate
      apply decide_eq_true
      apply Or.inl
      have member := (NativeRootForest.entered (compiled L) L.seeds (jobs L) (GraphForest.initial L.source) y.root y.opened).1
      exact ((seeded_ports q params).home _ member _).trans_lt (stage.trans_eq y.home.symm)
    have lane : dest.lane = .receipt := usesClone ▸ rfl
    rw [lane] at wrote
    have bank := NativeCopiedFirstWriters.retired L (ordered q params) (seeded_ports q params) before.event
      (dest.cell v (slots v)) (roster _ dest valid) wrote (.prior prior) y.root y.opened y.sample y.archived due
    change dest.read y.record.2 v (slots v) = _
    have form (f : Flavor) (eq : f = .terminalH) (body : PhysicalBusiness.Body (Copy q.addresses.size (Slots q.addresses.size))) :
        f.read body v (slots v) = body.bank.done (f.cell v (slots v)) := by subst f; rfl
    exact (form dest usesClone _).trans bank
  · have form (f : Flavor) (eq : f ≠ .terminalH) (body : PhysicalBusiness.Body (Copy q.addresses.size (Slots q.addresses.size))) :
        f.read body v (slots v) = ExteriorWrites.slot body f.lane (f.cell v (slots v)) := by cases f <;> first | rfl | contradiction
    exact (form dest usesClone _).trans regular

/-- Distance ranks are used only by the proof to select an already
constructed copy on a tight path. No constructor of the physical layout
or job registration queries these ranks. -/
def slot (q : mask.Quotient) (v : Fin q.addresses.size) : Fin (Slots q.addresses.size) :=
  if v = q.source then 0 else ⟨NativeGrouping.number (label q) v+1,Nat.succ_lt_succ (NativeGrouping.number_bound (label q) v)⟩

private theorem next_layer (q : mask.Quotient) {u v : Fin q.addresses.size} (away : v ≠ q.source)
    (shorter : label q u < label q v) : slot q u < slot q v := by
  by_cases src : u = q.source
  · subst u; simp [slot,away,Fin.lt_def]
  · have inc : decide (NativeGrouping.number (label q) u < NativeGrouping.number (label q) v) = true :=
      ((NativeGrouping.embedding (label q)).compares u v).trans ((NativeGrouping.before_eq_true (label q) u v).mpr (.inl shorter))
    simpa [slot,src,away,Fin.lt_def] using of_decide_eq_true inc

private theorem smaller (q : mask.Quotient) {u v : Fin q.addresses.size} {i : Fin q.packed.size}
    (tight : label q u + ((edges q).get i).weight = label q v) : label q u < label q v := by
  have weight : 0 < ((edges q).get i).weight := by simpa only [edges,HardeningPipeline.edges_get] using NativeGroupedSolve.positive q i
  exact (lt_add_of_pos_right (label q u) weight).trans_eq tight

/-- All physical stations needed by the true shortest-path tree are
reached by strong induction, including any number of soft regions or
crossings through them. -/
theorem reached (compare : DecidableLE ℝ) (q : mask.Quotient) (p : Parameters) (v : Fin q.addresses.size) :
    Nonempty (Station (layout q p) (slot q) v) := by
  let wf := Finite.wellFounded_of_trans_of_irrefl (InvImage (· < ·) (label q))
  induction v using wf.induction with
  | h v prior =>
    by_cases src : v = q.source
    · subst v
      have marked : Flavor.hard.valid (cache q p) q.source := by
        change ((cache q p).get q.source).hard = true
        rw [NativeRoles.table_read]
        exact HardeningPipeline.source_hard (NativeGroupedSolve.prepared q p) (NativeGroupedSolve.positive q)
          p.blockPositive p.half p.halfPositive p.candidate p.comparable p.guard
      obtain ⟨x⟩ := visit q p q.source (slot q q.source) .hard marked
      have source : Flavor.hard.cell q.source (slot q q.source) = (layout q p).source := by
        have h : slot q q.source = 0 := by simp [slot]
        rw [h]; rfl
      refine ⟨⟨.hard,marked,x,?_⟩⟩
      change x.record.2.direct _ = _
      rw [source,(NativeCopiedBoundary.potential q).source]
      exact (NativeCopiedReceipts.source_read compare (layout q p)).2 _ (x.sampled compare)
    · let previous := NativeCopiedBoundary.parent q v src
      have less := smaller q previous.tight
      obtain ⟨old⟩ := prior previous.tail less
      exact step compare (slot q) old previous.id previous.edge previous.tight (next_layer q src less)

/-- Every original-input output row is correct, including unreachable
labels and the original edge IDs of the parent tree. The result holds
for arbitrary positive block, half-block and all other grouping inputs. -/
theorem finish_checked (compare : DecidableLE ℝ) (q : mask.Quotient) (p : Parameters) :
    OutputChecker.check (NativeCopiedSolve.finish compare (layout q p)) s = true := by
  apply NativeStationOutput.checked compare (layout q p) (slot q) (reached compare q p) (fun _ _ _ => rfl)
  intro e w
  exact register (slot q e.pred.tail) (slot q e.head) (next_layer q e.away (smaller q e.pred.tight))
    (NativeCopiedBoundary.request_generated e w)

def solve (es : InputEdges n m ℝ≥0) (s : Fin n) (p : Parameters) (compare : DecidableLE ℝ) : OutputChecker.Arrays n m ℝ≥0 :=
  let q := (ExecutableFrontend.sourceMask es s).quotient
  NativeCopiedSolve.finish compare (layout q p)

theorem solve_checked (es : InputEdges n m ℝ≥0) (s : Fin n) (p : Parameters) (compare : DecidableLE ℝ) :
    OutputChecker.check (solve es s p compare) s = true :=
  finish_checked compare (ExecutableFrontend.sourceMask es s).quotient p

theorem labels_eq_reference (es : InputEdges n m ℝ≥0) (s : Fin n) (p : Parameters) (compare : DecidableLE ℝ) :
    (solve es s p compare).labels = (OriginalSSSP.solve es s).labels :=
  OriginalSSSP.checked_labels_eq_reference _ s (solve_checked es s p compare)

theorem solve_exact (es : InputEdges n m ℝ≥0) (s v : Fin n) (p : Parameters) (compare : DecidableLE ℝ) {d : ℝ≥0}
    (stored : (solve es s p compare).labels.get v = some d) :
    OriginalOutput.IsDistance (OriginalRows.graph es) s v d ∧
      OriginalOutput.Walk (OriginalRows.graph es) (OriginalOutput.UsesParent (solve es s p compare).output) s v d :=
  OutputChecker.exact_when_true _ s v d (solve_checked es s p compare) stored

theorem solve_unreachable (es : InputEdges n m ℝ≥0) (s v : Fin n) (p : Parameters) (compare : DecidableLE ℝ) :
    (solve es s p compare).labels.get v = none ↔ ¬ OriginalOutput.Reachable (OriginalRows.graph es) s v :=
  (OutputChecker.sound _ _ (solve_checked es s p compare)).unreachable_iff v

theorem job_count (q : mask.Quotient) (p : Parameters) :
    (layout q p).jobs.length = (q.addresses.size+1)*q.addresses.size := by
  simp [layout,Roots,Slots]

end UndirectedSSSP.NativeStationRounds
