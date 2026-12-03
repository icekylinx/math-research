import NativeCopiedSolve

/-! Exact output from the observed writes of the copied forest. A soft site can
use a tight edge from one predecessor in its body. Strict decrease along
those predecessors recovers a whole body suffix and its actual entry copy. -/

noncomputable section

namespace UndirectedSSSP.NativeCopiedReceipts

open scoped NNReal
open NativeCopiedRows (Copy Registered Placement)
open NativeRoles (Address Edges Table)
open OriginalOutput (Incident OriginalWalk Walk IsDistance)
open PhysicalBusiness (Body Order)
open ClosedPhysicalRoot (Book)
open ProxyCalendar (Fire)

variable {n m b c : Nat} {edges : Edges n m}

/-- A sampled callback delivered a numbered original row to this copy. -/
def Observed (rows : NativeCopiedForest.Rows (c := c) edges)
    (book : Book (Copy n c) (Copy n c)) (target : Copy n c) (order : Order) (price : ℝ≥0) : Prop :=
  ∃ sample ∈ book.samples, DirectReceipts.Written rows sample target order price

/-- Direct batches launch at the donor's copy. Terminal batches can launch
at a different copy and read the retired price at the donor's own copy. -/
inductive Callback (placement : Placement n c) (row : Registered edges c)
    (sample : Fire × Body (Copy n c)) (price : ℝ≥0) : Prop where
  | direct (a : Address n) (dispatch : row.op.dispatch = .direct a)
      (live : placement.live ⟨a,row.fromSlot⟩ = true)
      (fired : (Copy.mk a row.fromSlot).index.val = sample.1.address)
      (read : sample.2.direct row.tail = some price)
  | terminal (a : Address n) (dispatch : row.op.dispatch = .terminal a)
      (live : placement.live ⟨a,row.launchSlot⟩ = true)
      (fired : (Copy.mk a row.launchSlot).index.val = sample.1.address)
      (read : sample.2.bank.done row.tail = some price)

theorem Callback.written {cache : Table n b} {factor : ℝ≥0} {placement : Placement n c}
    {permits : Registered edges c → Bool} {row : Registered edges c} {order : Order}
    {sample : Fire × Body (Copy n c)} {price : ℝ≥0}
    (callback : Callback placement row sample price)
    (registered : row ∈ NativeCopiedRows.register (NativeRoles.operations edges cache factor) placement permits)
    (physical : row.op.effect = .write order) :
    DirectReceipts.Written (NativeCopiedRows.compiled cache factor placement permits) sample row.head order
      (price + (edges.get row.op.id).weight) := by
  let batch := fun donor : PhysicalBusiness.Donor =>
    (⟨row.tail,donor,[row.business cache placement]⟩ : PhysicalBusiness.Batch (OriginalRows.graph edges) Copy.site)
  have emitted : ∃ donor, row.batch cache placement = some (batch donor) ∧
      BodyAssembly.SnapshotDonor (batch donor) sample price := by
    cases callback with
    | direct a dispatch live fired read =>
      exact ⟨.direct sample.1.address, by simp [Registered.batch,dispatch,live,fired,batch], .inl ⟨rfl,read⟩⟩
    | terminal a dispatch live fired read =>
      exact ⟨.terminal sample.1.address, by simp [Registered.batch,dispatch,live,fired,batch], .inr ⟨rfl,read⟩⟩
  obtain ⟨donor,built,has⟩ := emitted
  refine ⟨batch donor,NativeCopiedRows.compiled_emit cache factor placement permits registered built,
    price,has.fixed,row.op.id,_,row.op.original,?_,rfl⟩
  simp [batch,Registered.business,physical]

variable {rows : NativeCopiedForest.Rows (c := c) edges} {book : Book (Copy n c) (Copy n c)}
variable {s : Fin n} {owner : Fin n → Option (Fin b)} {label : Fin n → ℝ≥0}

/-- The source normalization and the two oriented Bellman inequalities on
numbered edges bound the labeling along every original source walk. -/
structure Potential (edges : Edges n m) (s : Fin n) (label : Fin n → ℝ≥0) : Prop where
  source : label s = 0
  bellman : ∀ {u v i w}, Incident (OriginalRows.graph edges) i u w v → label v ≤ label u + w

/-- Finite local evidence for the copied output. Only vertices that rely
on a physical write need to identify a sampled callback. An internal edge
retains its original input ID and needs no associated callback. -/
structure Local (rows : NativeCopiedForest.Rows (c := c) edges) (book : Book (Copy n c) (Copy n c))
    (s : Fin n) (owner : Fin n → Option (Fin b)) (label : Fin n → ℝ≥0) : Prop extends Potential edges s label where
  hard : ∀ v, v ≠ s → owner v = none → ∃ j : Fin c, Observed rows book ⟨⟨v,.hard⟩,j⟩ .direct (label v)
  soft : ∀ v j, owner v = some j →
    (∃ k : Fin c, Observed rows book ⟨⟨v,.entry⟩,k⟩ .exterior (label v)) ∨
    ∃ u i, owner u = some j ∧ Incident (OriginalRows.graph edges) i u (edges.get i).weight v ∧
      label u + (edges.get i).weight = label v

theorem Potential.lower (cert : Potential edges s label) {v : Fin n} {cost : ℝ≥0}
    (path : OriginalWalk (OriginalRows.graph edges) s v cost) : label v ≤ cost := by
  induction path with
  | nil => exact cert.source.le
  | snoc _ edge _ ih => exact (cert.bellman edge).trans (add_le_add ih le_rfl)

private theorem Potential.exact_read (feasible : Potential edges s label) {snapshot : Body (Copy n c)}
    (sound : PhysicalBusiness.Sound (OriginalRows.graph edges) s Copy.site snapshot) {target : Copy n c} {order : Order}
    (available : DirectReceipts.Covers snapshot target order (label target.site)) :
    ExteriorWrites.slot snapshot order target = some (label target.site) := by
  obtain ⟨z,stored,upper⟩ := available
  have path : OriginalWalk (OriginalRows.graph edges) s target.site z := by
    cases order with
    | direct => exact sound.2.1 _ _ stored
    | exterior => exact sound.2.2 _ _ stored
    | receipt => exact sound.1.1 _ _ stored
  exact le_antisymm upper (feasible.lower path) ▸ stored

theorem Observed.retained {target : Copy n c} {order : Order}
    (fired : Observed rows book target order (label target.site)) (feasible : Potential edges s label)
    (sound : PhysicalBusiness.Sound (OriginalRows.graph edges) s Copy.site book.physical)
    (history : DirectReceipts.History rows book) :
    ExteriorWrites.slot book.physical order target = some (label target.site) := by
  obtain ⟨sample,sampled,written⟩ := fired
  exact feasible.exact_read sound (history.delivered sample sampled target order _ written)

private def Entry (book : Body (Copy n c)) (owner : Fin n → Option (Fin b))
    (j : Fin b) (v : Fin n) (price : ℝ≥0) : Prop :=
  ∃ (x : Fin n) (k : Fin c) (a w : ℝ≥0), owner x = some j ∧
    book.exterior ⟨⟨x,.entry⟩,k⟩ = some a ∧
    Walk (OriginalRows.graph edges) (fun x _ y => owner x = some j ∧ owner y = some j) x v w ∧ a+w = price

private theorem Local.entries (cert : Local rows book s owner label)
    (positive : ∀ i, 0 < (edges.get i).weight)
    (sound : PhysicalBusiness.Sound (OriginalRows.graph edges) s Copy.site book.physical)
    (history : DirectReceipts.History rows book) :
    ∀ v j, owner v = some j → Entry (edges := edges) book.physical owner j v (label v) := by
  have wf := Finite.wellFounded_of_trans_of_irrefl (InvImage (· < ·) label)
  intro v
  induction v using wf.induction with
  | h v previous =>
    intro j owned
    rcases cert.soft v j owned with ⟨k,sampled⟩ | ⟨u,i,inside,edge,tight⟩
    · exact ⟨v,k,label v,0,owned,sampled.retained cert.toPotential sound history,.nil,add_zero _⟩
    · have smaller : label u < label v := tight ▸ lt_add_of_pos_right _ (positive i)
      obtain ⟨x,k,a,w,first,stored,suffix,total⟩ := previous u smaller j inside
      exact ⟨x,k,a,w+(edges.get i).weight,first,stored,.snoc suffix edge ⟨inside,owned⟩,
        (add_assoc _ _ _).symm.trans ((congrArg (· + (edges.get i).weight) total).trans tight)⟩

/-- Local callback receipts and tight in-body predecessors determine both
the true quotient distances and the last entry witnesses for the solver. -/
theorem Local.reached (cert : Local rows book s owner label) (positive : ∀ i, 0 < (edges.get i).weight)
    (sound : PhysicalBusiness.Sound (OriginalRows.graph edges) s Copy.site book.physical)
    (history : DirectReceipts.History rows book) {sourceSlot : Fin c}
    (seed : book.physical.direct ⟨⟨s,.hard⟩,sourceSlot⟩ = some 0) :
    (∀ v, IsDistance (OriginalRows.graph edges) s v (label v)) ∧
      NativeCopiedOutput.Reached (edges := edges) (s := s) (owner := owner) book.physical := by
  have hardRead v (unowned : owner v = none) :
      ∃ k : Fin c, book.physical.direct ⟨⟨v,.hard⟩,k⟩ = some (label v) := by
    by_cases root : v = s
    · subst v
      exact ⟨sourceSlot,cert.source.symm ▸ seed⟩
    · obtain ⟨k,sampled⟩ := cert.hard v root unowned
      exact ⟨k,sampled.retained cert.toPotential sound history⟩
  have entry := cert.entries positive sound history
  have metric v : IsDistance (OriginalRows.graph edges) s v (label v) := by
    refine ⟨?_,fun _ path => cert.toPotential.lower path⟩
    cases owned : owner v with
    | none =>
      obtain ⟨k,stored⟩ := hardRead v owned
      exact sound.2.1 ⟨⟨v,.hard⟩,k⟩ _ stored
    | some j =>
      obtain ⟨x,k,a,w,_,stored,suffix,total⟩ := entry v j owned
      exact total ▸ (sound.2.2 ⟨⟨x,.entry⟩,k⟩ a stored).append suffix.forget
  have unique v d (best : IsDistance (OriginalRows.graph edges) s v d) : label v = d :=
    le_antisymm (cert.toPotential.lower best.1) (best.2 _ (metric v).1)
  exact ⟨metric,fun v d owned best => unique v d best ▸ hardRead v owned,
    fun v j d owned best => unique v d best ▸ entry v j owned⟩

section Solver

open ExecutableFrontend (InputEdges SourceMask)
open NativeCopiedSolve (Layout)
open NativeGroupedSolve (Parameters geometry)

variable {r : Nat} {es : InputEdges n m ℝ≥0} {source : Fin n}
  {mask : SourceMask es source} {q : mask.Quotient} {params : Parameters}

abbrev compiled (layout : Layout q params c r) :=
  NativeCopiedRows.compiled (NativeRoles.table (geometry q params)) params.guard layout.placement layout.permits

def finalBook (compare : DecidableLE ℝ) (layout : Layout q params c r) :=
  (NativeCopiedSolve.run compare layout).result.output.book

theorem finalBook_eq (compare : DecidableLE ℝ) (layout : Layout q params c r) :
    finalBook compare layout = (NativeRootForest.run (compiled layout) layout.seeds
      (layout.jobs.map IndexedRootForest.Job.original) (GraphForest.initial layout.source)).book := by
  unfold finalBook NativeCopiedSolve.run
  rw [NativeCopiedForest.start_exact]

theorem history (compare : DecidableLE ℝ) (layout : Layout q params c r) :
    DirectReceipts.History (compiled layout) (finalBook compare layout) := by
  rw [finalBook_eq]
  apply NativeRootReceipts.history
  exact ⟨fun _ h => by contradiction,fun _ h => by contradiction,fun _ h => by contradiction⟩

/-- The source copy keeps its seeded zero in every observed snapshot and
in the final bank, including runs in which the source never fires. -/
theorem source_read (compare : DecidableLE ℝ) (layout : Layout q params c r) :
    (finalBook compare layout).physical.direct layout.source = some 0 ∧
    ∀ sample ∈ (finalBook compare layout).samples, sample.2.direct layout.source = some 0 := by
  rw [finalBook_eq]
  let rows := compiled layout
  let covered := fun snapshot : Body (Copy q.addresses.size c) =>
    DirectReceipts.Covers snapshot layout.source .direct 0
  let P := fun b : Book (Copy q.addresses.size c) (Copy q.addresses.size c) =>
    covered b.physical ∧ ∀ sample ∈ b.samples, covered sample.2
  have seed : P (GraphForest.initial layout.source) := by
    exact ⟨⟨0,by simp [ExteriorWrites.slot,GraphForest.initial,PhysicalBusiness.initial,RawRetirement.write,
      RawRetirement.improved],le_rfl⟩,fun _ h => by contradiction⟩
  have kept := NativeRootReceipts.preserves rows P layout.seeds (layout.jobs.map IndexedRootForest.Job.original)
    (fun job _ cuts a key b before => by
      let ports := job.location.ports
      let f := ClosedPhysicalRoot.event ports a key b.next
      let snap := rows.passive (ClosedPhysicalRoot.gate ports cuts) f b.physical
      constructor
      · exact ExteriorWrites.sends_keep f snap (fun t => cuts (ports.destination t)) rows.batches
          (snap,[]) layout.source .direct 0 before.1
      · intro sample sampled
        change sample ∈ (f,snap) :: b.samples at sampled
        rcases List.mem_cons.mp sampled with rfl | earlier
        · exact before.1
        · exact before.2 sample earlier) _ seed
  have zero (snapshot) (h : covered snapshot) : snapshot.direct layout.source = some 0 := by
    obtain ⟨z,stored,upper⟩ := h
    exact le_antisymm upper zero_le ▸ stored
  exact ⟨zero _ kept.1,fun sample sampled => zero _ (kept.2 sample sampled)⟩

/-- A later callback reads a previously written tight value at the same
full address. Only its timestamp and its membership in the run are needed. -/
theorem read_after (compare : DecidableLE ℝ) (layout : Layout q params c r)
    {label : Fin q.addresses.size → ℝ≥0} (feasible : Potential (HardeningPipeline.edges q.numerical) q.source label)
    {writer reader : Fire × Body (Copy q.addresses.size c)} {target : Copy q.addresses.size c} {order : Order}
    (sent : writer ∈ (finalBook compare layout).samples) (seen : reader ∈ (finalBook compare layout).samples)
    (earlier : writer.1.serial < reader.1.serial)
    (written : DirectReceipts.Written (compiled layout) writer target order (label target.site)) :
    ExteriorWrites.slot reader.2 order target = some (label target.site) := by
  have honest : DirectReceipts.Honest (OriginalRows.graph (HardeningPipeline.edges q.numerical)) q.source
      Copy.site (finalBook compare layout) := by
    rw [finalBook_eq]
    apply NativeRootReceipts.honest
    exact ⟨PhysicalBusiness.initial_sound _ _ _ layout.source rfl,fun _ h => by contradiction⟩
  exact feasible.exact_read (honest.2 reader seen)
    ((history compare layout).thenRead writer sent reader seen earlier target order _ written)

/-- Local receipts on this particular quotient certify the output lifted
through its actual address map to the original graph. -/
theorem checked (compare : DecidableLE ℝ) (layout : Layout q params c r)
    {label : Fin q.addresses.size → ℝ≥0} (cert : Local (compiled layout) (finalBook compare layout) q.source
      (geometry q params).owner.get label) :
    OutputChecker.check (NativeCopiedSolve.finish compare layout) source = true := by
  have positive (i) : 0 < ((HardeningPipeline.edges q.numerical).get i).weight := by
    simpa only [HardeningPipeline.edges_get] using NativeGroupedSolve.positive q i
  exact NativeCopiedSolve.checked compare layout (cert.reached positive (NativeCopiedSolve.run_sound compare layout)
    (history compare layout) (source_read compare layout).1).2

/-- The original-input checker accepts the measured copied execution from
local receipts on the actual positive source quotient. -/
theorem solve_checked (es : InputEdges n m ℝ≥0) (s : Fin n) (params : Parameters)
    (compare : DecidableLE ℝ) (compiler : (q : NativeGroupedSolve.Quotient es s) → Layout q params c r)
    (certified : ∀ q, ∃ label, Local (compiled (compiler q)) (finalBook compare (compiler q)) q.source
      (geometry q params).owner.get label) :
    OutputChecker.check (NativeCopiedSolve.solve es s params compare compiler) s = true := by
  obtain ⟨_,cert⟩ := certified (ExecutableFrontend.sourceMask es s).quotient
  exact checked compare _ cert

end Solver
end UndirectedSSSP.NativeCopiedReceipts
