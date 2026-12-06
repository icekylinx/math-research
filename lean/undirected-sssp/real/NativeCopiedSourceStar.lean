import NativeCopiedReceipts
import NativeCalendarCoverage

/-! A two-copy compiler with a single source callback. The source writes
the hard and exterior prices of its neighbors, then the handled solver
finishes each soft body on its own original edges. -/

noncomputable section

namespace UndirectedSSSP.NativeCopiedSourceStar

open scoped NNReal
open NativeCopiedRows (Copy Registered)
open NativeRoles (Edges Table Role)
open NativeCopiedReceipts (Observed Callback Local compiled finalBook)
open NativeGroupedSolve (Parameters geometry)
open ExecutableFrontend (InputEdges SourceMask sourceMask)
open OriginalOutput (Incident IsDistance OriginalWalk)
open PhysicalBusiness (Order Body)
open ProxyCalendar (Fire)

variable {n m b : Nat}

/-- The source reads slot zero. Only slot one is live at other vertices. -/
def placement (s : Fin n) : NativeCopiedRows.Placement n 2 where
  live a := if a.site = s then a.slot == 0 else a.slot == 1
  root _ := 0
  container _ := 0

def sourceCopy (s : Fin n) : Copy n 2 := ⟨⟨s,.hard⟩,0⟩

/-- A seeded or activated root with a single hard callback. -/
def leafJob {c : Nat} (cache : Table n b) (placed : NativeCopiedRows.Placement n c)
    (ticket : Copy n c) (root : Nat) : NativeRootForest.Job (Copy n c) (Copy n c) :=
  let loc : NativePhysicalCalendar.Addressing (Copy n c) (Copy n c) (.vertex true) :=
    ⟨NativeCopiedRows.ports cache placed ticket root (fun _ => 0),fun _ => some ticket,fun _ => .vertex true⟩
  ⟨.vertex true,loc,.leaf ticket,fun _ _ found => Option.some.inj found.symm,
    fun _ _ => 0,fun _ => NativePhysicalCalendar.leaf true⟩

private abbrev job (cache : Table n b) (s : Fin n) := leafJob cache (placement s) (sourceCopy s) 0

variable {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s}

def layout (q : mask.Quotient) (params : Parameters) : NativeCopiedSolve.Layout q params 2 1 where
  sourceSlot := 0
  placement := placement q.source
  permits _ := true
  seeds := [0]
  jobs := [⟨job (NativeRoles.table (geometry q params)) q.source,0,rfl⟩]
  templates := by
    intro j h
    obtain rfl := List.mem_singleton.mp h
    exact NativeCopiedForest.templates_ports _ _ _ _ _

theorem leaf_covers {c : Nat} (cache : Table n b) (placed : NativeCopiedRows.Placement n c)
    (ticket : Copy n c) (root : Nat) {edges : Edges n m} (rows : NativeCopiedForest.Rows (c := c) edges)
    (book : ClosedPhysicalRoot.Book (Copy n c) (Copy n c)) :
    (leafJob cache placed ticket root).Covers rows book := by
  apply NativeCalendarCoverage.covers_of_sweep
  · intro site _ _
    change MarkTree.Site (.vertex true : MarkTree.Tree ℝ) at site
    cases site
    rfl
  · intro a owned
    change a = ticket at owned
    subst a
    rfl
  · apply NativeCalendarCoverage.Sweep.leaf

/-- The seeded leaf really fires, and its sampled donor is zero. -/
theorem sample (compare : DecidableLE ℝ) (q : mask.Quotient) (params : Parameters) :
    let plan := layout q params
    ∃ record ∈ (finalBook compare plan).samples, record.1.address = plan.source.index.val ∧
      record.2.direct plan.source = some 0 := by
  let plan := layout q params
  let rows := compiled plan
  let root := job (NativeRoles.table (geometry q params)) q.source
  let start := GraphForest.initial (A := Copy q.addresses.size 2) (sourceCopy q.source)
  have same : finalBook compare plan = (NativeRootForest.run rows [0] [root] start).book :=
    NativeCopiedReceipts.finalBook_eq compare plan
  have valid : PhysicalBusiness.Sound (OriginalRows.graph (HardeningPipeline.edges q.numerical)) q.source
      Copy.site start.physical := PhysicalBusiness.initial_sound _ _ _ (sourceCopy q.source) rfl
  have enabled : GraphForest.rootEnabled [0] (NativeRootForest.run rows [0] [root] start).book root.id = true :=
    (GraphActivation.enabled_iff ..).mpr (.inl (List.mem_singleton_self _))
  obtain ⟨_,o,handle,logged,_⟩ := NativeRootForest.activated_handle rows [0] [root] (by simp) start valid
    (List.mem_singleton_self root) (sourceCopy q.source) rfl enabled (fun b _ => leaf_covers _ _ _ _ _ b)
  have present : (o.reading.event,o.snapshot) ∈ (finalBook compare plan).samples := same.symm ▸ logged.sample
  have addr := congrArg Fire.address logged.template
  change o.reading.event.address = o.handle.index.val at addr
  exact ⟨_,present,addr.trans (congrArg (fun a => a.index.val) handle),(NativeCopiedReceipts.source_read compare plan).2 _ present⟩

private theorem write (compare : DecidableLE ℝ) (q : mask.Quotient) (params : Parameters)
    {v : Fin q.addresses.size} (outside : v ≠ q.source) (i : Fin q.packed.size)
    (edge : Incident (NativeSelectedPaths.graph q.numerical) i q.source
      ((HardeningPipeline.edges q.numerical).get i).weight v) (role : Role) (order : Order)
    (registered : NativeRoles.attach (HardeningPipeline.edges q.numerical) i q.source v edge
      ⟨.hard,.direct ⟨q.source,.hard⟩⟩ ⟨role,.write order⟩ ∈
      NativeRoles.operations (HardeningPipeline.edges q.numerical) (NativeRoles.table (geometry q params)) params.guard) :
    Observed (compiled (layout q params)) (finalBook compare (layout q params)) ⟨⟨v,role⟩,1⟩ order
      ((HardeningPipeline.edges q.numerical).get i).weight := by
  let edges := HardeningPipeline.edges q.numerical
  let op := NativeRoles.attach edges i q.source v edge ⟨.hard,.direct ⟨q.source,.hard⟩⟩ ⟨role,.write order⟩
  let cache := NativeRoles.table (geometry q params)
  let ops := NativeRoles.operations edges cache params.guard
  obtain ⟨idx,h,eq⟩ := List.mem_iff_getElem.mp registered
  let row : Registered edges 2 := ⟨idx,op,0,1,0⟩
  have inRows : row ∈ NativeCopiedRows.register ops (placement q.source) (fun _ => true) := by
    apply (NativeCopiedRows.register_exact ..).mpr
    refine ⟨List.mk_mem_zipIdx_iff_getElem?.mpr ?_,?_,?_,rfl, rfl⟩
    · exact (List.getElem?_eq_getElem h).trans (congrArg some eq)
    · simp [row,op,Registered.tail,NativeRoles.attach,placement,Copy.site]
    · simp [row,op,Registered.head,NativeRoles.attach,placement,Copy.site,outside]
  obtain ⟨record,actual,addr,zero⟩ := sample compare q params
  have callback : Callback (placement q.source) row record 0 :=
    .direct ⟨q.source,.hard⟩ rfl (by simp [row,placement,Copy.site]) addr.symm zero
  refine ⟨record,actual,?_⟩
  change DirectReceipts.Written (NativeCopiedRows.compiled cache params.guard (placement q.source) (fun _ => true))
    record row.head order (edges.get row.op.id).weight
  simpa only [zero_add] using callback.written inRows (order := order) rfl

/-- Every non-loop edge away from the source lies inside one soft body. -/
def SourceBoundaries (edges : Edges n m) (s : Fin n) (owner : Fin n → Option (Fin b)) : Prop :=
  ∀ {u v i w}, Incident (OriginalRows.graph edges) i u w v → u ≠ v → u ≠ s → v ≠ s →
    ∃ j, owner u = some j ∧ owner v = some j

theorem predecessor {edges : Edges n m} {label : Fin n → ℝ≥0}
    (metric : ∀ v, IsDistance (OriginalRows.graph edges) s v (label v))
    (positive : ∀ i, 0 < (edges.get i).weight) {v : Fin n} (away : v ≠ s) :
    ∃ u i, Incident (OriginalRows.graph edges) i u (edges.get i).weight v ∧
      u ≠ v ∧ label u + (edges.get i).weight = label v := by
  have path := (metric v).1
  generalize price : label v = cost at path
  cases path with
  | nil => exact (away rfl).elim
  | @snoc u _ a w i prefixPath edge _ =>
    have weight : (edges.get i).weight = w := by
      obtain ⟨row,stored,eq,_⟩ := edge
      exact (congrArg OriginalOutput.Edge.weight (Option.some.inj stored)).trans eq
    have tight : label u + w = label v := by
      refine le_antisymm ?_ ((metric v).2 _ ((metric u).1.snoc edge trivial))
      rw [price]
      exact add_le_add ((metric u).2 a prefixPath) le_rfl
    have smaller : label u < label v := tight ▸ lt_add_of_pos_right _ (weight ▸ positive i)
    exact ⟨u,i,weight.symm ▸ edge,fun eq => (lt_irrefl _) (eq ▸ smaller),by rw [weight,← price,tight]⟩

/-- Every needed source-neighbor price is produced by the same callback.
Other soft sites use their selected last tight edge within the body. -/
theorem local_receipts (compare : DecidableLE ℝ) (q : mask.Quotient) (params : Parameters)
    (topology : SourceBoundaries (HardeningPipeline.edges q.numerical) q.source (geometry q params).owner.get) :
    ∃ label, Local (compiled (layout q params)) (finalBook compare (layout q params)) q.source
      (geometry q params).owner.get label := by
  let edges := HardeningPipeline.edges q.numerical
  let g := geometry q params
  let cache := NativeRoles.table g
  let label := fun v => (NativeGroupedSolve.covered q v).choose
  have metric v : IsDistance (OriginalRows.graph edges) q.source v (label v) :=
    (NativeGroupedSolve.covered q v).choose_spec
  have feasible : NativeCopiedReceipts.Potential edges q.source label :=
    ⟨le_antisymm ((metric q.source).2 _ .nil) zero_le,fun {_ v _ _} edge =>
      (metric v).2 _ ((metric _).1.snoc edge trivial)⟩
  have positive i : 0 < (edges.get i).weight := by
    simpa only [edges,HardeningPipeline.edges_get] using NativeGroupedSolve.positive q i
  have sourceHard : (cache.get q.source).hard = true := by
    rw [NativeRoles.table_read]
    exact HardeningPipeline.source_hard (NativeGroupedSolve.prepared q params) (NativeGroupedSolve.positive q)
      params.blockPositive params.half params.halfPositive params.candidate params.comparable params.guard
  have owners v : g.owner.get v = none ↔ (cache.get v).hard = true := by
    rw [NativeRoles.table_read]
    exact NativeGeometryWords.owners_exact (NativeGroupedSolve.prepared q params) (NativeGroupedSolve.positive q)
      params.blockPositive params.half params.halfPositive params.candidate params.comparable params.guard
      params.envelopeDenominator params.floor v
  have sender (v : Fin q.addresses.size) (w : ℝ≥0) :=
    NativeRoles.exterior_hard_source cache params.guard (y := v) (w := w) sourceHard
  refine ⟨label,feasible,?_,?_⟩
  · intro v away unowned
    obtain ⟨u,i,edge,different,tight⟩ := predecessor metric positive away
    have fromSource : u = q.source := by
      by_contra outside
      obtain ⟨j,_,owned⟩ := topology edge different outside away
      rw [unowned] at owned
      contradiction
    subst u
    rw [feasible.source,zero_add] at tight
    have op := (NativeRoles.exterior_hard_target cache params.guard i edge ((owners v).mp unowned) (sender v _)).1
    exact ⟨1,tight ▸ write compare q params away i edge .hard .direct op⟩
  · intro v j owned
    have away : v ≠ q.source := by
      intro eq
      subst v
      rw [(owners _).mpr sourceHard] at owned
      contradiction
    obtain ⟨u,i,edge,different,tight⟩ := predecessor metric positive away
    by_cases fromSource : u = q.source
    · subst u
      rw [feasible.source,zero_add] at tight
      have soft : (cache.get v).hard = false := by
        apply Bool.eq_false_of_not_eq_true
        intro hard
        rw [(owners _).mpr hard] at owned
        contradiction
      have op := (NativeRoles.exterior_late_target cache params.guard i edge
        (NativeRoles.boundary_of_hard_left cache sourceHard) soft (sender v _)).2.2
      exact .inl ⟨1,tight ▸ write compare q params away i edge .entry .exterior op⟩
    · obtain ⟨j',inside,head⟩ := topology edge different fromSource away
      obtain rfl : j' = j := Option.some.inj (head.symm.trans owned)
      exact .inr ⟨u,i,inside,edge,tight⟩

/-- Run the fixed two-copy layout on the source quotient, then recover the
original input edge IDs with the ordinary copied solver. -/
def solve (es : InputEdges n m ℝ≥0) (s : Fin n) (params : Parameters) (compare : DecidableLE ℝ) :=
  NativeCopiedSolve.solve es s params compare (fun q => layout q params)

theorem solve_checked (es : InputEdges n m ℝ≥0) (s : Fin n) (params : Parameters) (compare : DecidableLE ℝ)
    (topology : let q := (sourceMask es s).quotient
      SourceBoundaries (HardeningPipeline.edges q.numerical) q.source (geometry q params).owner.get) :
    OutputChecker.check (solve es s params compare) s = true := by
  obtain ⟨_,cert⟩ := local_receipts compare (sourceMask es s).quotient params topology
  exact NativeCopiedReceipts.checked compare _ cert

/-- Parallel spokes, loops, and arbitrary edge weights are allowed. The
star condition only concerns the positive quotient of the source component. -/
theorem star_checked (es : InputEdges n m ℝ≥0) (s : Fin n) (params : Parameters) (compare : DecidableLE ℝ)
    (star : let q := (sourceMask es s).quotient
      ∀ i, let e := (HardeningPipeline.edges q.numerical).get i
        e.left = q.source ∨ e.right = q.source ∨ e.left = e.right) :
    OutputChecker.check (solve es s params compare) s = true := by
  apply solve_checked
  intro q x y i w edge distinct awayX awayY
  obtain ⟨row,stored,_,ends⟩ := edge
  have atRow : (HardeningPipeline.edges q.numerical).get i = row := Option.some.inj stored
  rcases ends with ⟨left,right⟩ | ⟨left,right⟩
  all_goals have shape := star i
  all_goals dsimp only at shape
  all_goals rw [atRow] at shape
  all_goals grind

/-- In particular the compiler is correct whenever contraction leaves one
or two source-component vertices, irrespective of the input graph size. -/
theorem two_vertices_checked (es : InputEdges n m ℝ≥0) (s : Fin n) (params : Parameters) (compare : DecidableLE ℝ)
    (small : (sourceMask es s).quotient.addresses.size ≤ 2) :
    OutputChecker.check (solve es s params compare) s = true := by
  apply solve_checked
  intro q x y _ _ _ distinct awayX awayY
  have lx : x.val < q.addresses.size := x.isLt
  have ly : y.val < q.addresses.size := y.isLt
  have ls : q.source.val < q.addresses.size := q.source.isLt
  have xy : x.val ≠ y.val := fun h => distinct (Fin.ext h)
  have xs : x.val ≠ q.source.val := fun h => awayX (Fin.ext h)
  have ys : y.val ≠ q.source.val := fun h => awayY (Fin.ext h)
  change q.addresses.size ≤ 2 at small
  omega

end UndirectedSSSP.NativeCopiedSourceStar
