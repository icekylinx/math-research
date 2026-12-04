import NativeBaseJobs

/-! In the ordinary full-support forest, each compiled operation supplies
a real undirected merge link. Every real role is in the source's opened
component, even when a soft site belongs to a body and no offer has yet
reached that role. Its physical price is tracked separately. -/

noncomputable section
namespace UndirectedSSSP.NativeBasePropagation

open scoped NNReal
open NativeGroupedSolve (Parameters geometry)
open ExecutableFrontend (InputEdges SourceMask)
open NativeRoles (Address Role Source Target Operation Edges Table)
open NativeOldRegistration (Demand base)
open NativeCopiedRows (Copy)
open NativeBaseJobs (F state placed layout real rootCopy)
open NativeCopiedBoundary (edges cache label)
open OriginalOutput (Incident OriginalWalk)
open NativeCopiedAdmission (Seen)

variable {n m c b : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s}
  {q : mask.Quotient} {params : Parameters}

private theorem base_real {a : Address n} (ready : a.role.real = true) : base a = a := by
  obtain ⟨v,r⟩ := a
  cases r <;> first | rfl | contradiction

private theorem roots (q : mask.Quotient) (params : Parameters) (ε : ℝ) (e : Demand (edges q))
    (generated : e.Generated params.guard (cache q params)) :
    ((F q params ε).location e.tail 0).tree = ((F q params ε).location e.head 0).tree := by
  let g := geometry q params
  let links := (NativeBaseForest.order g ε params.guard).1
  let link := NativeBaseForest.link g ε params.guard e
  have listed : link ∈ links := (NativeBaseForest.order_perm g ε params.guard).mem_iff.2
    (List.mem_map.mpr ⟨e,(NativeBaseForest.demands_exact g params.guard e).mpr generated,rfl⟩)
  have arc : NativeMergeHierarchy.Arc links (· ≤ link.height) e.tail.index e.head.index :=
    ⟨link,listed,le_rfl,.inl ⟨rfl,rfl⟩⟩
  obtain ⟨j,t,rd,cut⟩ := (NativeMergeHierarchy.inclusive_exact links (NativeBaseForest.ordered g ε params.guard)
    link.height e.tail.index e.head.index).2 (.cons arc (.nil _))
  obtain ⟨left,right⟩ := t.cut_inside _ cut
  obtain ⟨u,ux⟩ := t.name_surj NativeBaseCuts.mark left
  obtain ⟨v,vy⟩ := t.name_surj NativeBaseCuts.mark right
  let st := state q params ε
  have valid : NativeMergeHierarchy.Valid st := NativeMergeHierarchy.build_valid _
  have leftAt := NativeBaseCuts.get_embed st valid j t rd u
  have rightAt := NativeBaseCuts.get_embed st valid j t rd v
  change ((NativeBaseCuts.table st).get e.tail.index).tree = ((NativeBaseCuts.table st).get e.head.index).tree
  rw [← ux,← vy,leftAt,rightAt]
  rfl

theorem operation_root (q : mask.Quotient) (params : Parameters) (ε : ℝ) (op : Operation (edges q))
    (inside : op ∈ NativeRoles.operations (edges q) (cache q params) params.guard) :
    (placed q params ε).root ⟨op.tail,0⟩ = (placed q params ε).root ⟨op.head,0⟩ := by
  obtain ⟨i,valid,equal⟩ := List.mem_iff_getElem.mp inside
  apply roots q params ε (.original i op)
  exact List.mk_mem_zipIdx_iff_getElem?.mpr ((List.getElem?_eq_getElem valid).trans (congrArg some equal))

/-- Each station has a direct hard donor or an always-allocated late
donor. This choice is only used to locate the common opened root. -/
def station (tab : Table n b) (v : Fin n) : Address n :=
  ⟨v,if (tab.get v).hard then .hard else .late⟩

private theorem station_real (tab : Table n b) (v : Fin n) : real tab (station tab v) = true := by
  cases hx : (tab.get v).hard <;> simp [real,station,hx,NativeRoles.Role.real,NativeRoles.available]

private def fromStation (tab : Table n b) (u : Fin n) : Source n :=
  ⟨(station tab u).role,.direct (station tab u)⟩

private theorem station_eligible (tab : Table n b) (factor : ℝ≥0) (x y : Fin n) (w : ℝ≥0) :
    fromStation tab x ∈ NativeRoles.externalSources tab factor x y w := by
  cases hx : (tab.get x).hard with
  | false => simpa [fromStation,station,hx] using NativeRoles.exterior_late_direct_source tab factor (y := y) (w := w) hx
  | true => simpa [fromStation,station,hx] using NativeRoles.exterior_hard_source tab factor (y := y) (w := w) hx

private theorem soft_real {tab : Table n b} {v : Address n} (soft : (tab.get v.site).hard = false)
    (present : real tab v = true) : v.role = .sentinel ∨ v.role = .early ∨ v.role = .late := by
  obtain ⟨x,r⟩ := v
  change (tab.get x).hard = false at soft
  cases r <;> first | solve | simp [real,NativeRoles.Role.real,NativeRoles.available,soft] at present ⊢

private theorem generated_station {edges : Edges n m} (tab : Table n b) (factor : ℝ≥0) {x : Fin n} (y : Address n)
    (i : Fin m) (edge : Incident (OriginalRows.graph edges) i x (edges.get i).weight y.site)
    (isReal : real tab y = true) :
    NativeRoles.attach edges i x y.site edge (fromStation tab x) ⟨y.role,.scalar (Bool.and_eq_true_iff.mp isReal).1⟩ ∈
      NativeRoles.operations edges tab factor := by
  let sender := fromStation tab x
  have eligible := station_eligible tab factor x y.site (edges.get i).weight
  apply NativeRoles.directed_mem_operations tab factor i edge
  unfold NativeRoles.directed
  split
  · rename_i inside
    have sx : (tab.get x).hard = false := by
      cases hx : (tab.get x).hard <;> simp_all
    have sy : (tab.get y.site).hard = false := by
      cases hy : (tab.get y.site).hard <;> simp_all
    apply List.mem_append_right
    apply List.mem_flatMap.mpr
    refine ⟨sender,?_,List.mem_map.mpr ⟨⟨y.role,.scalar (Bool.and_eq_true_iff.mp isReal).1⟩,?_,rfl⟩⟩
    · change sender ∈ ([⟨.sentinel,.direct ⟨x,.sentinel⟩⟩,⟨.late,.direct ⟨x,.late⟩⟩,
        ⟨.lateClone,.terminal ⟨x,.late⟩⟩,⟨.receipt,.ready⟩] : List (Source n))
      simp [sender,fromStation,station,sx]
    · change _ ∈ ([⟨.sentinel,.scalar rfl⟩,⟨.early,.scalar rfl⟩,⟨.late,.scalar rfl⟩] : List Target)
      obtain ⟨v,r⟩ := y
      rcases soft_real sy isReal with h | h | h <;> change r = _ at h <;> subst r <;> simp
  · apply List.mem_flatMap.mpr
    refine ⟨sender,eligible,List.mem_map.mpr ⟨⟨y.role,.scalar (Bool.and_eq_true_iff.mp isReal).1⟩,?_,rfl⟩⟩
    by_cases hv : (tab.get y.site).hard = true
    ·
      have h : y.role = .hard := by
        have ok := (Bool.and_eq_true_iff.mp isReal).2
        simpa [NativeRoles.available,hv] using ok
      change _ ∈ (if (tab.get y.site).hard then [⟨.hard,.write .direct⟩,⟨.hard,.scalar rfl⟩] else _ : List Target)
      obtain ⟨v,r⟩ := y
      change r = .hard at h
      subst r
      simp only [hv,ite_true,List.mem_cons,List.not_mem_nil,or_false]
      exact .inr trivial
    · have soft : (tab.get y.site).hard = false := Bool.eq_false_of_not_eq_true hv
      change _ ∈ (if (tab.get y.site).hard then _ else
        [⟨.entry,.write .receipt⟩,⟨.entry,.write .exterior⟩,⟨.sentinel,.write .direct⟩,
         ⟨.early,.write .direct⟩,⟨.late,.write .direct⟩] ++
        [⟨.sentinel,.scalar rfl⟩,⟨.early,.scalar rfl⟩,⟨.late,.scalar rfl⟩] : List Target)
      rw [ite_eq_right hv]
      apply List.mem_append_right
      obtain ⟨v,r⟩ := y
      rcases soft_real soft isReal with h | h | h <;> change r = _ at h <;> subst r <;> simp

private theorem root_step (q : mask.Quotient) (params : Parameters) (ε : ℝ) {x : Fin q.addresses.size}
    (y : Address q.addresses.size) (real : NativeBaseJobs.real (cache q params) y = true)
    {i : Fin q.packed.size} {w : ℝ≥0} (edge : Incident (OriginalRows.graph (edges q)) i x w y.site) :
    (placed q params ε).root ⟨station (cache q params) x,0⟩ = (placed q params ε).root ⟨y,0⟩ := by
  have weight : ((edges q).get i).weight = w := by
    obtain ⟨e,stored,cost,_⟩ := edge
    exact (congrArg OriginalOutput.Edge.weight (Option.some.inj stored)).trans cost
  have found := generated_station (cache q params) params.guard y i (weight.symm ▸ edge) real
  exact operation_root q params ε _ found

private theorem source_hard (q : mask.Quotient) (params : Parameters) :
    ((cache q params).get q.source).hard = true := by
  rw [NativeRoles.table_read]
  exact HardeningPipeline.source_hard (NativeGroupedSolve.prepared q params) (NativeGroupedSolve.positive q)
    params.blockPositive params.half params.halfPositive params.candidate params.comparable params.guard

theorem station_root (q : mask.Quotient) (params : Parameters) (ε : ℝ) (v : Fin q.addresses.size) :
    (placed q params ε).root ⟨station (cache q params) v,0⟩ = (placed q params ε).root (rootCopy q) := by
  have follows {u : Fin q.addresses.size} {d : ℝ≥0} (path : OriginalWalk (OriginalRows.graph (edges q)) q.source u d) :
      (placed q params ε).root ⟨station (cache q params) u,0⟩ = (placed q params ε).root (rootCopy q) := by
    induction path with
    | nil => simp [station,source_hard,rootCopy]
    | @snoc x y _ w i _ edged _ ih =>
      have step := root_step q params ε (station (cache q params) y) (station_real _ _) edged
      exact step.symm.trans ih
  exact follows (NativeCopiedBoundary.metric q v).1

/-- Every allocated real role on the positive source quotient is served
by the same seeded merge root, including interior high sentinels. This
statement requires neither a predecessor offer nor a computed distance. -/
theorem same_root (q : mask.Quotient) (params : Parameters) (ε : ℝ) (a : Copy q.addresses.size 1)
    (present : real (cache q params) a.role = true) :
    (placed q params ε).root a = (placed q params ε).root (rootCopy q) := by
  obtain ⟨⟨v,r⟩,i⟩ := a
  obtain rfl : i = 0 := Subsingleton.elim ..
  by_cases atSource : v = q.source
  · subst v
    have allocated := (Bool.and_eq_true_iff.mp present).2
    change (NativeRoles.available ((cache q params).get q.source).hard).contains r = true at allocated
    have only : r = .hard := by simpa [source_hard,NativeRoles.available] using allocated
    subst r
    rfl
  · have edge := NativeCopiedBoundary.parent q v atSource
    exact (root_step q params ε ⟨v,r⟩ present edge.edge).symm.trans (station_root q params ε edge.tail)

theorem observed (q : mask.Quotient) (params : Parameters) (ε : ℝ) (ep : 0 < ε)
    (a : Copy q.addresses.size 1) (present : real (cache q params) a.role = true) :
    Nonempty (Seen (layout q params ε (NativeBaseJobs.widths _ _ _ ep)) a) := by
  let positive := NativeBaseJobs.widths q params ε ep
  let L := layout q params ε positive
  apply NativeCopiedAdmission.seen L (NativeBaseJobs.ordered q params ε positive) a
    (NativeBaseJobs.covers q params ε positive a present)
  apply (GraphActivation.enabled_iff ..).mpr
  apply Or.inl
  change (placed q params ε).root a ∈ [(placed q params ε).root (rootCopy q)]
  exact List.mem_singleton.mpr (same_root q params ε a present)

open NativeCopiedBoundary (Boundary Choice Writer)
open NativeRoles (Dispatch)

/-- The external emitter's real handle is determined by its registered
dispatch. Its terminal clone may read a different physical bank at the
same base slot. -/
def launch (x : Fin n) (w : Source n) : Address n :=
  match w.launch with
  | .direct a | .terminal a => a
  | _ => ⟨x,.hard⟩

private theorem source_shape (data : Table n b) (factor : ℝ≥0) {x y : Fin n} {p : ℝ≥0} {w : Source n}
    (ok : w ∈ NativeRoles.externalSources data factor x y p) :
    real data (launch x w) = true ∧
      (w.launch = .direct (launch x w) ∨ w.launch = .terminal (launch x w)) := by
  cases hard : (data.get x).hard with
  | true =>
    simp only [NativeRoles.externalSources,hard,ite_true,List.mem_singleton] at ok
    change w = ⟨.hard,.direct ⟨x,.hard⟩⟩ at ok
    subst w
    exact ⟨by simp [launch,real,NativeRoles.Role.real,NativeRoles.available,hard],.inl rfl⟩
  | false =>
    simp only [NativeRoles.externalSources,hard,Bool.false_eq_true,ite_false] at ok
    rcases List.mem_append.mp ok with late | early
    · change w ∈ ([⟨.late,.direct ⟨x,.late⟩⟩,⟨.lateClone,.terminal ⟨x,.late⟩⟩] : List (Source n)) at late
      rcases List.mem_cons.mp late with rfl | next
      · exact ⟨by simp [launch,real,NativeRoles.Role.real,NativeRoles.available,hard],.inl rfl⟩
      · obtain rfl := List.mem_singleton.mp next
        exact ⟨by simp [launch,real,NativeRoles.Role.real,NativeRoles.available,hard],.inr rfl⟩
    · split at early
      · change w ∈ ([⟨.early,.direct ⟨x,.early⟩⟩,⟨.earlyClone,.terminal ⟨x,.early⟩⟩] : List (Source n)) at early
        rcases List.mem_cons.mp early with rfl | next
        · exact ⟨by simp [launch,real,NativeRoles.Role.real,NativeRoles.available,hard],.inl rfl⟩
        · obtain rfl := List.mem_singleton.mp next
          exact ⟨by simp [launch,real,NativeRoles.Role.real,NativeRoles.available,hard],.inr rfl⟩
      · contradiction

private abbrev plan (q : mask.Quotient) (params : Parameters) (ε : ℝ) (ep : 0 < ε) :=
  layout q params ε (NativeBaseJobs.widths _ _ _ ep)

def firing (ε : ℝ) (ep : 0 < ε) (e : Boundary q params) (w : Choice e) :
    Seen (plan q params ε ep) ⟨launch e.pred.tail w.source,0⟩ :=
  (observed q params ε ep _ (source_shape _ _ w.eligible).1).some

/-- Read exactly the donor bank named by the original exterior row in
an actual observation of the source-seeded execution. -/
def price (ε : ℝ) (ep : 0 < ε) (e : Boundary q params) (w : Choice e) : Option ℝ≥0 :=
  let sample := (firing ε ep e w).record.2
  let donor : Copy q.addresses.size 1 := ⟨⟨e.pred.tail,w.source.role⟩,0⟩
  match w.source.launch with
  | .terminal _ => sample.bank.done donor
  | _ => sample.direct donor

theorem price_at_source (compare : DecidableLE ℝ) (ε : ℝ) (ep : 0 < ε) (e : Boundary q params) (w : Choice e)
    (initial : e.pred.tail = q.source) : price ε ep e w = some (label q e.pred.tail) := by
  have hard : ((cache q params).get e.pred.tail).hard = true := by
    rw [initial]
    exact source_hard q params
  have pick := w.eligible
  simp only [NativeRoles.externalSources,hard,ite_true,List.mem_singleton] at pick
  have id : w.source = ⟨.hard,.direct ⟨e.pred.tail,.hard⟩⟩ := pick
  let x := firing ε ep e w
  have zero := (NativeCopiedReceipts.source_read compare (plan q params ε ep)).2 _ (x.sampled compare)
  unfold price
  simp only [id,initial,NativeCopiedBoundary.potential q |>.source]
  exact zero

/-- For this explicit ordinary layout all registration, root activation
and observation premises are automatic. It suffices to establish the
bank value at one non-source boundary donor on each chosen tight path. -/
theorem finish_checked (compare : DecidableLE ℝ) (q : mask.Quotient) (params : Parameters) (ε : ℝ) (ep : 0 < ε)
    (guard : 1 ≤ params.guard) (choose : (e : Boundary q params) → Choice e)
    (reads : ∀ e, e.pred.tail ≠ q.source → price ε ep e (choose e) = some (label q e.pred.tail)) :
    OutputChecker.check (NativeCopiedSolve.finish compare (plan q params ε ep)) s = true := by
  let pick := fun _ : Address q.addresses.size => (0 : Fin 1)
  apply NativeCopiedBoundary.checked compare _ pick choose
  · intro e
    exact NativeBaseForest.installed (geometry q params) ε ep.le params.guard guard (fun a => a.role.index.val)
      (NativeCopiedBoundary.request e (choose e)) (NativeCopiedBoundary.request_generated e (choose e))
  · intro e
    let w := choose e
    have atDonor : price ε ep e w = some (label q e.pred.tail) := by
      by_cases start : e.pred.tail = q.source
      · exact price_at_source compare ε ep e w start
      · exact reads e start
    refine ⟨⟨launch e.pred.tail w.source,firing ε ep e w,rfl,?_⟩⟩
    rcases (source_shape _ _ w.eligible).2 with direct | terminal
    · refine .inl ⟨direct,?_⟩
      change (firing ε ep e w).record.2.direct ⟨⟨e.pred.tail,w.source.role⟩,0⟩ = _
      simpa only [price,direct] using atDonor
    · refine .inr ⟨terminal,?_⟩
      change (firing ε ep e w).record.2.bank.done ⟨⟨e.pred.tail,w.source.role⟩,0⟩ = _
      simpa only [price,terminal] using atDonor

theorem solve_checked (es : InputEdges n m ℝ≥0) (s : Fin n) (params : Parameters) (ε : ℝ) (ep : 0 < ε)
    (compare : DecidableLE ℝ) (guard : 1 ≤ params.guard) :
    let q := (ExecutableFrontend.sourceMask es s).quotient
    ∀ (choose : (e : Boundary q params) → Choice e),
      (∀ e, e.pred.tail ≠ q.source → price ε ep e (choose e) = some (label q e.pred.tail)) →
      OutputChecker.check (NativeBaseJobs.solve es s params ε ep compare) s = true :=
  fun choose reads => finish_checked compare _ params ε ep guard choose reads

end UndirectedSSSP.NativeBasePropagation
