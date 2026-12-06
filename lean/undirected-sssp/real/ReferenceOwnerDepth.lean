import ReferenceOwnerCoverage
import NativeRadialEnvelope

/-! The actual simple post-cut owner path after its pivot lies in one
strict component of the weighted coarse marking. Every hard host pays
its own real role, so the weighted cap also bounds the number of darts. -/

noncomputable section

namespace UndirectedSSSP.ReferenceOwnerDepth

open scoped NNReal
open TreeMarks (Forest Small)
open PostorderMarks (labels flags edge roots linked)
open ReferencePivots (SmallMass exposedMass)
open ReferenceDetours (Host)
open ReferenceOwners (PaidRoute)
open MSTTreeBuilder (Named Good)
open TruncatedPrim (Graph tail head)
open Relation (ReflTransGen)

variable {n m k : Nat} {s : Fin n} {es : OriginalMarks.Original n m}
  {p : OriginalMarks.Prepared es s k} {g : HardeningPipeline.Geometry es p}
  {included : ∀ x, OriginalMarks.selected p x=true → g.stage.hard.get x=true}

local notation "Result" => ReferencePivots.Result g included

private theorem expose_le {A : Type*} (weight : A → Nat) (f : Forest (A×Bool))
    (positive : ∀ x∈labels Prod.fst f,1≤weight x) :
    TreeMarks.exposed f≤exposedMass weight f := by
  induction f with
  | nil => rfl
  | node a c s ic is =>
    rcases a with ⟨a,b⟩
    have here : 1≤weight a := positive _ List.mem_cons_self
    have child := ic (fun x h => positive x (List.mem_cons_of_mem _ (List.mem_append_left _ h)))
    have sibling := is (fun x h => positive x (List.mem_cons_of_mem _ (List.mem_append_right _ h)))
    cases b
    · exact Nat.add_le_add (Nat.add_le_add here child) sibling
    · exact sibling

private theorem unweighted_small {A : Type*} (weight : A → Nat) (cap : Nat) (f : Forest (A×Bool))
    (positive : ∀ x∈labels Prod.fst f,1≤weight x) (small : SmallMass weight cap f) : Small cap f := by
  induction f with
  | nil => exact trivial
  | node a c s ic is =>
    rcases a with ⟨a,b⟩
    have here : 1≤weight a := positive _ List.mem_cons_self
    have child : ∀ x∈labels Prod.fst c,1≤weight x :=
      fun x h => positive x (List.mem_cons_of_mem _ (List.mem_append_left _ h))
    have sibling : ∀ x∈labels Prod.fst s,1≤weight x :=
      fun x h => positive x (List.mem_cons_of_mem _ (List.mem_append_right _ h))
    exact ⟨fun clear => (Nat.add_le_add here (expose_le weight c child)).trans_lt (small.1 clear),
      ic child small.2.1,is sibling small.2.2⟩

private theorem hard_mass (positive : ∀ i,0<(es i).cost) (x : Fin n) (hard : g.stage.hard.get x=true) :
    1≤(ReferencePivots.hostMass (NativeRoles.table g)).get x := by
  have self := NativeRadialEnvelope.hard_host_self g positive x hard
  have bit : ((NativeRoles.table g).get x).hard=true := by
    simpa only [NativeRoles.table_read] using hard
  rw [ReferencePivots.host_mass_at]
  have part := Finset.single_le_sum (f := fun v : Fin n => if ((NativeRoles.table g).get v).host=x
      then ReferencePivots.customerMass ((NativeRoles.table g).get v).hard else 0)
    (fun i _ => Nat.zero_le _) (Finset.mem_univ x)
  simpa [self,bit,ReferencePivots.customerMass,NativeRoles.available] using part

private theorem shape_roots {a b : Nat} (t : Named a b) (c s : Forest (Fin a)) :
    roots id (AutomaticMarkedMST.shape t c s)=t.root::roots id s := by
  induction t generalizing c s with
  | vertex => rfl
  | join l d r il ir => exact il _ _

private theorem shape_edges {a b : Nat} (t : Named a b) (c s : Forest (Fin a)) (x y : Fin a)
    (adj : AutomaticMarkedMST.adjacent t x y ∨ edge id c x y ∨ edge id s x y ∨
      linked t.root (roots id c) x y) :
    edge id (AutomaticMarkedMST.shape t c s) x y := by
  induction t generalizing c s with
  | vertex v => simpa [AutomaticMarkedMST.shape,edge,AutomaticMarkedMST.adjacent,Named.root,
      or_assoc,or_comm,or_left_comm] using adj
  | join l d r il ir =>
    apply il
    rcases adj with (left|right|ab|ba)|child|sib|link
    · exact Or.inl left
    · exact Or.inr (Or.inl (ir _ _ (Or.inl right)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨ab.1,by simp [shape_roots,ab.2]⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨ba.1,by simp [shape_roots,ba.2]⟩)))
    · exact Or.inr (Or.inl (ir _ _ (Or.inr (Or.inr (Or.inl child)))))
    · exact Or.inr (Or.inr (Or.inl sib))
    · rcases link with ⟨a,b⟩|⟨a,b⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨a,by simp [shape_roots,b]⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨a,by simp [shape_roots,b]⟩)))

private theorem named_edge {a b : Nat} {W : Type*} {graph : Graph a b W}
    {kept : List (Fin b)} {t : Named a b} (valid : Good graph kept t) {d : TruncatedPrim.Dart b}
    (used : d.1∈t.ids) : AutomaticMarkedMST.adjacent t (tail graph d) (head graph d) := by
  induction valid with
  | vertex => simp [Named.ids] at used
  | @join l r gl gr join retained left right separate il ir =>
    rcases List.mem_cons.mp used with same | old
    · change AutomaticMarkedMST.adjacent l _ _ ∨ AutomaticMarkedMST.adjacent r _ _ ∨
        (tail graph d=l.root ∧ head graph d=r.root) ∨ (head graph d=l.root ∧ tail graph d=r.root)
      rcases d with ⟨i,face⟩
      rcases join with ⟨j,other⟩
      change i=j at same
      subst j
      cases face <;> cases other
      · exact .inr (.inr (.inl ⟨left,right⟩))
      · exact .inr (.inr (.inr ⟨left,right⟩))
      · exact .inr (.inr (.inr ⟨left,right⟩))
      · exact .inr (.inr (.inl ⟨left,right⟩))
    · rcases List.mem_append.mp old with inL | inR
      · exact .inl (il inL)
      · exact .inr (.inl (ir inR))

private theorem roots_relabel {A B : Type*} (name : A → B) (f : Forest A) :
    roots name f=(roots id f).map name := by
  induction f with
  | nil => rfl
  | node a c s ic is => simp only [roots,id_eq,List.map_cons,is]

private theorem edge_relabel {A B : Type*} (name : A → B) (f : Forest A) {x y}
    (adj : edge id f x y) : edge name f (name x) (name y) := by
  induction f with
  | nil => exact adj
  | node a c s ic is =>
    rcases adj with (⟨first,last⟩|⟨first,last⟩)|child|sibling
    · exact .inl (.inl ⟨congrArg name first,by rw [roots_relabel]; exact List.mem_map.mpr ⟨y,last,rfl⟩⟩)
    · exact .inl (.inr ⟨congrArg name first,by rw [roots_relabel]; exact List.mem_map.mpr ⟨x,last,rfl⟩⟩)
    · exact .inr (.inl (ic child))
    · exact .inr (.inr (is sibling))

private theorem seal_shape {A : Type*} (weight : A → Nat) (limit : Nat) (f : Forest A) :
    (GlobalCost.sealHosts weight limit f).1.map Prod.fst=f := by
  induction f with
  | nil => rfl
  | node a c s ic is =>
    generalize ec : GlobalCost.sealHosts weight limit c=pc at ic ⊢
    generalize es : GlobalCost.sealHosts weight limit s=ps at is ⊢
    rcases pc with ⟨cs,cn⟩
    rcases ps with ⟨ss,sn⟩
    simp only [GlobalCost.sealHosts,ec,es]
    split <;> simp only [Forest.map,ic,is]

private theorem branch_shape {A : Type*} (f : Forest (A × Bool)) :
    (GlobalCost.branch f).1.map Prod.fst=f.map Prod.fst := by
  induction f with
  | nil => rfl
  | node a c s ic is =>
    rcases a with ⟨a,b⟩
    generalize ec : GlobalCost.branch c=pc at ic ⊢
    generalize es : GlobalCost.branch s=ps at is ⊢
    rcases pc with ⟨cs,cn⟩
    rcases ps with ⟨ss,sn⟩
    simp only [GlobalCost.branch,ec,es]
    split <;> simp only [Forest.map,ic,is]

private theorem exact_shape (out : Result) :
    out.selection.marked.map Prod.fst=
      (AutomaticMarkedMST.shape out.tree.tree .nil .nil).map (HostReference.site out.reference.index) := by
  rw [out.selection_exact]
  exact (branch_shape _).trans (seal_shape _ _ _)

private theorem labels_relabel {A B : Type*} (name : A → B) (f : Forest A) :
    labels name f=(labels id f).map name := by
  induction f with
  | nil => rfl
  | node a c s ic is => simp only [labels,id_eq,List.map_cons,List.map_append,ic,is]

private theorem marked_labels (out : Result) :
    labels Prod.fst out.selection.marked=
      (labels Prod.fst (ReferenceCorridors.shapeOf out)).map (HostReference.site out.reference.index) := by
  have source := congrArg (labels id) (exact_shape out)
  rw [PostorderMarks.labels_map,PostorderMarks.labels_map,Function.id_comp,Function.id_comp] at source
  have dense := congrArg (labels id) (ReferenceCorridors.shape_sites out.tree.tree none .nil .nil)
  rw [PostorderMarks.labels_map,Function.id_comp] at dense
  exact source.trans ((labels_relabel _ _).trans (congrArg (List.map (HostReference.site out.reference.index)) dense.symm))

private theorem shapes_forall (out : Result) (positive : ∀ i,0<(es i).cost) :
    ∀ x∈labels Prod.fst out.selection.marked,1≤out.selection.mass.get x := by
  intro x found
  rw [marked_labels] at found
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp found
  rw [out.selection_exact]
  exact hard_mass positive _ (HostReference.site_hard out.reference.index j)

/-- Each hard host in the coarse tree pays at least one unit of customer
mass, so every pivot-deleted component also obeys the ordinary size cap. -/
theorem deleted_small (out : Result) (positive : ∀ i,0<(es i).cost) :
    Small (ReferencePivots.cap n) out.selection.marked :=
  unweighted_small out.selection.mass.get (ReferencePivots.cap n) out.selection.marked
    (shapes_forall out positive) out.branch_bound

private abbrev treeGraph (out : Result) :=
  ReferenceMarkedForest.graph (HostReferencePairs.reduce out.reference.edges)

private theorem adj_shape (out : Result) {x y : Host out} {i : ReferenceCorridors.EdgeId out}
    (used : (y,i)∈ReferenceOwners.adjacency out x) :
    edge Prod.fst out.selection.marked (HostReference.site out.reference.index x)
      (HostReference.site out.reference.index y) := by
  let site := HostReference.site out.reference.index
  obtain ⟨actual,alive,_⟩ := (ReferenceMarkedForest.selected_row _ _ _ _ _ _).mp used
  have named := ((ReferenceOwners.uncut_iff out _).mp alive).1
  obtain ⟨physical,read,_,ends⟩ := actual
  have row : (HostReferencePairs.reduce out.reference.edges).get i=physical := Option.some.inj read
  have choose : ∃ d : TruncatedPrim.Dart (HostReferencePairs.representatives out.reference.edges).length,
      d.1=i ∧ tail (treeGraph out) d=x ∧ head (treeGraph out) d=y := by
    rcases ends with ⟨left,right⟩ | ⟨right,left⟩
    · exact ⟨(i,false),rfl,(congrArg OriginalOutput.Edge.left row).trans left,
        (congrArg OriginalOutput.Edge.right row).trans right⟩
    · exact ⟨(i,true),rfl,(congrArg OriginalOutput.Edge.right row).trans left,
        (congrArg OriginalOutput.Edge.left row).trans right⟩
  obtain ⟨d,key,sx,sy⟩ := choose
  have abstract := named_edge out.tree.valid (key.symm ▸ named)
  have shaped := shape_edges out.tree.tree .nil .nil _ _ (.inl abstract)
  have concrete := edge_relabel site _ shaped
  have erased := congrArg (fun f => edge id f (site x) (site y)) (exact_shape out)
  rw [PostorderMarks.edge_map,PostorderMarks.edge_map,Function.id_comp,Function.id_comp] at erased
  exact erased.symm ▸ sx ▸ sy ▸ concrete

private theorem clear_site (out : Result) (h : Host out) (notPivot : ReferenceCorridors.pivotBits out h=false) :
    HostReference.site out.reference.index h∉flags out.selection.marked := by
  intro yes
  have exactList : out.selection.pivots=ReferencePivots.nodes out.selection.marked s := by
    rw [out.selection_exact]; rfl
  have compile : HostReference.site out.reference.index h∈out.selection.pivots := by
    rw [exactList,ReferencePivots.node_mem]
    exact .inr yes
  exact Bool.false_ne_true (notPivot.symm.trans ((ReferenceCorridors.pivot_at out h).mpr compile))

private theorem clear_target (out : Result) {x y : Host out} {id}
    (arc : (y,id)∈ReferenceOwners.adjacency out x) : ReferenceCorridors.pivotBits out y=false :=
  ((ReferenceMarkedForest.selected_row _ _ _ _ _ _).mp arc).2.2

private theorem route_endpoint (out : Result) {root x vs ids radius}
    (path : PaidRoute out root x vs ids radius) :
    (x=root ∧ vs=[root]) ∨ ReferenceCorridors.pivotBits out x=false := by
  cases path with
  | seed => exact .inl ⟨rfl,rfl⟩
  | step prior arc fresh => exact .inr (clear_target out arc)

private def StrictArc (out : Result) (x y : Fin n) : Prop :=
  edge Prod.fst out.selection.marked x y ∧ x∉flags out.selection.marked ∧
    y∉flags out.selection.marked ∧ True ∧ True

private theorem edge_symm {A B : Type*} (key : A → B) (f : Forest A) {x y : B}
    (h : edge key f x y) : edge key f y x := by
  induction f with
  | nil => exact h
  | node a c s ic is =>
    rcases h with first|child|sibling
    · exact .inl first.symm
    · exact .inr (.inl (ic child))
    · exact .inr (.inr (is sibling))

private theorem root_label {A B : Type*} (key : A → B) (f : Forest A) {x : B}
    (atRoot : x∈roots key f) : x∈labels key f := by
  induction f with
  | nil => exact atRoot
  | node a c s ic is =>
    rcases List.mem_cons.mp atRoot with same | next
    · exact List.mem_cons.mpr (.inl same)
    · exact List.mem_cons_of_mem _ (List.mem_append_right _ (is next))

private theorem edge_label {A B : Type*} (key : A → B) (f : Forest A) {x y : B}
    (adj : edge key f x y) : x∈labels key f := by
  induction f with
  | nil => exact adj.elim
  | node a c s ic is =>
    rcases adj with (⟨same,_⟩|⟨_,neighbor⟩)|child|sibling
    · exact List.mem_cons.mpr (.inl same)
    · exact List.mem_cons_of_mem _ (List.mem_append_left _ (root_label key c neighbor))
    · exact List.mem_cons_of_mem _ (List.mem_append_left _ (ic child))
    · exact List.mem_cons_of_mem _ (List.mem_append_right _ (is sibling))

private theorem joins_branch (out : Result) {root x vs ids radius}
    (path : PaidRoute out root x vs ids radius) (y : Host out) (on : y∈vs) (nonroot : y≠root) :
    ReflTransGen (StrictArc out) (HostReference.site out.reference.index x) (HostReference.site out.reference.index y) := by
  induction path with
  | seed => exact (nonroot (List.mem_singleton.mp on)).elim
  | @step a b history chain cap i prior arc fresh ih =>
    rcases List.mem_cons.mp on with rfl | earlier
    · exact .refl
    · rcases route_endpoint out prior with ⟨same,stores⟩ | aclear
      · rw [stores] at earlier
        exact (nonroot (List.mem_singleton.mp earlier)).elim
      · have first : StrictArc out (HostReference.site out.reference.index b) (HostReference.site out.reference.index a) :=
          ⟨edge_symm _ _ (adj_shape out arc),clear_site out _ (clear_target out arc),
            clear_site out _ aclear,trivial,trivial⟩
        exact (ReflTransGen.single first).trans (ih earlier)

private theorem root_stored (out : Result) {root x vs ids radius}
    (path : PaidRoute out root x vs ids radius) : root∈vs := by
  induction path with
  | seed => exact List.mem_cons_self
  | step _ _ _ ih => exact List.mem_cons_of_mem _ ih

private theorem route_unique (out : Result) {root x vs ids radius}
    (path : PaidRoute out root x vs ids radius) : vs.Nodup := by
  induction path with
  | seed => simp
  | step prior arc fresh ih => exact List.nodup_cons.mpr ⟨fresh,ih⟩

private theorem route_length (out : Result) {root x vs ids radius}
    (path : PaidRoute out root x vs ids radius) :
    (vs.filter (fun x => decide (x≠root))).length=ids.length := by
  induction path with
  | seed => simp
  | @step a b history chain cap i prior arc fresh ih =>
    have notRoot : b≠root := fun eq => fresh (eq.symm ▸ root_stored out prior)
    simp only [List.filter_cons,decide_eq_true notRoot,ite_true,List.length_cons,ih]

/-- Every exact paid owner route has fewer retained darts than the
actual coarse branch threshold. -/
theorem route_cap (out : Result) (positive : ∀ i,0<(es i).cost) {root x vs ids radius}
    (path : PaidRoute out root x vs ids radius) : ids.length<ReferencePivots.cap n := by
  cases path with
  | seed => exact Nat.pow_pos (Accounting.bits_pos _)
  | @step a b history chain radius i prior arc fresh =>
    let path := PaidRoute.step prior arc fresh
    let site := HostReference.site out.reference.index
    let branch := out.selection.marked
    have small := deleted_small out positive
    have unique : (labels Prod.fst branch).Nodup := by
      rw [show labels Prod.fst branch = _ from marked_labels out]
      exact (ReferenceCorridors.shape_nodup out.tree.valid).map (fun _ _ eq => out.reference.index.unique eq)
    have here : site x∈labels Prod.fst branch := by
      have connected := adj_shape out arc
      exact edge_label Prod.fst branch (edge_symm _ _ connected)
    have clear := clear_site out x (clear_target out arc)
    obtain ⟨component,smallSize,holds⟩ := PostorderMarks.component branch small unique (fun _ => True) (site x) here clear
    let sites := ((x::history).filter (fun x => decide (x≠root))).map site
    have nd : sites.Nodup := ((route_unique out path).filter _).map (fun _ _ eq => out.reference.index.unique eq)
    have sub : sites.toFinset⊆component.toFinset := by
      intro x found
      obtain ⟨y,saved,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp found)
      obtain ⟨on,notRoot⟩ := List.mem_filter.mp saved
      exact List.mem_toFinset.mpr (holds _ (joins_branch out path y on (decide_eq_true_eq.mp notRoot)))
    have count := Finset.card_le_card sub
    rw [List.toFinset_card_of_nodup nd] at count
    have eq : sites.length=(i::chain).length := by
      dsimp only [sites]
      rw [List.length_map]
      exact route_length out path
    exact ((eq ▸ count).trans (List.toFinset_card_le _)).trans_lt smallSize

/-- Actual native owner records respect the weighted postorder threshold.
The exact paid length is bounded by the cap times the stored bottleneck. -/
theorem recovered_bounds (out : Result) (positive : ∀ i,0<(es i).cost) {x : Host out}
    {item : ReferenceOwners.Item out} (found : (ReferenceOwners.recover out).get x=some item) :
    item.record.depth<ReferencePivots.cap n ∧
      item.arm.length≤(ReferencePivots.cap n:ℝ≥0)*item.radius := by
  obtain ⟨vs,ids,route,depth,_⟩ := ReferenceOwners.recovered_paid_route_exact out found
  have short := route_cap out positive route
  rw [depth] at short
  exact ⟨short,item.length_bound.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast short.le) zero_le)⟩

end UndirectedSSSP.ReferenceOwnerDepth
