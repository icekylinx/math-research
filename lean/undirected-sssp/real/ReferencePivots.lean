import ReferenceMarkedForest
import AutomaticMarkedMST
import GlobalCost

/-! Root the actual two-stage hard-site MST and count the registered basic
roles and soft stems at their hard hosts. References and physical sites keep
their separate numbering. The weighted postorder pass sees only hard sites. -/

noncomputable section

namespace UndirectedSSSP.ReferencePivots

open scoped NNReal BigOperators
open TreeMarks (Forest countMarks)
open MSTTreeBuilder (Named Good Rooted)
open TruncatedPrim (Connected Walk)
open GlobalCost (sealHosts seal_mass branch totalMass)

variable {n m k : Nat} {s : Fin n} {es : OriginalMarks.Original n m}
  {p : OriginalMarks.Prepared es s k}

local notation "Geometry" => HardeningPipeline.Geometry es p

/-- The hard role has no separate stem. Every soft customer has one stem
in addition to the roles enumerated by the native registration. -/
def customerMass (hard : Bool) : Nat :=
  (NativeRoles.available hard).length + if hard then 0 else 1

theorem customer_mass_le (hard : Bool) : customerMass hard ≤ 8 := by
  cases hard <;> decide

private def addMass {b : Nat} (data : NativeRoles.Table n b) (mass : Vector Nat n)
    (v : Fin n) : Vector Nat n :=
  let row := data.get v
  mass.set row.host.val (mass.get row.host+customerMass row.hard) row.host.isLt

/-- A single table pass adds each customer's full contribution to its
cached hard host. There is one table slot per original site. -/
def hostMass {b : Nat} (data : NativeRoles.Table n b) : Vector Nat n :=
  (List.finRange n).foldl (addMass data) (Vector.replicate n 0)

private theorem add_at {b : Nat} (data : NativeRoles.Table n b) (mass : Vector Nat n)
    (v h : Fin n) :
    (addMass data mass v).get h =
      mass.get h + if (data.get v).host=h then customerMass (data.get v).hard else 0 := by
  by_cases eq : (data.get v).host=h
  · simp only [addMass,eq,ite_true]
    exact Vector.getElem_set_self _
  · simp only [addMass,eq,ite_false,Nat.add_zero]
    exact Vector.getElem_set_ne _ _ (fun h => eq (Fin.ext h))

private theorem accumulated {b : Nat} (data : NativeRoles.Table n b) (sites : List (Fin n))
    (mass : Vector Nat n) (h : Fin n) :
    (sites.foldl (addMass data) mass).get h = mass.get h +
      (sites.map (fun v => if (data.get v).host=h then customerMass (data.get v).hard else 0)).sum := by
  induction sites generalizing mass with
  | nil => simp
  | cons v rest ih =>
    simp only [List.foldl_cons,ih,add_at,List.map_cons,List.sum_cons]
    omega

theorem host_mass_at {b : Nat} (data : NativeRoles.Table n b) (h : Fin n) :
    (hostMass data).get h =
      ∑ v : Fin n, if (data.get v).host=h then customerMass (data.get v).hard else 0 := by
  rw [hostMass, accumulated, show (Vector.replicate n 0).get h=0 from Vector.getElem_replicate h.isLt,
    Nat.zero_add,←List.sum_toFinset _ (List.nodup_finRange _),List.toFinset_finRange]

theorem host_mass_total {b : Nat} (data : NativeRoles.Table n b) :
    (∑ h : Fin n, (hostMass data).get h) = ∑ v : Fin n, customerMass (data.get v).hard := by
  simp only [host_mass_at]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v _
  rw [Finset.sum_eq_single (data.get v).host]
  · simp
  · intro h _ different
    simp [Ne.symm different]
  · simp

theorem host_mass_bound {b : Nat} (data : NativeRoles.Table n b) :
    (∑ h : Fin n, (hostMass data).get h) ≤ 8*n := by
  rw [host_mass_total]
  calc
    _ ≤ ∑ _ : Fin n, 8 := Finset.sum_le_sum (fun v _ => customer_mass_le (data.get v).hard)
    _ = _ := by simp [Nat.mul_comm]

theorem mass_only_hard (g : Geometry) (h : Fin n) (soft : g.stage.hard.get h=false) :
    (hostMass (NativeRoles.table g)).get h=0 := by
  rw [host_mass_at]
  apply Finset.sum_eq_zero
  intro v _
  have distinct : ((NativeRoles.table g).get v).host≠h := by
    intro same
    have hard := (NativeRoles.host_sound g v).1
    rw [same,soft] at hard
    contradiction
  simp [distinct]

private theorem vertex_mem (t : Named n m) (x : Fin n) :
    x∈AutomaticMarkedMST.vertices t ↔ x∈t.sites := by
  induction t <;> simp_all [AutomaticMarkedMST.vertices,Named.sites]

private theorem vertex_unique {W : Type*} {graph : TruncatedPrim.Graph n m W} {ids : List (Fin m)}
    {t : Named n m} (good : Good graph ids t) : (AutomaticMarkedMST.vertices t).Nodup := by
  induction good with
  | vertex v => simp [AutomaticMarkedMST.vertices]
  | join _ _ d _ _ _ dis il ir =>
    apply List.pairwise_append.mpr
    refine ⟨il,ir,?_⟩
    intro x xin y yin eq
    subst y
    exact Finset.disjoint_left.mp dis ((vertex_mem _ _).mp xin) ((vertex_mem _ _).mp yin)

private theorem shape_counts (t : Named n m) (c s : Forest (Fin n)) (x : Fin n) :
    (PostorderMarks.labels id (AutomaticMarkedMST.shape t c s)).count x =
      (AutomaticMarkedMST.vertices t).count x + (PostorderMarks.labels id c).count x +
        (PostorderMarks.labels id s).count x := by
  induction t generalizing c s with
  | vertex v => simp [AutomaticMarkedMST.shape,PostorderMarks.labels,AutomaticMarkedMST.vertices,List.count_cons]; omega
  | join l d r il ir =>
    simp only [AutomaticMarkedMST.shape,AutomaticMarkedMST.vertices,il,ir,PostorderMarks.labels,
      List.count_nil,List.count_append]
    omega

private theorem shape_unique {W : Type*} {graph : TruncatedPrim.Graph n m W} {ids : List (Fin m)}
    {t : Named n m} (good : Good graph ids t) :
    (PostorderMarks.labels id (AutomaticMarkedMST.shape t .nil .nil)).Nodup := by
  apply List.nodup_iff_count_le_one.mpr
  intro x
  simpa only [shape_counts,PostorderMarks.labels,List.count_nil,Nat.add_zero] using
    List.nodup_iff_count_le_one.mp (vertex_unique good) x

private theorem total_mass_labels {A : Type*} (weight : A → Nat) (f : Forest A) :
    totalMass weight f = ((PostorderMarks.labels id f).map weight).sum := by
  induction f with
  | nil => rfl
  | node a c s ic is =>
    simp [totalMass,PostorderMarks.labels,ic,is,Nat.add_assoc]

/-- The DFS uses the exact selected union, read from the existing result of
both handled runs. It certifies one occurrence of every actual reference host. -/
def rooted {edges : ReferenceMarkedForest.Edges n m} {marked : Fin n → Bool} {source : Fin n}
    (first : ReferenceMarkedForest.FirstForest edges marked source)
    (connected : Connected (ReferenceMarkedForest.graph edges)) :=
  let graph := ReferenceMarkedForest.graph edges
  MSTTreeBuilder.rooted graph (TruncatedPrim.rows graph) (ReferenceMarkedForest.unionIds first connected) source
    (ReferenceMarkedForest.union_spans first connected source)

abbrev cap (n : Nat) := (Accounting.bits (n+2))^64

/-- Replace dense hard indices by their physical site IDs after rooting.
The scale is still computed from the original number of sites. -/
def physicalShape {g : Geometry} (index : HostReference.Layout g) {R : Nat}
    (t : Named index.size R) : Forest (Fin n) :=
  (AutomaticMarkedMST.shape t .nil .nil).map (HostReference.site index)

private theorem physical_labels {g : Geometry} (index : HostReference.Layout g) {R : Nat}
    (t : Named index.size R) :
    PostorderMarks.labels id (physicalShape index t)=
      (PostorderMarks.labels id (AutomaticMarkedMST.shape t .nil .nil)).map (HostReference.site index) := by
  rw [physicalShape,PostorderMarks.labels_map]
  induction AutomaticMarkedMST.shape t .nil .nil with
  | nil => rfl
  | node a c s ic is =>
    simp only [PostorderMarks.labels,List.map_cons,List.map_append,ic,is,Function.comp_apply,id_eq]

theorem shape_mass_bound {g : Geometry} (index : HostReference.Layout g) {R : Nat} {W : Type*}
    {graph : TruncatedPrim.Graph index.size R W} {ids : List (Fin R)}
    {t : Named index.size R} (good : Good graph ids t) :
    totalMass (hostMass (NativeRoles.table g)).get (physicalShape index t) ≤ 8*n := by
  let weight := (hostMass (NativeRoles.table g)).get
  let labels := PostorderMarks.labels id (physicalShape index t)
  have mapped : labels=(PostorderMarks.labels id (AutomaticMarkedMST.shape t .nil .nil)).map
      (HostReference.site index) := physical_labels index t
  have unique : labels.Nodup := by
    rw [mapped]
    exact (shape_unique good).map (fun _ _ same => index.unique same)
  rw [total_mass_labels]
  change (labels.map weight).sum≤_
  rw [←List.sum_toFinset weight unique]
  exact (Finset.sum_le_sum_of_subset (Finset.subset_univ labels.toFinset)).trans (host_mass_bound _)

/-- The exposed mass excludes the subtrees below any marked root of this
forest. A small component includes its root and the exposed child subtrees. -/
def exposedMass {A : Type*} (weight : A → Nat) : Forest (A × Bool) → Nat
  | .nil => 0
  | .node (_,true) _ s => exposedMass weight s
  | .node (a,false) c s => weight a + exposedMass weight c + exposedMass weight s

def SmallMass {A : Type*} (weight : A → Nat) (limit : Nat) : Forest (A × Bool) → Prop
  | .nil => True
  | .node (a,b) c s =>
    (b=false → weight a+exposedMass weight c<limit) ∧ SmallMass weight limit c ∧ SmallMass weight limit s

theorem seal_small {A : Type*} (weight : A → Nat) (limit : Nat) (f : Forest A) :
    exposedMass weight (sealHosts weight limit f).1=(sealHosts weight limit f).2 ∧
      SmallMass weight limit (sealHosts weight limit f).1 := by
  induction f with
  | nil => simp [sealHosts,exposedMass,SmallMass]
  | node a c s hc hs =>
    generalize ec : sealHosts weight limit c=pc at hc ⊢
    generalize es : sealHosts weight limit s=ps at hs ⊢
    rcases pc with ⟨cs,inc⟩
    rcases ps with ⟨ss,adj⟩
    rcases hc with ⟨hc,sc⟩
    rcases hs with ⟨hs,ssmall⟩
    simp only [sealHosts,ec,es] at *
    split <;> rename_i cmp
    · simp [exposedMass,SmallMass,hs,sc,ssmall]
    · simp [exposedMass,SmallMass,hc,hs,sc,ssmall,Nat.lt_of_not_ge cmp]

theorem branch_small {A : Type*} (weight : A → Nat) (limit : Nat) (f : Forest (A × Bool))
    (small : SmallMass weight limit f) :
    SmallMass weight limit (branch f).1 ∧ exposedMass weight (branch f).1≤exposedMass weight f := by
  induction f with
  | nil => simp [branch,SmallMass,exposedMass]
  | node a c s hc hs =>
    rcases a with ⟨a,b⟩
    rcases small with ⟨bound,sc,ss⟩
    obtain ⟨cb,ce⟩ := hc sc
    obtain ⟨sb,se⟩ := hs ss
    generalize ec : branch c=pc at cb ce ⊢
    generalize es : branch s=ps at sb se ⊢
    rcases pc with ⟨cs,active⟩
    rcases ps with ⟨ss,neighbors⟩
    change exposedMass weight cs≤exposedMass weight c at ce
    change exposedMass weight ss≤exposedMass weight s at se
    cases b with
    | false =>
      have prev : weight a+exposedMass weight c<limit := bound rfl
      simp only [branch,ec,es,Bool.false_or,decide_eq_true_eq]
      split
      · refine ⟨⟨by simp,cb,sb⟩,?_⟩
        change exposedMass weight ss≤weight a+exposedMass weight c+exposedMass weight s
        omega
      · refine ⟨⟨fun _ => ?_,cb,sb⟩,?_⟩
        · omega
        · change weight a+exposedMass weight cs+exposedMass weight ss≤
            weight a+exposedMass weight c+exposedMass weight s
          omega
    | true =>
      simpa [branch,ec,es,SmallMass,cb,sb,exposedMass] using se

private def emit {A : Type*} : Forest (A × Bool) → List A → List A
  | .nil, acc => acc
  | .node (a,b) c s, acc =>
    let rest := emit c (emit s acc)
    if b then a::rest else rest

private theorem emit_spec {A : Type*} (f : Forest (A × Bool)) (acc : List A) :
    emit f acc=PostorderMarks.flags f++acc := by
  induction f generalizing acc with
  | nil => rfl
  | node a c s ic is =>
    rcases a with ⟨a,b⟩
    cases b <;> simp [emit,PostorderMarks.flags,ic,is,List.append_assoc]

/-- Direct addressing adds the source and removes any repeated source flag.
The accumulator enumeration traverses each forest vertex once. -/
def nodes (sealed : Forest (Fin n × Bool)) (source : Fin n) : List (Fin n) :=
  let marked := MSTTreeBuilder.flagIds n (emit sealed [source])
  (List.finRange n).filter marked.get

theorem node_mem (sealed : Forest (Fin n × Bool)) (source v : Fin n) :
    v∈nodes sealed source ↔ v=source ∨ v∈PostorderMarks.flags sealed := by
  simp only [nodes,List.mem_filter,List.mem_finRange,true_and]
  change (MSTTreeBuilder.flagIds n (emit sealed [source]))[v.val]'v.isLt=true ↔ _
  rw [MSTTreeBuilder.flagged,emit_spec]
  simp [or_comm]

theorem nodes_nodup (sealed : Forest (Fin n × Bool)) (source : Fin n) :
    (nodes sealed source).Nodup := (List.nodup_finRange n).filter _

/-- The actual rooted shape, mass distribution and marked subset are retained
for the subsequent corridor pass. -/
structure Selection (n : Nat) where
  shape : Forest (Fin n)
  mass : Vector Nat n
  marked : Forest (Fin n × Bool)
  pivots : List (Fin n)

def select (weight : Vector Nat n) (shape : Forest (Fin n)) (source : Fin n) : Selection n :=
  let sealed := (sealHosts weight.get (cap n) shape).1
  let marked := (branch sealed).1
  ⟨shape,weight,marked,nodes marked source⟩

theorem selected_bound (weight : Vector Nat n) (shape : Forest (Fin n)) (source : Fin n)
    (mass : totalMass weight.get shape≤8*n) :
    (select weight shape source).pivots.length≤17*(1+n/cap n) := by
  let marked := (branch (sealHosts weight.get (cap n) shape).1).1
  have short : (nodes marked source).toFinset=GlobalCost.coarsePivots weight.get shape source := by
    ext v
    change v∈(nodes marked source).toFinset ↔ v∈insert source (PostorderMarks.flags marked).toFinset
    simpa only [List.mem_toFinset,Finset.mem_insert] using node_mem marked source v
  change (nodes marked source).length≤_
  rw [←List.toFinset_card_of_nodup (nodes_nodup marked source),short]
  exact GlobalCost.coarse_pivots_bound weight.get shape source 8 mass

theorem selected_small (weight : Vector Nat n) (shape : Forest (Fin n)) (source : Fin n) :
    SmallMass weight.get (cap n) (select weight shape source).marked :=
  (branch_small weight.get (cap n) _ (seal_small weight.get (cap n) shape).2).1

theorem selected_source (weight : Vector Nat n) (shape : Forest (Fin n)) (source : Fin n) :
    source∈(select weight shape source).pivots :=
  (node_mem _ _ _).mpr (.inl rfl)

private theorem seal_labels {A : Type*} (weight : A → Nat) (limit : Nat) (f : Forest A) :
    PostorderMarks.labels Prod.fst (sealHosts weight limit f).1=PostorderMarks.labels id f := by
  induction f with
  | nil => rfl
  | node a c s hc hs =>
    generalize ec : sealHosts weight limit c=pc at hc ⊢
    generalize es : sealHosts weight limit s=ps at hs ⊢
    rcases pc with ⟨cs,inc⟩
    rcases ps with ⟨ss,adj⟩
    simp only [sealHosts,ec,es]
    split <;> simp only [PostorderMarks.labels,hc,hs,id_eq]

private theorem branch_labels {A : Type*} (f : Forest (A × Bool)) :
    PostorderMarks.labels Prod.fst (branch f).1=PostorderMarks.labels Prod.fst f := by
  induction f with
  | nil => rfl
  | node a c s hc hs =>
    rcases a with ⟨a,bit⟩
    generalize ec : branch c=pc at hc ⊢
    generalize es : branch s=ps at hs ⊢
    rcases pc with ⟨cs,active⟩
    rcases ps with ⟨ss,neighbors⟩
    simp only [branch,ec,es]
    split <;> simp only [PostorderMarks.labels,hc,hs]

private theorem flag_label {A : Type*} (f : Forest (A × Bool)) {v : A}
    (found : v∈PostorderMarks.flags f) : v∈PostorderMarks.labels Prod.fst f := by
  induction f with
  | nil => simp [PostorderMarks.flags] at found
  | node a c s hc hs =>
    rcases a with ⟨a,b⟩
    simp only [PostorderMarks.flags,List.mem_append] at found
    rcases found with (here | child) | sibling
    · cases b <;> simp_all [PostorderMarks.labels]
    · exact List.mem_cons_of_mem _ (List.mem_append.mpr (.inl (hc child)))
    · exact List.mem_cons_of_mem _ (List.mem_append.mpr (.inr (hs sibling)))

theorem selected_labels (weight : Vector Nat n) (shape : Forest (Fin n)) (source : Fin n) {v : Fin n}
    (found : v∈(select weight shape source).pivots) :
    v=source ∨ v∈PostorderMarks.labels id shape := by
  obtain same | marked := (node_mem _ _ _).mp found
  · exact .inl same
  · right
    have label := flag_label _ marked
    change v∈PostorderMarks.labels Prod.fst (branch (sealHosts weight.get (cap n) shape).1).1 at label
    rwa [branch_labels,seal_labels] at label


open ReferenceMarkedForest (oldMarks oldSource)

structure Result (g : Geometry)
    (included : ∀ x, OriginalMarks.selected p x=true → g.stage.hard.get x=true) where
  reference : HostReference.Reference g
  first : ReferenceMarkedForest.FirstForest (HostReferencePairs.reduce reference.edges)
    (oldMarks reference) (oldSource reference included)
  connected : Connected (ReferenceMarkedForest.graph (HostReferencePairs.reduce reference.edges))
  tree : Rooted (ReferenceMarkedForest.graph (HostReferencePairs.reduce reference.edges))
    (ReferenceMarkedForest.unionIds first connected) (oldSource reference included)
  selection : Selection n
  selection_exact : selection=select (hostMass (NativeRoles.table g))
    (physicalShape reference.index tree.tree) s

/-- End-to-end construction of the actual coarse pivot population. The
stored reference and its retained original row identities feed the rooted
MST, and the physical roles feed only the weighted sealing pass. -/
def compile (g : Geometry) (factor : ℝ≥0) (positive : ∀ i, 0<(es i).cost)
    (included : ∀ x, OriginalMarks.selected p x=true → g.stage.hard.get x=true)
    (originalConnected : Connected (TruncatedPrim.tagged es)) : Result g included :=
  let out := HostReference.compile g factor included
  let edges := HostReferencePairs.reduce out.edges
  let conn := HostReferencePairs.reference_connected g factor positive included originalConnected
  let first := ReferenceMarkedForest.buildFirst edges (oldMarks out) (oldSource out included)
    (ReferenceMarkedForest.source_marked out included) conn
  let tree := rooted first conn
  let mass := hostMass (NativeRoles.table g)
  ⟨out,first,conn,tree,select mass (physicalShape out.index tree.tree) s,rfl⟩

theorem Result.pivot_bound {g : Geometry} {included} (out : Result g included) :
    out.selection.pivots.length≤17*(1+n/cap n) := by
  rw [out.selection_exact]
  exact selected_bound _ _ _ (shape_mass_bound out.reference.index out.tree.valid)

theorem Result.branch_bound {g : Geometry} {included} (out : Result g included) :
    SmallMass out.selection.mass.get (cap n) out.selection.marked := by
  rw [out.selection_exact]
  exact selected_small _ _ _

theorem Result.hard_pivot {g : Geometry} {included} (out : Result g included) {v : Fin n}
    (found : v∈out.selection.pivots) : g.stage.hard.get v=true := by
  rw [out.selection_exact] at found
  obtain same | label := selected_labels _ _ _ found
  · exact same ▸ included s p.pick.source
  · rw [physical_labels] at label
    obtain ⟨h,_,rfl⟩ := List.mem_map.mp label
    exact HostReference.site_hard out.reference.index h

theorem Result.source_pivot {g : Geometry} {included} (out : Result g included) :
    s∈out.selection.pivots := by
  rw [out.selection_exact]
  exact selected_source _ _ _

/-- The actual cached old-host arm has its certified original price in both
directions. Any walk from this host to any old mark pays at least that price. -/
theorem old_arm {g : Geometry} (index : HostReference.Layout g) (h : HostReference.Vertex index) :
    let site := HostReference.site index h
    let old := HostReference.oldTarget (HostReference.oldHosts g) site
    let price := g.stage.old.label site
    let original := OriginalRows.graph (HardeningPipeline.edges es)
    OriginalMarks.selected p old=true ∧
      OriginalOutput.OriginalWalk original site old price ∧
      OriginalOutput.OriginalWalk original old site price ∧
      ∀ x w, OriginalMarks.selected p x=true → Hardening.Walk (OriginalMarks.Arc es) site x w → price≤w := by
  let site := HostReference.site index h
  have found := HostReference.old_target_exact g (HostReference.oldHosts g) rfl site
  refine ⟨found.1,found.2,HostReference.reverse_walk found.2,?_⟩
  intro x w mark walk
  exact (g.stage.old.exact site).2 x w mark walk

end UndirectedSSSP.ReferencePivots
