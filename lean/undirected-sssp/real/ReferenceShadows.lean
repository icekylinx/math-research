import ReferenceOwners
import GateSweep

noncomputable section

/-! Propagate attained gate and corridor-endpoint demands up an indexed
owner forest, retaining the actual edge certificate on each shadow link. -/

namespace UndirectedSSSP.ReferenceShadows

open scoped NNReal
open Bottleneck (Path)
open TruncatedPrim (Dart tail head)

variable {n e : Nat}

/-- Parent darts are read directly by child address. The order is the reverse
of the actual discovery order. -/
structure ParentIndex (n e : Nat) where
  parents : Vector (Option (Fin n × Fin e)) n
  order : List (Fin n)
  unique : order.Nodup
  source : ∀ x, (parents.get x).isSome = true → x ∈ order
  separate : ∀ x id, parents.get x ≠ some (x,id)
  ordered : order.Pairwise (fun x y => ∀ id, parents.get y ≠ some (x,id))

def ParentIndex.up (table : ParentIndex n e) (x : Fin n) : List (Fin n) :=
  ((table.parents.get x).map Prod.fst).toList

theorem ParentIndex.up_iff (table : ParentIndex n e) (x y : Fin n) :
    y ∈ table.up x ↔ ∃ id, table.parents.get x = some (y,id) := by
  unfold ParentIndex.up
  cases hp : table.parents.get x with
  | none => simp
  | some pair => rcases pair with ⟨p,i⟩; simp [eq_comm]

abbrev Descends (table : ParentIndex n e) (u v : Fin n) := GateSweep.reaches table.up u v

private theorem reaches_consume {D : Type*} [LinearOrder D] (table : ParentIndex n e)
    (a : Vector D n) {x y : Fin n} (step : y ∈ table.up x) :
    (GateSweep.run table.up a table.order).get y ≤
      (GateSweep.run table.up a table.order).get x := by
  obtain ⟨id,parent⟩ := (table.up_iff x y).mp step
  obtain ⟨pre,post,eq⟩ := List.append_of_mem (table.source x (by simp [parent]))
  let before := GateSweep.run table.up a pre
  have right := (List.pairwise_cons.mp (List.pairwise_append.mp (eq ▸ table.ordered)).2.1).1
  have station : (GateSweep.run table.up before (x::post)).get x = before.get x := by
    apply GateSweep.untouched
    intro z member arc
    obtain ⟨i,edge⟩ := (table.up_iff z x).mp arc
    rcases List.mem_cons.mp member with same | later
    · subst z
      exact table.separate x i edge
    · exact right _ later i edge
  rw [eq, GateSweep.run_append]
  change (GateSweep.run table.up before (x::post)).get y ≤ (GateSweep.run table.up before (x::post)).get x
  rw [station, GateSweep.run]
  apply (GateSweep.decreases _ _ _ _).trans
  rw [GateSweep.scatter_spec, ite_eq_left step]
  exact min_le_left _ _

private theorem reaches_least {D : Type*} [LinearOrder D] (table : ParentIndex n e)
    (a : Vector D n) {u x : Fin n} (path : Descends table u x) :
    (GateSweep.run table.up a table.order).get x ≤ a.get u := by
  have monotone {v w : Fin n} (walk : Descends table v w) :
      (GateSweep.run table.up a table.order).get w ≤ (GateSweep.run table.up a table.order).get v := by
    induction walk with
    | nil => rfl
    | cons step _ ih => exact ih.trans (reaches_consume table a step)
  exact (monotone path).trans (GateSweep.decreases _ _ _ _)

structure Demand (n : Nat) where
  anchor : Fin n
  price : ℝ≥0
  id : Nat

abbrev Stamp := NNReal ×ₗ Nat

def Demand.stamp (d : Demand n) : Stamp := toLex (d.price,d.id)

def seedOne (d : Demand n) (a : Vector (WithTop Stamp) n) : Vector (WithTop Stamp) n :=
  GateSweep.write a d.anchor d.stamp

/-- Minimize in price and then in the attained integer source ID. Infinity
represents a vertex without a finite demand. -/
def seeds (ds : List (Demand n)) : Vector (WithTop Stamp) n :=
  ds.foldr seedOne (Vector.replicate n ⊤)

private theorem seeds_origin (ds : List (Demand n)) (x : Fin n) :
    (seeds ds).get x = ⊤ ∨ ∃ d ∈ ds, d.anchor = x ∧ (seeds ds).get x = d.stamp := by
  induction ds with
  | nil => exact Or.inl (Vector.getElem_replicate x.isLt)
  | cons d ds ih =>
    change (seedOne d (seeds ds)).get x = ⊤ ∨ _
    unfold seedOne
    rw [GateSweep.read_write]
    by_cases eq : d.anchor = x
    · by_cases wins : (d.stamp : WithTop Stamp) ≤ (seeds ds).get x
      · right
        refine ⟨d,List.mem_cons_self,eq,?_⟩
        change (seedOne d (seeds ds)).get x = _
        simp [seedOne,GateSweep.read_write,eq,min_eq_left wins]
      · have same : (seedOne d (seeds ds)).get x = (seeds ds).get x := by
          simp [seedOne,GateSweep.read_write,eq,min_eq_right (le_of_not_ge wins)]
        rcases ih with no | ⟨origin,h,originAt,hit⟩
        · exact Or.inl (by simpa [eq,min_eq_right (le_of_not_ge wins)] using no)
        · exact Or.inr ⟨origin,List.mem_cons_of_mem _ h,originAt,same.trans hit⟩
    · have same : (seedOne d (seeds ds)).get x = (seeds ds).get x := by
        simp [seedOne,GateSweep.read_write,eq]
      rcases ih with no | ⟨origin,h,originAt,hit⟩
      · exact Or.inl (by simpa [eq] using no)
      · exact Or.inr ⟨origin,List.mem_cons_of_mem _ h,originAt,same.trans hit⟩

private theorem seeds_below (ds : List (Demand n)) {d : Demand n} (has : d ∈ ds) :
    (seeds ds).get d.anchor ≤ (d.stamp : WithTop Stamp) := by
  induction ds with
  | nil => cases has
  | cons p rest ih =>
    change (seedOne p (seeds rest)).get d.anchor ≤ _
    rw [seedOne,GateSweep.read_write]
    rcases List.mem_cons.mp has with rfl | later
    · simp
    · split
      · rename_i same
        rw [same]
        exact (min_le_right _ _).trans (ih later)
      · exact ih later

def sweep (table : ParentIndex n e) (ds : List (Demand n)) : Vector (WithTop Stamp) n :=
  GateSweep.run table.up (seeds ds) table.order

/-- A finite inherited value is the exact stamp of a real descendant demand.
Its price and tie-breaking ID are never synthesized by the sweep. -/
theorem sweep_origin (table : ParentIndex n e) (ds : List (Demand n)) {x : Fin n} {b : Stamp}
    (found : (sweep table ds).get x = (b : WithTop Stamp)) :
    ∃ d ∈ ds, Descends table d.anchor x ∧ d.stamp = b := by
  obtain ⟨u,path,got⟩ := GateSweep.attained table.up (seeds ds) table.order x
  have exactSeed : (seeds ds).get u = (b : WithTop Stamp) := got.symm.trans found
  rcases seeds_origin ds u with empty | ⟨d, inList, atU, eq⟩
  · exact (WithTop.coe_ne_top (exactSeed.symm.trans empty)).elim
  · exact ⟨d,inList,atU.symm ▸ path,WithTop.coe_inj.mp (eq.symm.trans exactSeed)⟩

/-- Every descendant demand bounds the inherited stamp. Together with
`sweep_origin` this gives the exact attained minimum. -/
theorem sweep_least (table : ParentIndex n e) (ds : List (Demand n)) {d : Demand n}
    (has : d ∈ ds) {x : Fin n} (path : Descends table d.anchor x) :
    (sweep table ds).get x ≤ (d.stamp : WithTop Stamp) :=
  (reaches_least table (seeds ds) path).trans (seeds_below ds has)

private theorem finite_below {value : WithTop Stamp} {b : Stamp} (below : value ≤ ↑b) :
    ∃ minimum : Stamp, value = ↑minimum ∧ minimum ≤ b := by
  induction value using WithTop.recTopCoe with
  | top => simp at below
  | coe a => exact ⟨a,rfl,WithTop.coe_le_coe.mp below⟩

private theorem price_monotone {a b : Stamp} (ordered : a ≤ b) : (ofLex a).1 ≤ (ofLex b).1 := by
  have h := Prod.Lex.toLex_le_toLex.mp ordered
  rcases h with lower | equal
  · exact lower.le
  · exact equal.1.le

/-- Applies both to strict thresholds and inclusive thresholds: a propagated
finite value is accepted exactly when some actual descendant demand is. -/
theorem sweep_admits (table : ParentIndex n e) (ds : List (Demand n)) (x : Fin n)
    (admit : ℝ≥0 → Prop) (downward : ∀ {a b}, a ≤ b → admit b → admit a) :
    (∃ b : Stamp, (sweep table ds).get x = (b : WithTop Stamp) ∧ admit (ofLex b).1) ↔
      ∃ d ∈ ds, Descends table d.anchor x ∧ admit d.price := by
  constructor
  · rintro ⟨b,found,inside⟩
    obtain ⟨d,seen,descendant,rfl⟩ := sweep_origin table ds found
    exact ⟨d,seen,descendant,inside⟩
  · rintro ⟨d,seen,descendant,inside⟩
    obtain ⟨b,equal,paid⟩ := finite_below (sweep_least table ds seen descendant)
    exact ⟨b,equal,downward (price_monotone paid) inside⟩

structure TreeLink (n e : Nat) where
  child : Fin n
  parent : Fin n
  edge : Fin e
  stamp : Stamp

def finiteStamp (value : WithTop Stamp) : Option Stamp :=
  WithTop.recTopCoe none some value

private theorem finiteStamp_iff {value : WithTop Stamp} {b : Stamp} :
    finiteStamp value = some b ↔ value = (b : WithTop Stamp) := by
  induction value using WithTop.recTopCoe <;> simp [finiteStamp]

def treeAt (table : ParentIndex n e) (values : Vector (WithTop Stamp) n) (x : Fin n) :
    Option (TreeLink n e) := do
  let (parent, edge) ← table.parents.get x
  let stamp ← finiteStamp (values.get x)
  pure ⟨x,parent,edge,stamp⟩

/-- Every used non-root vertex keeps its actual parent incidence. A missing
demand creates no owner-tree link. -/
def treeLinks (table : ParentIndex n e) (ds : List (Demand n)) : List (TreeLink n e) :=
  let values := sweep table ds
  table.order.filterMap (treeAt table values)

theorem tree_link_iff (table : ParentIndex n e) (ds : List (Demand n)) (link : TreeLink n e) :
    link ∈ treeLinks table ds ↔
      table.parents.get link.child = some (link.parent,link.edge) ∧
        (sweep table ds).get link.child = (link.stamp : WithTop Stamp) := by
  have row_iff (values : Vector (WithTop Stamp) n) (x : Fin n) :
      treeAt table values x = some link ↔
        x = link.child ∧ table.parents.get x = some (link.parent,link.edge) ∧
          values.get x = (link.stamp : WithTop Stamp) := by
    cases parent : table.parents.get x with
    | none => simp [treeAt,parent]
    | some pair =>
      obtain ⟨p,i⟩ := pair
      cases stamp : finiteStamp (values.get x) with
      | none =>
        have no : values.get x ≠ (link.stamp : WithTop Stamp) := by
          intro eq
          have hit := finiteStamp_iff.mpr eq
          rw [stamp] at hit
          contradiction
        simp [treeAt,parent,stamp,no]
      | some tag =>
        have hit := finiteStamp_iff.mp stamp
        cases link
        simp [treeAt,parent,hit,finiteStamp,TreeLink.mk.injEq,Prod.mk.injEq,and_assoc]
  rw [treeLinks, List.mem_filterMap]
  simp only [row_iff]
  constructor
  · rintro ⟨x,_,rfl,hit,value⟩
    exact ⟨hit,value⟩
  · rintro ⟨parent,demand⟩
    exact ⟨link.child, table.source _ (by simp [parent]),rfl,parent,demand⟩

theorem tree_link_origin (table : ParentIndex n e) (ds : List (Demand n)) {link : TreeLink n e}
    (found : link ∈ treeLinks table ds) :
    table.parents.get link.child = some (link.parent,link.edge) ∧
    ∃ d ∈ ds, Descends table d.anchor link.child ∧ d.stamp = link.stamp :=
  let exactLink := (tree_link_iff table ds link).mp found
  ⟨exactLink.1,sweep_origin table ds exactLink.2⟩

/-- A selected parent edge is available at a downward-closed price cut
precisely when a descendant has an available finite demand. -/
theorem tree_link_admits (table : ParentIndex n e) (ds : List (Demand n))
    {x y : Fin n} {id : Fin e} (edge : table.parents.get x = some (y,id))
    (admit : ℝ≥0 → Prop) (downward : ∀ {a b}, a ≤ b → admit b → admit a) :
    (∃ b : Stamp, (⟨x,y,id,b⟩ : TreeLink n e) ∈ treeLinks table ds ∧ admit (ofLex b).1) ↔
      ∃ d ∈ ds, Descends table d.anchor x ∧ admit d.price := by
  simp only [tree_link_iff,edge,true_and]
  exact sweep_admits table ds x admit downward

theorem tree_links_count (table : ParentIndex n e) (ds : List (Demand n)) :
    (treeLinks table ds).length ≤ n := by
  exact (List.length_filterMap_le _ _).trans (by simpa using table.unique.length_le_card)

private theorem row_length (table : ParentIndex n e) (x : Fin n) :
    (table.up x).length ≤ 1 := by
  unfold ParentIndex.up
  cases table.parents.get x <;> simp

/-- At most one minimum update on an owner dart per discovered vertex. -/
theorem propagation_comparisons (table : ParentIndex n e) :
    GateSweep.comparisons table.up table.order ≤ n := by
  rw [GateSweep.exact_comparisons]
  have linear (xs : List (Fin n)) : (xs.map fun x => (table.up x).length).sum ≤ xs.length := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      exact (Nat.add_le_add (row_length table x) ih).trans (Nat.add_comm _ _).le
  exact (linear table.order).trans (by simpa using table.unique.length_le_card)

/-- A downward owner radius dominates its parent radius and the recorded
incidence. Demands that pay starting radii therefore pay all inherited links. -/
theorem tree_link_paid (table : ParentIndex n e) (ds : List (Demand n)) (radius : Fin n → ℝ≥0)
    (weight : Fin e → ℝ≥0)
    (arms : ∀ x y id, table.parents.get x = some (y,id) → weight id ≤ radius x ∧ radius y ≤ radius x)
    (pays : ∀ d∈ds, radius d.anchor ≤ d.price)
    {link : TreeLink n e} (found : link ∈ treeLinks table ds) :
    weight link.edge ≤ (ofLex link.stamp).1 := by
  have monotone {a b : Fin n} (p : Descends table a b) : radius b ≤ radius a := by
    induction p with
    | nil => rfl
    | @cons x y z step _ ih =>
      obtain ⟨id,here⟩ := (table.up_iff x y).mp step
      exact ih.trans (arms x y id here).2
  obtain ⟨actual, d, member, path, eq⟩ := tree_link_origin table ds found
  rw [← eq]
  exact ((arms _ _ _ actual).1.trans (monotone path)).trans (pays d member)

private def extendRadius (table : ParentIndex n e) (weight : Fin e → ℝ≥0)
    (a : Vector ℝ≥0 n) (x : Fin n) : Vector ℝ≥0 n :=
  match table.parents.get x with
  | none => a
  | some (y,id) => a.set x.val (max (weight id) (a.get y)) x.isLt

private theorem extend_radius_other (table : ParentIndex n e) (weight : Fin e → ℝ≥0)
    (a : Vector ℝ≥0 n) {x y : Fin n} (different : x ≠ y) :
    (extendRadius table weight a x).get y = a.get y := by
  unfold extendRadius
  split
  · rfl
  · exact Vector.getElem_set_ne x.isLt y.isLt (fun h => different (Fin.ext h))

private theorem keep_radius (table : ParentIndex n e) (weight : Fin e → ℝ≥0)
    (a : Vector ℝ≥0 n) (sites : List (Fin n)) (x : Fin n) (away : x ∉ sites) :
    (sites.foldl (extendRadius table weight) a).get x = a.get x := by
  induction sites generalizing a with
  | nil => rfl
  | cons y ys ih =>
    rw [List.foldl_cons, ih _ (fun h => away (List.mem_cons_of_mem _ h))]
    exact extend_radius_other table weight a (fun h => away (List.mem_cons.mpr (.inl h.symm)))

/-- The actual maximum owner-tree edge on the path from the pivot. The
saved reverse parent order makes each vertex's radius one comparison. -/
def ownerRadii (table : ParentIndex n e) (weight : Fin e → ℝ≥0) : Vector ℝ≥0 n :=
  table.order.reverse.foldl (extendRadius table weight) (Vector.replicate n 0)

theorem owner_radius (table : ParentIndex n e) (weight : Fin e → ℝ≥0)
    {x y : Fin n} {id : Fin e} (edge : table.parents.get x = some (y,id)) :
    (ownerRadii table weight).get x = max (weight id) ((ownerRadii table weight).get y) := by
  let order := table.order.reverse
  have occurs : x ∈ order := List.mem_reverse.mpr (table.source _ (by simp [edge]))
  have distinct : x ≠ y := fun h => table.separate x id (h.symm ▸ edge)
  have unique : order.Nodup := List.nodup_reverse.mpr table.unique
  have sorted : order.Pairwise (fun a b => ∀ i, table.parents.get a ≠ some (b,i)) :=
    List.pairwise_reverse.mpr table.ordered
  obtain ⟨before,after,split⟩ := List.append_of_mem occurs
  have noChild : x ∉ after :=
    (List.nodup_cons.mp (List.nodup_append.mp (split ▸ unique)).2.1).1
  have suffix : (x::after).Pairwise (fun a b : Fin n => ∀ i, table.parents.get a ≠ some (b,i)) :=
    (List.pairwise_append.mp (split ▸ sorted)).2.1
  have noParent : y ∉ after := fun h => (List.pairwise_cons.mp suffix).1 y h id edge
  let a := before.foldl (extendRadius table weight) (Vector.replicate n 0)
  change (order.foldl (extendRadius table weight) (Vector.replicate n 0)).get x = _
  have showBoth (z : Fin n) : (ownerRadii table weight).get z =
      (after.foldl (extendRadius table weight) (extendRadius table weight a x)).get z := by
    change (order.foldl (extendRadius table weight) (Vector.replicate n 0)).get z = _
    rw [split,List.foldl_append,List.foldl_cons]
  change (ownerRadii table weight).get x = _
  rw [showBoth x,showBoth y,keep_radius table weight _ after x noChild,
    keep_radius table weight _ after y noParent,extend_radius_other table weight a distinct]
  unfold extendRadius
  rw [edge]
  exact Vector.getElem_set_self x.isLt

structure GateLink (n q : Nat) where
  state : Fin q
  shadow : Fin n
  price : ℝ≥0

def GateLink.demand {q : Nat} (link : GateLink n q) : Demand n :=
  ⟨link.shadow,link.price,link.state.val⟩

/-- Infinity omits the state-to-shadow link. The address of a finite state
is supplied in the same geometric index as the owner tree. -/
def gateLinks {q : Nat} (anchor : Fin q → Fin n) (gate : Fin q → Option ℝ≥0) :
    List (GateLink n q) :=
  (List.finRange q).filterMap (fun i => (gate i).map fun price => ⟨i,anchor i,price⟩)

theorem gate_link_iff {q : Nat} (anchor : Fin q → Fin n) (gate : Fin q → Option ℝ≥0)
    (link : GateLink n q) :
    link ∈ gateLinks anchor gate ↔ link.shadow = anchor link.state ∧ gate link.state = some link.price := by
  simp only [gateLinks, List.mem_filterMap, List.mem_finRange, true_and]
  constructor
  · rintro ⟨i, eq⟩
    cases prob : gate i with
    | none => simp [prob] at eq
    | some v =>
      simp only [prob, Option.map_some, Option.some.injEq] at eq
      cases eq
      exact ⟨rfl,prob⟩
  · rintro ⟨same,atPrice⟩
    refine ⟨link.state,?_⟩
    rw [atPrice, ← same]
    cases link
    rfl

structure CorridorLink (n e : Nat) where
  tail : Fin n
  head : Fin n
  dart : Dart e
  price : ℝ≥0

def CorridorLink.demands (q : Nat) (link : CorridorLink n e) : List (Demand n) :=
  [⟨link.tail,link.price,q + link.dart.1.val⟩,⟨link.head,link.price,q + link.dart.1.val⟩]

open Discovery (Record)

private def storeRecords (records : List (Record (Fin n) (Fin e))) :
    Vector (Option (Record (Fin n) (Fin e))) n :=
  records.foldr (fun row bank => bank.set row.site.val (some row) row.site.isLt)
    (Vector.replicate n none)

private theorem record_read (records : List (Record (Fin n) (Fin e))) (x : Fin n) :
    (storeRecords records).get x = records.find? (fun r => r.site == x) := by
  induction records with
  | nil => exact Vector.getElem_replicate x.isLt
  | cons r rs ih =>
    by_cases atSite : r.site = x
    · have here : (storeRecords (r::rs)).get x = some r := by
        rw [← atSite]
        exact Vector.getElem_set_self r.site.isLt
      simp [here,atSite]
    · have away : (storeRecords (r::rs)).get x = (storeRecords rs).get x :=
        Vector.getElem_set_ne r.site.isLt x.isLt (fun h => atSite (Fin.ext h))
      simp [away,ih,atSite]

private theorem record_hit (records : List (Record (Fin n) (Fin e)))
    (unique : (records.map Record.site).Nodup) (x : Fin n) (r : Record (Fin n) (Fin e)) :
    (storeRecords records).get x = some r ↔ r ∈ records ∧ r.site = x := by
  rw [record_read]
  constructor
  · intro hit
    exact ⟨List.mem_of_find?_eq_some hit,beq_iff_eq.mp (List.find?_some (p := fun row : Record (Fin n) (Fin e) => row.site == x) hit)⟩
  · rintro ⟨used,rfl⟩
    have foundSome : (records.find? (fun row => row.site == r.site)).isSome :=
      List.find?_isSome.mpr ⟨r,used,by simp⟩
    cases hit : records.find? (fun row : Record (Fin n) (Fin e) => row.site == r.site) with
    | none => simp [hit] at foundSome
    | some found =>
      have same := beq_iff_eq.mp (List.find?_some (p := fun row : Record (Fin n) (Fin e) => row.site == r.site) hit)
      rw [List.inj_on_of_nodup_map unique (List.mem_of_find?_eq_some hit) used same]

/-- Reuse parent-before-child discovery without a comparison sort. A record
is indexed once and the same trace traversed in reverse. -/
def fromRecords (rs : List (Record (Fin n) (Fin e))) (unique : (rs.map Record.site).Nodup)
    (self : ∀ r ∈ rs, ∀ id, r.parent ≠ some (r.site,id))
    (forward : rs.Pairwise (fun x y => ∀ id, x.parent ≠ some (y.site,id))) : ParentIndex n e := by
  let records := storeRecords rs
  let parents := records.map (fun row => row.bind Record.parent)
  have read (x : Fin n) : parents.get x = (records.get x).bind Record.parent :=
    Vector.getElem_map _ x.isLt
  refine ⟨parents,(rs.map Record.site).reverse,List.nodup_reverse.mpr unique,?_,?_,?_⟩
  · intro x parent
    rw [read] at parent
    cases got : records.get x with
    | none => simp [got] at parent
    | some r =>
      obtain ⟨seen,eq⟩ := (record_hit rs unique x r).mp got
      exact List.mem_reverse.mpr (List.mem_map.mpr ⟨r,seen,eq⟩)
  · intro x id parent
    rw [read] at parent
    cases got : records.get x with
    | none => simp [got] at parent
    | some r =>
      obtain ⟨seen,eq⟩ := (record_hit rs unique x r).mp got
      exact self r seen id (eq.symm ▸ (by simpa [got] using parent))
  · rw [← List.map_reverse, List.pairwise_map]
    have reverse : rs.reverse.Pairwise (fun x y => ∀ id, y.parent ≠ some (x.site,id)) :=
      List.pairwise_reverse.mpr forward
    apply reverse.imp_of_mem
    intro x y _ hy earlier id edge
    have found := (record_hit rs unique y.site y).mpr ⟨List.mem_reverse.mp hy,rfl⟩
    exact earlier id (by simpa [read,records,found] using edge)

theorem fromRecords_edge (rs : List (Record (Fin n) (Fin e))) (unique : (rs.map Record.site).Nodup)
    (self : ∀ r ∈ rs, ∀ id, r.parent ≠ some (r.site,id))
    (forward : rs.Pairwise (fun x y => ∀ id, x.parent ≠ some (y.site,id)))
    (x y : Fin n) (id : Fin e) :
    (fromRecords rs unique self forward).parents.get x = some (y,id) ↔
      ∃ r∈rs, r.site=x ∧ r.parent=some (y,id) := by
  change ((storeRecords rs).map (fun row => row.bind Record.parent)).get x = some (y,id) ↔ _
  rw [show ((storeRecords rs).map (fun row => row.bind Record.parent)).get x =
    ((storeRecords rs).get x).bind Record.parent from Vector.getElem_map _ x.isLt]
  constructor
  · intro found
    cases here : (storeRecords rs).get x with
    | none => simp [here] at found
    | some r =>
      obtain ⟨used,site⟩ := (record_hit rs unique x r).mp here
      exact ⟨r,used,site,by simpa [here] using found⟩
  · rintro ⟨r,used,site,eq⟩
    rw [(record_hit rs unique x r).mpr ⟨used,site⟩]
    exact eq

section Native

open OriginalOutput (OriginalWalk)

variable {num m k : Nat} {s : Fin num} {es : OriginalMarks.Original num m}
  {p : OriginalMarks.Prepared es s k} {g : HardeningPipeline.Geometry es p}
  {included : ∀ x, OriginalMarks.selected p x=true → g.stage.hard.get x=true}

local notation "Result" => ReferencePivots.Result g included

private abbrev Host (out : Result) := ReferenceCorridors.Slot out
private abbrev Edges (out : Result) := (HostReferencePairs.representatives out.reference.edges).length
private abbrev G (out : Result) := ReferenceMarkedForest.graph (HostReferencePairs.reduce out.reference.edges)

def corridorRow (out : Result)
    (cut : ReferenceCorridors.Cut (Host out) (Dart (Edges out))) :
    CorridorLink out.reference.index.size (Edges out) :=
  ⟨tail (G out) cut.edge,head (G out) cut.edge,cut.edge,ReferenceCorridors.price out cut.edge⟩

/-- Link the actual endpoint shadows of a corridor's selected edge. The
pivot IDs do not substitute for the two incident physical vertices. -/
def corridorLinks (out : Result) : List (CorridorLink out.reference.index.size (Edges out)) :=
  (ReferenceCorridors.compile out).map (corridorRow out)

theorem corridor_link_walk (out : Result) {link : CorridorLink out.reference.index.size (Edges out)}
    (found : link ∈ corridorLinks out) :
    (∃ cut ∈ ReferenceCorridors.compile out, link = corridorRow out cut) ∧
    OriginalWalk (OriginalRows.graph (HardeningPipeline.edges es))
      (HostReference.site out.reference.index link.tail) (HostReference.site out.reference.index link.head)
      link.price := by
  obtain ⟨cut,chosen,rfl⟩ := List.mem_map.mp found
  exact ⟨⟨cut,chosen,rfl⟩,ReferenceCorridors.dart_walk out cut.edge⟩

structure Batch (out : Result) (q : Nat) where
  gates : List (GateLink out.reference.index.size q)
  corridors : List (CorridorLink out.reference.index.size (Edges out))
  inherited : List (TreeLink out.reference.index.size (Edges out))

def demandRows {q : Nat} (out : Result) (anchor : Fin q → Host out) (gate : Fin q → Option ℝ≥0) :
    List (Demand out.reference.index.size) :=
  (gateLinks anchor gate).map GateLink.demand ++ (corridorLinks out).flatMap (CorridorLink.demands q)

/-- Materialize the genuine finite gate links, corridor cut links and
inherited parent links from one saved parent order. -/
def compileOn {q : Nat} (out : Result) (owner : ParentIndex out.reference.index.size (Edges out))
    (anchor : Fin q → Host out) (gate : Fin q → Option ℝ≥0) : Batch out q :=
  let gates := gateLinks anchor gate
  let corridors := corridorLinks out
  let ds := gates.map GateLink.demand ++ corridors.flatMap (CorridorLink.demands q)
  ⟨gates,corridors,treeLinks owner ds⟩

theorem seed_count {q : Nat} (out : Result) (anchor : Fin q → Host out)
    (gate : Fin q → Option ℝ≥0) :
    (demandRows out anchor gate).length ≤ q + 2 * (ReferenceCorridors.compile out).length := by
  have gates : (gateLinks anchor gate).length ≤ q :=
    (List.length_filterMap_le _ _).trans_eq List.length_finRange
  have endpoints (links : List (CorridorLink out.reference.index.size (Edges out))) :
      (links.flatMap (CorridorLink.demands q)).length = 2 * links.length := by
    induction links with
    | nil => rfl
    | cons edge rest ih => simp only [List.flatMap_cons, List.length_append, CorridorLink.demands,
        List.length_cons, List.length_nil, ih]; omega
  simp only [demandRows,List.length_append,List.length_map,endpoints,corridorLinks]
  omega

theorem compile_count {q : Nat} (out : Result) (owner : ParentIndex out.reference.index.size (Edges out))
    (anchor : Fin q → Host out) (gate : Fin q → Option ℝ≥0) :
    let outLinks := compileOn out owner anchor gate
    outLinks.gates.length + outLinks.corridors.length + outLinks.inherited.length ≤
      q + out.selection.pivots.length + out.reference.index.size := by
  have regular : (gateLinks anchor gate).length ≤ q :=
    (List.length_filterMap_le _ _).trans_eq List.length_finRange
  have corridors : (corridorLinks out).length ≤ out.selection.pivots.length := by
    simpa only [corridorLinks,List.length_map] using ReferenceCorridors.compiled_count out
  exact Nat.add_le_add (Nat.add_le_add regular corridors) (tree_links_count owner (demandRows out anchor gate))

private abbrev ownerRecords (out : Result) := (ReferenceOwners.trace out).items.map ReferenceOwners.Item.record

private theorem owner_records_length (out : Result) :
    ((ownerRecords out).map Record.site).Nodup := by
  simpa only [List.map_map, Function.comp_def] using ReferenceOwners.trace_nodup out

private theorem owner_adjacency (out : Result) {row : Record (Host out) (Fin (Edges out))}
    (used : row ∈ ownerRecords out) {x i} (parent : row.parent = some (x,i)) :
    (row.site,i) ∈ ReferenceOwners.adjacency out x := by
  obtain ⟨item,found,rfl⟩ := List.mem_map.mp used
  obtain ⟨_,_,_,edge⟩ := ReferenceOwners.trace_parent out found parent
  exact edge

private theorem owner_nonloop (out : Result) (row : Record (Host out) (Fin (Edges out)))
    (used : row ∈ ownerRecords out) (i : Fin (Edges out)) :
    row.parent ≠ some (row.site,i) := by
  intro parent
  have edge := owner_adjacency out used parent
  have real := (ReferenceMarkedForest.selected_row _ _ _ _ _ _).mp edge
  obtain ⟨e,read,_,ends⟩ := real.1
  have actual := Option.some.inj read
  subst e
  have different : ((HostReferencePairs.reduce out.reference.edges).get i).left ≠
      ((HostReferencePairs.reduce out.reference.edges).get i).right := by
    rw [HostReferencePairs.reduced_row]
    exact out.reference.nonloop _
  rcases ends with ⟨l,r⟩ | ⟨r,l⟩
  · exact different (l.trans r.symm)
  · exact different (r.trans l.symm)

/-- Index the actual pivot-rooted traversal after the native corridor cuts. -/
def ownerIndex (out : Result) : ParentIndex out.reference.index.size (Edges out) :=
  fromRecords (ownerRecords out) (owner_records_length out) (owner_nonloop out)
    (ReferenceOwners.trace_parent_order out)

/-- Produce native hard-reference links from the actual saved owner trace.
The supplied finite gates are on the reference vertices of that same
forest. -/
def compile {q : Nat} (out : Result) (anchor : Fin q → Host out) (gate : Fin q → Option ℝ≥0) :
    Batch out q :=
  compileOn out (ownerIndex out) anchor gate

theorem owner_index_edge (out : Result) {x y : Host out} {i : Fin (Edges out)}
    (hit : (ownerIndex out).parents.get x = some (y,i)) :
    i ∈ ReferenceOwners.uncut out ∧
    OriginalOutput.Incident (OriginalRows.graph (HostReferencePairs.reduce out.reference.edges))
      i y (ReferenceCorridors.price out (i,false)) x := by
  obtain ⟨row,used,eq,par⟩ := (fromRecords_edge (ownerRecords out) (owner_records_length out)
    (owner_nonloop out) (ReferenceOwners.trace_parent_order out) x y i).mp hit
  have real := (ReferenceMarkedForest.selected_row _ _ _ _ _ _).mp (owner_adjacency out used par)
  exact ⟨real.2.1,eq ▸ real.1⟩

theorem owner_index_record (out : Result) {x y : Host out} {i : Fin (Edges out)}
    (hit : (ownerIndex out).parents.get x=some (y,i)) :
    ∃ item∈(ReferenceOwners.trace out).items,
      item.record.site=x ∧ item.record.parent=some (y,i) := by
  obtain ⟨row,used,site,parent⟩ := (fromRecords_edge (ownerRecords out) (owner_records_length out)
    (owner_nonloop out) (ReferenceOwners.trace_parent_order out) x y i).mp hit
  obtain ⟨item,found,rfl⟩ := List.mem_map.mp used
  exact ⟨item,found,site,parent⟩

theorem owner_index_child (out : Result) {item : ReferenceOwners.Item out}
    (found : item∈(ReferenceOwners.trace out).items) {y : Host out} {i : Fin (Edges out)}
    (parent : item.record.parent=some (y,i)) :
    (ownerIndex out).parents.get item.record.site=some (y,i) := by
  apply (fromRecords_edge (ownerRecords out) (owner_records_length out)
    (owner_nonloop out) (ReferenceOwners.trace_parent_order out) _ _ _).mpr
  exact ⟨item.record,List.mem_map.mpr ⟨item,found,rfl⟩,rfl,parent⟩

/-- An inherited link contains an uncut owner-tree edge and a real projected
walk in its recorded parent-to-child direction. Its exact charged stamp is
attained by a descendant finite gate or corridor endpoint demand. -/
theorem inherited_walk {q : Nat} (out : Result) (anchor : Fin q → Host out)
    (gate : Fin q → Option ℝ≥0) {link : TreeLink out.reference.index.size (Edges out)}
    (found : link ∈ (compile out anchor gate).inherited) :
    link.edge ∈ ReferenceOwners.uncut out ∧
    OriginalWalk (OriginalRows.graph (HardeningPipeline.edges es))
      (HostReference.site out.reference.index link.parent) (HostReference.site out.reference.index link.child)
      (ReferenceCorridors.price out (link.edge,false)) ∧
    ∃ d ∈ demandRows out anchor gate, Descends (ownerIndex out) d.anchor link.child ∧ d.stamp = link.stamp := by
  have result := tree_link_origin (ownerIndex out) (demandRows out anchor gate) found
  obtain ⟨kept,real⟩ := owner_index_edge out result.1
  obtain ⟨edge,read,_,ends⟩ := real
  have actual := Option.some.inj read
  subst edge
  refine ⟨kept,?_,result.2⟩
  rcases ends with ⟨src,dst⟩ | ⟨dst,src⟩
  · simpa only [tail,head,Bool.false_eq_true,ite_false,ReferenceMarkedForest.graph,
      TruncatedPrim.tagged,NativeGrid.record,src,dst] using ReferenceCorridors.dart_walk out (link.edge,false)
  · simpa only [tail,head,ite_true,ReferenceMarkedForest.graph,TruncatedPrim.tagged,NativeGrid.record,src,dst,
      ReferenceCorridors.price] using ReferenceCorridors.dart_walk out (link.edge,true)

theorem inherited_paid {q : Nat} (out : Result) (anchor : Fin q → Host out)
    (gate : Fin q → Option ℝ≥0) (radius : Host out → ℝ≥0)
    (arms : ∀ x y id, (ownerIndex out).parents.get x = some (y,id) →
      ReferenceCorridors.price out (id,false) ≤ radius x ∧ radius y ≤ radius x)
    (pays : ∀ d∈demandRows out anchor gate, radius d.anchor ≤ d.price)
    {link : TreeLink out.reference.index.size (Edges out)}
    (found : link ∈ (compile out anchor gate).inherited) :
    ReferenceCorridors.price out (link.edge,false) ≤ (ofLex link.stamp).1 :=
  tree_link_paid (ownerIndex out) (demandRows out anchor gate) radius
    (fun id => ReferenceCorridors.price out (id,false)) arms pays found

/-- The edge-budget conclusion requires only that the supplied finite
gate and corridor demands pay the computed owner radii at their anchors. -/
theorem inherited_paid_at_radius {q : Nat} (out : Result) (anchor : Fin q → Host out)
    (gate : Fin q → Option ℝ≥0)
    (pays : ∀ d∈demandRows out anchor gate,
      (ownerRadii (ownerIndex out) (fun id => ReferenceCorridors.price out (id,false))).get d.anchor ≤ d.price)
    {link : TreeLink out.reference.index.size (Edges out)}
    (found : link ∈ (compile out anchor gate).inherited) :
    ReferenceCorridors.price out (link.edge,false) ≤ (ofLex link.stamp).1 := by
  let weight := fun id => ReferenceCorridors.price out (id,false)
  refine inherited_paid out anchor gate (ownerRadii (ownerIndex out) weight).get ?_ pays found
  intro x y id edge
  rw [owner_radius (ownerIndex out) weight edge]
  exact ⟨le_max_left _ _, le_max_right _ _⟩

end Native

end UndirectedSSSP.ReferenceShadows
