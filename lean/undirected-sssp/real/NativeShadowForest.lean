import NativeShadowSeeds
import ExtendedShadowIndex

/-! Materialize source-independent shadow links on the actual owner tree
with an independent phase-bearing private leaf for every wide role state. -/
noncomputable section
namespace UndirectedSSSP.NativeShadowForest
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeWideDefining (Vertex role)
open NativeRadialCompiler (referenceGraph)
open NativeGatePrices (host stem star)
open ReferenceShadows (ParentIndex Demand TreeLink GateLink CorridorLink)
open OriginalOutput (OriginalWalk)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s} (q : mask.Quotient)
set_option quotPrecheck false
local notation "N" => q.addresses.size
local notation "V" => 4*(8*N)
local notation "out" => referenceGraph q
local notation "H" => (out).reference.index.size
local notation "E" => (HostReferencePairs.representatives (out).reference.edges).length
abbrev Point := Fin (H+V)
abbrev Edge := Fin (E+V)

def anchor (x : Vertex q) : Fin H := host q (role q x).site

def table : ParentIndex (H+V) (E+V) :=
  ExtendedShadowIndex.extend (ReferenceShadows.ownerIndex out) (anchor q)

def shadow (x : Vertex q) : Point q := Fin.natAdd H x

def old (x : Fin H) : Point q := Fin.castAdd V x

theorem shadow_injective : Function.Injective (shadow q) := Fin.natAdd_injective V H

def oldWeight (i : Fin E) : ℝ≥0 := ReferenceCorridors.price out (i,false)

def weight : Edge q → ℝ≥0 := ExtendedShadowIndex.weight (oldWeight q) (fun x => stem q (role q x).site)

def radius : Point q → ℝ≥0 := ExtendedShadowIndex.radius (anchor q)
  (ReferenceGateRadii.radius out) (fun x => stem q (role q x).site)

theorem shadow_radius (x : Vertex q) : radius q (shadow q x)=star q (role q x).site := by
  rw [radius,shadow,ExtendedShadowIndex.radius,Fin.addCases_right]
  exact (NativeGatePrices.star_eq q _).symm

private theorem old_parent {x y : Fin H} {i : Fin E}
    (edge : (ReferenceShadows.ownerIndex out).parents.get x=some (y,i)) :
    oldWeight q i≤ReferenceGateRadii.radius out x ∧
      ReferenceGateRadii.radius out y≤ReferenceGateRadii.radius out x := by
  obtain ⟨item,seen,site,parent⟩ := ReferenceShadows.owner_index_record out edge
  have equal := ReferenceRadialArms.parent_radius out seen parent
  rw [site] at equal
  change ReferenceGateRadii.radius out x=max (ReferenceGateRadii.radius out y) (oldWeight q i) at equal
  rw [equal]
  exact ⟨le_max_right _ _,le_max_left _ _⟩

theorem parent_paid (x y : Point q) (i : Edge q) (edge : (table q).parents.get x=some (y,i)) :
    weight q i≤radius q x ∧ radius q y≤radius q x :=
  ExtendedShadowIndex.bounds _ _ _ _ _ (fun _ _ _ h => old_parent q h) x y i edge

def site : Point q → Fin N := Fin.addCases
  (HostReference.site (out).reference.index)
  (fun x => HostReference.site (out).reference.index (anchor q x))

def phase : Point q → ℝ := Fin.addCases (fun _ => 0) (fun x => NativePlanningMetric.sigma q (role q x))

theorem parent_metric (x y : Point q) (i : Edge q) (edge : (table q).parents.get x=some (y,i)) :
    ∃ w,OriginalWalk (NativeSelectedPaths.graph q.numerical) (site q y) (site q x) w ∧
      (w:ℝ)+|phase q x-phase q y|≤weight q i := by
  change (ExtendedShadowIndex.parents _ (anchor q)).get x=some (y,i) at edge
  induction x using Fin.addCases with
  | left x =>
    rw [ExtendedShadowIndex.old_at] at edge
    obtain ⟨⟨z,j⟩,hit,eq⟩ := Option.map_eq_some_iff.mp edge
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    have real := (ReferenceShadows.owner_index_edge out hit).2
    have walk := ReferenceCorridors.dart_walk out (j,false)
    change OriginalWalk (NativeSelectedPaths.graph q.numerical)
      (HostReference.site (out).reference.index ((HostReferencePairs.reduce (out).reference.edges).get j).left)
      (HostReference.site (out).reference.index ((HostReferencePairs.reduce (out).reference.edges).get j).right)
      (oldWeight q j) at walk
    obtain ⟨row,read,_,ends⟩ := real
    have rowEq := Option.some.inj read
    subst row
    rcases ends with ⟨l,r⟩ | ⟨l,r⟩
    · refine ⟨oldWeight q j,?_,?_⟩
      · simpa only [site,Fin.addCases_left,TruncatedPrim.tail,TruncatedPrim.head,l,r] using walk
      · simp only [phase,Fin.addCases_left,sub_self,abs_zero,add_zero,weight,
          ExtendedShadowIndex.weight,Fin.addCases_left,le_refl]
    · refine ⟨oldWeight q j,?_,?_⟩
      · simpa only [site,Fin.addCases_left,TruncatedPrim.tail,TruncatedPrim.head,l,r] using
          HostReference.reverse_walk walk
      · simp only [phase,Fin.addCases_left,sub_self,abs_zero,add_zero,weight,
          ExtendedShadowIndex.weight,Fin.addCases_left,le_refl]
  | right x =>
    rw [ExtendedShadowIndex.private_at] at edge
    obtain ⟨rfl,rfl⟩ := Option.some.inj edge
    refine ⟨0,?_,?_⟩
    · simp only [site,Fin.addCases_left,Fin.addCases_right]
      exact .nil
    · simpa only [phase,Fin.addCases_right,Fin.addCases_left,NNReal.coe_zero,zero_add,sub_zero,
        weight,ExtendedShadowIndex.weight,Fin.addCases_right] using NativePlanningMetric.sigma_le q (role q x)

def finite (value : WithTop ℝ≥0) : Option ℝ≥0 := WithTop.recTopCoe none some value

theorem finite_iff {value : WithTop ℝ≥0} {p : ℝ≥0} : finite value=some p ↔ value=(p:WithTop ℝ≥0) := by
  induction value using WithTop.recTopCoe <;> simp [finite]

def gate (limit : Nat) : Vertex q → Option ℝ≥0 :=
  let values := NativeShadowSeeds.computed q limit
  fun x => finite (values.get x)

theorem gate_paid (limit : Nat) {x : Vertex q} {p : ℝ≥0} (present : gate q limit x=some p) :
    radius q (shadow q x)≤p := by
  have exact := finite_iff.mp present
  rw [NativeShadowSeeds.computed_at] at exact
  have below : (star q (role q x).site:WithTop ℝ≥0)≤ShadowCompiler.price (NativeShadowSeeds.input q limit) x :=
    le_max_right _ _
  rw [exact] at below
  rw [shadow_radius]
  exact WithTop.coe_le_coe.mp below

def gates (limit : Nat) : List (GateLink (H+V) V) := ReferenceShadows.gateLinks (shadow q) (gate q limit)

theorem gate_projection (limit : Nat) {g : GateLink (H+V) V} (present : g∈gates q limit) :
    site q g.shadow=((NativeRoles.table (NativeGroupedSolve.geometry q (NativeRadialCompiler.parameters N))).get
      (role q g.state).site).host ∧ phase q g.shadow=NativePlanningMetric.sigma q (role q g.state) := by
  have same := ((ReferenceShadows.gate_link_iff _ _ _).mp present).1
  rw [same]
  constructor
  · change site q (Fin.natAdd H g.state)=_
    rw [site,Fin.addCases_right]
    exact NativeGatePrices.host_site q _
  · exact Fin.addCases_right g.state

def corridor (c : CorridorLink H E) : CorridorLink (H+V) (E+V) :=
  ⟨old q c.tail,old q c.head,(Fin.castAdd V c.dart.1,c.dart.2),c.price⟩

def corridors : List (CorridorLink (H+V) (E+V)) := (ReferenceShadows.corridorLinks out).map (corridor q)

private theorem corridor_paid {c : CorridorLink (H+V) (E+V)} (found : c∈corridors q) :
    radius q c.tail≤c.price ∧ radius q c.head≤c.price := by
  obtain ⟨raw,mem,rfl⟩ := List.mem_map.mp found
  obtain ⟨cut,emitted,rfl⟩ := List.mem_map.mp mem
  simpa only [corridor,old,radius,ExtendedShadowIndex.radius,Fin.addCases_left,
    ReferenceShadows.corridorRow] using ReferenceGateRadii.cut_prices out emitted

theorem corridor_metric {c : CorridorLink (H+V) (E+V)} (found : c∈corridors q) :
    OriginalWalk (NativeSelectedPaths.graph q.numerical) (site q c.tail) (site q c.head) c.price ∧
      phase q c.tail=0 ∧ phase q c.head=0 := by
  obtain ⟨raw,mem,rfl⟩ := List.mem_map.mp found
  have path := (ReferenceShadows.corridor_link_walk out mem).2
  refine ⟨?_,?_,?_⟩
  · simpa only [corridor,old,site,Fin.addCases_left] using path
  · exact Fin.addCases_left raw.tail
  · exact Fin.addCases_left raw.head

def demands (limit : Nat) : List (Demand (H+V)) :=
  (gates q limit).map GateLink.demand ++ (corridors q).flatMap (CorridorLink.demands V)

theorem demands_paid (limit : Nat) (d : Demand (H+V)) (present : d∈demands q limit) : radius q d.anchor≤d.price := by
  rcases List.mem_append.mp present with given | endpoint
  · obtain ⟨g,mem,rfl⟩ := List.mem_map.mp given
    obtain ⟨atShadow,atPrice⟩ := (ReferenceShadows.gate_link_iff (shadow q) (gate q limit) g).mp mem
    change radius q g.shadow≤g.price
    rw [atShadow]
    exact gate_paid q limit atPrice
  · obtain ⟨c,mem,here⟩ := List.mem_flatMap.mp endpoint
    have paid := corridor_paid q mem
    rcases List.mem_cons.mp here with rfl | later
    · exact paid.1
    · obtain rfl := List.mem_singleton.mp later
      exact paid.2

def inherited (limit : Nat) : List (TreeLink (H+V) (E+V)) :=
  ReferenceShadows.treeLinks (table q) (demands q limit)

theorem inherited_paid (limit : Nat) {link : TreeLink (H+V) (E+V)} (present : link∈inherited q limit) :
    weight q link.edge≤(ofLex link.stamp).1 :=
  ReferenceShadows.tree_link_paid _ _ _ _ (parent_paid q) (demands_paid q limit) present

theorem inherited_metric (limit : Nat) {link : TreeLink (H+V) (E+V)} (present : link∈inherited q limit) :
    ∃ w,OriginalWalk (NativeSelectedPaths.graph q.numerical) (site q link.parent) (site q link.child) w ∧
      (w:ℝ)+|phase q link.child-phase q link.parent|≤(ofLex link.stamp).1 := by
  obtain ⟨w,path,bound⟩ := parent_metric q _ _ _ ((ReferenceShadows.tree_link_iff _ _ _).mp present).1
  exact ⟨w,path,bound.trans (by exact_mod_cast inherited_paid q limit present)⟩

theorem inherited_origin (limit : Nat) {link : TreeLink (H+V) (E+V)} (present : link∈inherited q limit) :
    ∃ d∈demands q limit,ReferenceShadows.Descends (table q) d.anchor link.child ∧ d.stamp=link.stamp :=
  (ReferenceShadows.tree_link_origin _ _ present).2

theorem inherited_count (limit : Nat) : (inherited q limit).length≤33*N := by
  have count := ReferenceShadows.tree_links_count (table q) (demands q limit)
  have hosts := (out).reference.index.size_le
  change (inherited q limit).length≤H+V at count
  omega

theorem inheritance_comparisons : GateSweep.comparisons (table q).up (table q).order≤33*N := by
  have count := ReferenceShadows.propagation_comparisons (table q)
  have hosts := (out).reference.index.size_le
  omega

private theorem corridors_count : (corridors q).length≤N := by
  have bound := (ReferenceCorridors.compiled_distinct out).length_le_card
  have hosts := (out).reference.index.size_le
  simp only [List.length_map,Fintype.card_fin] at bound
  simpa only [corridors,ReferenceShadows.corridorLinks,List.length_map] using bound.trans hosts

theorem links_count (limit : Nat) :
    (gates q limit).length+(corridors q).length+(inherited q limit).length≤66*N := by
  have gates : (gates q limit).length≤V :=
    (List.length_filterMap_le _ _).trans_eq List.length_finRange
  have corridors := corridors_count q
  have parents := inherited_count q limit
  omega

theorem demand_count (limit : Nat) : (demands q limit).length≤34*N := by
  have gates : (gates q limit).length≤V :=
    (List.length_filterMap_le _ _).trans_eq List.length_finRange
  have corridorCount := corridors_count q
  have twice (cs : List (CorridorLink (H+V) (E+V))) :
      (cs.flatMap (CorridorLink.demands V)).length=2*cs.length := by
    induction cs with
    | nil => rfl
    | cons c cs ih => simp only [List.flatMap_cons,List.length_append,CorridorLink.demands,
        List.length_cons,List.length_nil,ih]; omega
  rw [demands,List.length_append,List.length_map,twice]
  omega

end UndirectedSSSP.NativeShadowForest
