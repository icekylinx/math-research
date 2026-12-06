import NativePlanningLegs
import NativeCertificateOrder

/-! Supply the real attaching leg at every retained native merge link.
The zero bucket of a defining atom keeps its original internal row
weight. Shadow gates connect coincident phases, inherited rows carry
their recorded demand price, and corridor darts keep their input route. -/

noncomputable section
set_option maxHeartbeats 2400000
set_option quotPrecheck false
namespace UndirectedSSSP.NativeRecordLegs
open scoped NNReal
open NativeClockGaps (Anchors Leg)
open NativeCertificateTour (Certificate attach)
open NativeMergeHierarchy (Link)
open NativeWideDefining (Vertex)
open ExecutableFrontend (InputEdges SourceMask)
open OriginalOutput (Graph OriginalWalk)

def Realizes {A V I : Type*} (G : Graph V ℝ≥0 I) (points : Anchors A V) (a b : A) (price : ℝ≥0) :=
  ∃ leg : Leg G points a b,leg.cost=(price:ℝ)

theorem paid {A V I : Type*} {G : Graph V ℝ≥0 I} {points : Anchors A V} {a b : A} {price : ℝ≥0}
    (actual : ∃ w,OriginalWalk G (points.site a) (points.site b) w ∧
      (w:ℝ)+|points.offset a-points.offset b|≤(price:ℝ)) : Realizes G points a b price := by
  obtain ⟨w,route,limit⟩ := actual
  have inside : w≤price := by exact_mod_cast (le_add_of_nonneg_right (abs_nonneg _)).trans limit
  have sub := NNReal.coe_sub inside
  have shift : |points.offset b-points.offset a|≤((price-w:ℝ≥0):ℝ) := by rw [abs_sub_comm,sub];linarith
  refine ⟨⟨w,Classical.choice (NativePlanningLegs.numbered route),price-w,shift⟩,?_⟩
  change (w:ℝ)+((price-w:ℝ≥0):ℝ)=(price:ℝ)
  rw [sub]
  ring

variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s} (q : mask.Quotient)
local notation "N" => q.addresses.size
local notation "V" => 4*(8*N)
local notation "H" => (NativeRadialCompiler.referenceGraph q).reference.index.size
local notation "P" => H+V+V
local notation "G" => NativeSelectedPaths.graph q.numerical
local notation "pts" => NativePlanningLegs.points q
local notation "E" => NativeWideRows.edges q 4
local notation "M" => NativeWideRows.mesh q 4
local notation "mac" => NativeWideRows.macroRow q
local notation "bank" => NativeWideBlocks.bank E M mac
local notation "net" => NativeWideForest.graph E M mac
local notation "records" => NativeShadowMerge.records q
local notation "state" => NativeIntegerRouting.state
abbrev Outer := NativeMergeHierarchy.Tree P (NativeShadowMerge.Id q) Nat

def cost : NativeShadowMerge.Id q → ℝ≥0
  | .inl i => ((net).get i).weight
  | .inr r => r.price

theorem at_shadow (p : NativeShadowForest.Point q) :
    (pts).site (p.castAdd V)=NativeShadowForest.site q p ∧ (pts).offset (p.castAdd V)=NativeShadowForest.phase q p := by
  simp [NativePlanningLegs.points,NativePlanningLegs.shadowHost]

theorem structural (limit : Nat) (row : NativeShadowBuckets.Row q) (present : row∈NativeShadowBuckets.sources q limit) :
    Realizes G pts row.tail row.head row.price := by
  cases row with
  | gate r =>
    have original : r∈NativeShadowForest.gates q limit := by simpa [NativeShadowBuckets.sources] using present
    obtain ⟨site,phase⟩ := NativeShadowForest.gate_projection q limit original
    have a := NativePlanningLegs.at_target q r.state
    have b := at_shadow q r.shadow
    apply paid
    refine ⟨0,?_,?_⟩
    · change OriginalWalk G ((pts).site (NativeShadowGroups.embed q r.state)) ((pts).site (r.shadow.castAdd V)) 0
      rw [a.1,b.1,site]
      exact .nil
    · change (0:ℝ)+|(pts).offset (NativeShadowGroups.embed q r.state)-(pts).offset (r.shadow.castAdd V)|≤(r.price:ℝ)
      rw [a.2,b.2,phase]
      simp
  | corridor r =>
    have original : r∈NativeShadowForest.corridors q := by simpa [NativeShadowBuckets.sources] using present
    obtain ⟨path,l,rp⟩ := NativeShadowForest.corridor_metric q original
    have a := at_shadow q r.tail
    have b := at_shadow q r.head
    apply paid
    refine ⟨r.price,?_,?_⟩
    · simpa only [NativeBucketHierarchy.Source.tail,NativeBucketHierarchy.Source.head,a.1,b.1] using path
    · simp [NativeBucketHierarchy.Source.tail,NativeBucketHierarchy.Source.head,NativeBucketHierarchy.Source.price,a.2,b.2,l,rp]
  | inherited r =>
    have original : r∈NativeShadowForest.inherited q limit := by simpa [NativeShadowBuckets.sources] using present
    obtain ⟨w,path,fee⟩ := NativeShadowForest.inherited_metric q limit original
    have a := at_shadow q r.child
    have b := at_shadow q r.parent
    apply paid
    refine ⟨w,?_,?_⟩
    · simpa only [NativeBucketHierarchy.Source.tail,NativeBucketHierarchy.Source.head,a.1,b.1] using HostReference.reverse_walk path
    · simpa only [NativeBucketHierarchy.Source.tail,NativeBucketHierarchy.Source.head,NativeBucketHierarchy.Source.price,a.2,b.2] using fee

theorem atomId (i : NativeVariableAtoms.Handle q) :
    let e := NativeWideMerge.link E M mac i
    Realizes G pts (NativeShadowGroups.embed q e.tail) (NativeShadowGroups.embed q e.head) (cost q (.inl i)) := by
  let a := (NativeWideForest.entries E M mac).get i
  have inside : a∈NativeWideForest.inner E M mac := List.get_mem _ i
  have ordinary := ((NativeWideForest.listed E M mac a).mp inside).1
  have saved : a∈bank := (List.mem_filter.mp ordinary).1
  have metric := NativeWideDefining.paid q a saved
  change Realizes G pts (NativeShadowGroups.embed q ((net).get i).left)
    (NativeShadowGroups.embed q ((net).get i).right) ((net).get i).weight
  rw [NativeWideForest.edge]
  apply paid
  obtain ⟨w,path,fee⟩ := metric
  have src := NativePlanningLegs.at_target q (NativeWideBlocks.index a.tail)
  have dst := NativePlanningLegs.at_target q (NativeWideBlocks.index a.head)
  exact ⟨w,by rw [src.1,dst.1];exact path,by rw [src.2,dst.2];exact fee⟩

theorem input (limit : Nat) (e : Link P (NativeShadowMerge.Id q) (Fin ((NativeGateIndex.table q limit).values.size+1)))
    (present : e∈records limit) : Realizes G pts e.tail e.head (cost q e.id) := by
  rcases List.mem_append.mp present with ordinary | structuralFee
  · obtain ⟨raw,kept,rfl⟩ := List.mem_map.mp ordinary
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp ((NativeWideMerge.sort_perm E M mac).mem_iff.mp (List.mem_filter.mp kept).1)
    exact atomId q i
  · obtain ⟨row,_,rfl⟩ := List.mem_map.mp structuralFee
    exact structural q limit row.val row.property

theorem link (limit : Nat) (r : Fin P) (t : Outer q) (read : (state (records limit)).trees.get r=some t)
    (e : Link P (NativeShadowMerge.Id q) Nat) (inside : e∈t.links) : Realizes G pts e.tail e.head (cost q e.id) := by
  let lv := NativeBucketQueries.levels ((NativeGateIndex.table q limit).values.size+1)
  have found : e∈NativeIntegerMerge.ordered lv (records limit) := by
    apply NativeMergeHierarchy.forest_link (NativeIntegerMerge.sorted _ _ NativeIntegerRouting.ascending) _ inside
    exact (NativeMergeHierarchy.mem_forest _ _).mpr ⟨r,read⟩
  obtain ⟨raw,present,rfl⟩ := (NativeIntegerMerge.ordered_mem _ _ _).mp found
  exact input q limit raw present

def edges (limit : Nat) : NativeCertificateOrder.Edges (state (records limit)) G pts :=
  fun r t read e hi => Classical.choose (link q limit r t read e hi)

def tree (limit : Nat) (r : Fin P) (t : Outer q) (read : (state (records limit)).trees.get r=some t) : Certificate G pts t :=
  attach t (edges q limit r t read)

theorem mass (limit : Nat) (r : Fin P) (t : Outer q) (read : (state (records limit)).trees.get r=some t) :
    (tree q limit r t read).mass=(t.links.map (fun e => (cost q e.id:ℝ))).sum :=
  NativeCertificateOrder.sum_cost _ _ (NativeCertificateOrder.attach_costs t _ _
    (fun e hi => Classical.choose_spec (link q limit r t read e hi)))

end UndirectedSSSP.NativeRecordLegs
