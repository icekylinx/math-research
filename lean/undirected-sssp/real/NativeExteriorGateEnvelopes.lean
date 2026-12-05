import NativeGatePlateauMultiplicity
import NativeGraftSourceHierarchy
import NativeGraftOuterSupport

/-! Bound original certificate edges below positive exterior headers. A
defining edge retained in an integer-zero pocket is paid by the common
gate of its original atom at the first positive exterior attachment. -/
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 180000
namespace UndirectedSSSP.NativeExteriorGateEnvelopes
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeMergeHierarchy (Tree Link)
open NativeCertificateRestrictions (Node)
open NativeShadowSeeds (seed back)
open NativeShadowGroups (embed)
open NativeGraftCombinedForest (Edge)
open NativeRecordLegs (Outer)
open NativeWideDefining (Vertex)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s} {q : mask.Quotient}
  {limit : Nat} {p : NativeVariableCenters.Prepared q (seed q limit) (back q limit)}
  {idx : NativeAtomCapIndex.Compiled q limit} {ε : ℝ≥0} (bank : NativeAtomBank.Bank q limit p idx ε)
local notation "rows" => NativeShadowMerge.records q limit
local notation "state" => NativeIntegerRouting.state (NativeShadowMerge.records q limit)
local notation "forest" => NativeCatalogBoundaries.trees (NativeShadowMerge.records q limit)
local notation "cost" => NativeRecordLegs.cost q
local notation "price" => NativeShadowFinish.price q limit
local notation "gate" => ShadowCompiler.price (NativeShadowSeeds.input q limit)
local notation "size_" => (NativeGateIndex.table q limit).values.size
local notation "W" => NativeWideRows.edges q 4
local notation "M" => NativeWideRows.mesh q 4
local notation "mac" => NativeWideRows.macroRow q
variable {root : Fin (NativeMemoryGraft.sourceCount q)} {t : Outer q} (stored : (NativeIntegerRouting.state (NativeShadowMerge.records q limit)).trees.get root=some t)

include stored in
private theorem consumed {e : Edge q} (inside : e∈t.links) :
    ∃a∈rows,NativeIntegerMerge.inflate (NativeBucketQueries.levels (size_+1)) a=e := by
  let lv := NativeBucketQueries.levels (size_+1)
  have present : e∈NativeIntegerMerge.ordered lv rows := NativeMergeHierarchy.forest_link
    (NativeIntegerMerge.sorted _ _ NativeIntegerRouting.ascending) ((NativeMergeHierarchy.mem_forest _ _).mpr ⟨root,stored⟩) inside
  exact (NativeIntegerMerge.ordered_mem lv rows e).mp present

include stored in
private theorem gatePrice (e : Edge q) (on : e∈t.links) (hp : e.height≠0) (v : Vertex q)
    (touch : e.tail=embed q v ∨ e.head=embed q v) :
    ∃g : ℝ≥0,gate v=(g:NativeShadowGeometry.Price) ∧ g≤2*price e.height := by
  obtain ⟨g,used,atV,atH⟩ := NativeGraftGateHeight.gate q limit root t stored e on hp v touch
  have original := (ReferenceShadows.gate_link_iff _ _ g).mp used
  have present : NativeShadowForest.gate q limit v=some g.price := atV ▸ original.2
  have finite := NativeShadowForest.finite_iff.mp present
  rw [NativeShadowSeeds.computed_at] at finite
  have listed : (.gate g : NativeShadowBuckets.Row q)∈NativeShadowBuckets.sources q limit :=
    List.mem_append_left _ (List.mem_map_of_mem used)
  obtain ⟨loc,_,key,_,rounded⟩ := (NativeShadowBuckets.key_cases q limit (.gate g) listed).resolve_left
    (fun bad => hp (atH.trans bad.2))
  refine ⟨g.price,finite,?_⟩
  rw [NativeShadowFinish.price,ite_eq_right hp,atH,key,Nat.add_sub_cancel_right]
  exact rounded.le

include bank stored in
theorem pocket (u : Node t) (cut : u.tree∈t.cutSubtrees (fun k => decide (k<1)))
    (e : Edge q) (on : e∈t.links) (hp : e.height≠0) (x) (atX : x∈u.tree.leaves)
    (touch : e.tail=x ∨ e.head=x) {z : Edge q} (inner : z∈u.tree.links) :
    cost z.id≤2*price e.height := by
  have rootIn := (NativeMergeHierarchy.mem_forest _ _).mpr ⟨root,stored⟩
  have inCut : u.tree∈NativeCutComponents.cuts forest 1 := List.mem_flatMap.mpr ⟨t,rootIn,cut⟩
  obtain ⟨block,seen,same⟩ := NativeGraftCutLookup.buffered u.tree inCut
  cases chosen : NativeAtomPockets.chosen bank block with
  | none =>
    rw [NativeGraftResidualCoordinates.price block seen chosen t root stored u cut same z inner]
    exact zero_le
  | some atom =>
    obtain ⟨v,member,atV⟩ := (NativeGraftCutLookup.complete bank seen chosen x).mp ((same x).mpr atX)
    obtain ⟨g,finite,upper⟩ := gatePrice stored e on hp v (by rwa [atV])
    obtain ⟨entry,issued,eq⟩ := consumed stored (NativeLocalShoulders.links u inner)
    have low := NativeGraftResidualCoordinates.zero t u.tree (NativeIntegerRouting.ordered rows t rootIn) cut z inner
    rcases List.mem_append.mp issued with defining|shadow
    · obtain ⟨link,retained,rfl⟩ := List.mem_map.mp defining
      have tail : embed q link.tail∈u.tree.leaves := by
        have located := NativeGraftResidualCoordinates.tail u.tree
          (u.joined ((NativeIntegerRouting.good rows).joined root t stored)) inner
        rw [←eq] at located
        exact located
      obtain ⟨y,atY,old⟩ := (NativeGraftCutLookup.complete bank seen chosen _).mp ((same _).mpr tail)
      have yx : y=link.tail := (Fin.natAdd_inj _).mp old
      have common := NativeVariableGates.common q (seed q limit) (back q limit)
        (NativeVariableCenters.actual_read q p atom.stored) atY member
      change gate y=gate v at common
      rw [yx] at common
      have cheap := of_decide_eq_true (List.mem_filter.mp retained).2
      change (link.height:NativeShadowGeometry.Price)<gate link.tail at cheap
      rw [common,finite] at cheap
      have fit := WithTop.coe_lt_coe.mp cheap
      have actual := (NativeWideMerge.sort_perm W M mac).mem_iff.mp (List.mem_filter.mp retained).1
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp actual
      rw [←eq]
      exact fit.le.trans upper
    · obtain ⟨row,_,rfl⟩ := List.mem_map.mp shadow
      rw [←eq] at low ⊢
      have key : NativeShadowBuckets.key q limit row.val<1 := by
        simpa only [NativeIntegerMerge.inflate,NativeBucketQueries.levels_read,NativeShadowMerge.shadow,NativeShadowBuckets.bucket] using low
      rcases NativeShadowBuckets.key_cases q limit row.val row.property with ⟨free,_⟩|⟨loc,_,atK,_⟩
      · change row.val.price≤_
        rw [free];exact zero_le
      · omega

def Bounded (horizon : Nat) : Outer q→Prop
  | .leaf _ => True
  | .join l e r => 0<e.height → ∀z∈(l.join e r).links,cost z.id≤2*NativeShadowFinish.price q horizon e.height

include stored in
private theorem valid {z : Edge q} (present : z∈t.links) : z.height<size_+1 := by
  obtain ⟨raw,_,_,height⟩ := NativeOuterMetric.numbered q limit root t stored z present
  exact height ▸ raw.height.isLt

private theorem grow {a b : Nat} (ha : a<size_+1) (hb : b<size_+1) (h : a≤b) : price a≤price b := by
  have ordered := NativeShadowBuckets.ascending q limit ⟨a,ha⟩ ⟨b,hb⟩ h
  simpa only [NativeShadowBuckets.heights_read,NativeShadowFinish.price] using ordered

include bank stored in
private theorem child (g : Outer q) (envelope : Bounded (q:=q) limit g) (cut : ∀z∈g.cutSubtrees (fun k => decide (k<1)),z∈t.cutSubtrees (fun k => decide (k<1)))
    (actual : ∃u : Node t,u.tree=g) (e : Edge q) (on : e∈t.links) (hp : 0<e.height)
    (bounded : ∀z∈g.links,z.height≤e.height) (x) (atX : x∈g.leaves) (touch : e.tail=x ∨ e.head=x)
    {z : Edge q} (inner : z∈g.links) : cost z.id≤2*price e.height := by
  obtain ⟨u,eq⟩ := actual
  cases g with
  | leaf => cases inner
  | join l v r =>
    by_cases vp : 0<v.height
    · have low := bounded v List.mem_cons_self
      have onV : v∈t.links := NativeLocalShoulders.links u (by rw [eq];exact List.mem_cons_self)
      exact (envelope vp z inner).trans (mul_le_mul_of_nonneg_left (grow (valid stored onV) (valid stored on) low) zero_le)
    · have none : v.height=0 := by omega
      have held : u.tree∈t.cutSubtrees (fun k => decide (k<1)) := by rw [eq];exact cut _ (by simp [Tree.cutSubtrees,none])
      exact pocket bank stored u held e on hp.ne' x (eq.symm ▸ atX) touch (eq.symm ▸ inner)

include bank stored in
private theorem tree (g : Outer q) (loc : ∀v : Node g,∃u : Node t,u.tree=v.tree)
    (cuts : ∀z∈g.cutSubtrees (fun k => decide (k<1)),z∈t.cutSubtrees (fun k => decide (k<1)))
    (order : g.Ordered) (joined : g.Joined) : Bounded (q:=q) limit g := by
  induction g with
  | leaf => trivial
  | join l e r il ir =>
    intro pos z inside
    have eq : (l.join e r).cutSubtrees (fun k => decide (k<1))=
        l.cutSubtrees (fun k => decide (k<1))++r.cutSubtrees (fun k => decide (k<1)) := by simp [Tree.cutSubtrees,pos.ne']
    rw [eq] at cuts
    obtain ⟨u,here⟩ := loc .root
    have mem : e∈t.links := NativeLocalShoulders.links u (by rw [here];exact List.mem_cons_self)
    rcases List.mem_cons.mp inside with rfl|inside
    · exact (NativeOuterMetric.physical q limit root t stored z mem pos).2.2
    · rcases List.mem_append.mp inside with left|right
      · let admitted := fun z hz => cuts z (List.mem_append_left _ hz)
        have fresh := il (fun v => loc (.left v)) admitted order.1 joined.2.2.1
        exact child bank stored l fresh admitted (loc (.left .root)) e mem pos
          (fun a ha => order.2.2 _ (List.mem_append_left _ ha)) e.tail joined.1 (Or.inl rfl) left
      · let admitted := fun z hz => cuts z (List.mem_append_right _ hz)
        have fresh := ir (fun v => loc (.right v)) admitted order.2.1 joined.2.2.2
        exact child bank stored r fresh admitted (loc (.right .root)) e mem pos
          (fun a ha => order.2.2 _ (List.mem_append_right _ ha)) e.head joined.2.1 (Or.inr rfl) right

private theorem cuts {g : Outer q} (u : Node g) (ordered : g.Ordered) (pos : ∃e∈u.tree.links,0<e.height) :
    u.tree.cutSubtrees (fun k => decide (k<1))⊆g.cutSubtrees (fun k => decide (k<1)) := by
  induction u with
  | root => exact fun _ p => p
  | @left l r e u ih =>
    obtain ⟨z,held,hp⟩ := pos
    have nz := (hp.trans_le (ordered.2.2 z (List.mem_append_left _ (NativeLocalShoulders.links u held)))).ne'
    intro a ha
    simp only [Tree.cutSubtrees,decide_eq_true_eq,ite_eq_right (by omega : ¬e.height<1),List.mem_append]
    exact .inl (ih ordered.1 ⟨z,held,hp⟩ ha)
  | @right l r e u ih =>
    obtain ⟨z,held,hp⟩ := pos
    have nz := (hp.trans_le (ordered.2.2 z (List.mem_append_right _ (NativeLocalShoulders.links u held)))).ne'
    intro a ha
    simp only [Tree.cutSubtrees,decide_eq_true_eq,ite_eq_right (by omega : ¬e.height<1),List.mem_append]
    exact .inr (ih ordered.2.1 ⟨z,held,hp⟩ ha)

include bank stored in
theorem actual (u : Node t) {l r : Outer q} {e : Edge q} (atU : u.tree=l.join e r) (pos : 0<e.height)
    (z : Edge q) (inside : z∈u.tree.links) : cost z.id≤2*price e.height := by
  have good := NativeIntegerRouting.good rows
  have rootIn := (NativeMergeHierarchy.mem_forest _ _).mpr ⟨root,stored⟩
  have ord := NativeIntegerRouting.ordered rows t rootIn
  have isOrd {t : Outer q} (v : Node t) (h : t.Ordered) : v.tree.Ordered := by
    induction v with
    | root => exact h
    | left _ ih => exact ih h.1
    | right _ ih => exact ih h.2.1
  have one := tree bank stored u.tree (fun v => ⟨NativeGraftCombinedSupport.below u v,NativeGraftCombinedSupport.below_tree u v⟩)
    (fun _ h => cuts u ord ⟨e,by rw [atU];exact List.mem_cons_self,pos⟩ h) (isOrd u ord) (u.joined (good.joined root t stored))
  rw [atU] at one inside
  exact one pos z inside

end UndirectedSSSP.NativeExteriorGateEnvelopes
