import NativeClippedBoundaryTape
import NativeClippedRowPayments
import NativeAdjacentBoundaries

/-! The recorded parent marks identify actual adjacent child blocks.
Consequently every boundary between two successive emitted handles is
one of the registered last-to-first receipts. -/
noncomputable section
namespace UndirectedSSSP.NativeClippedBoundaryCoverage
open scoped NNReal
open NativeMergeHierarchy (Tree Link)
open NativeGroupProjection (address)
open NativeGroupKeys (Member)
open NativeDiscoveryDirectory (Cache)
open NativeLocalGatePass (Price)
open NativeOrdinaryAnchorReceipts (member finish)
open NativeCertificateOrder (start)
set_option quotPrecheck false
set_option maxHeartbeats 700000

theorem head {n : Nat} {I W : Type*} (t : Tree n I W) : t.leaves.head?=some (start t).val := by
  induction t with
  | leaf _ => rfl
  | join l e r il ir =>
    simp only [Tree.leaves,List.head?_append,il,Option.some_or]
    rfl

theorem last {n : Nat} {I W : Type*} (t : Tree n I W) : t.leaves.getLast?=some (finish t).val := by
  induction t with
  | leaf _ => rfl
  | join l e r il ir =>
    simp only [Tree.leaves,List.getLast?_append,ir,Option.some_or]
    rfl

section Children
variable {n v w b : Nat} {I : Type*} (rs : List (Link n I (Fin b))) (embed : Fin v→Fin n)
    (height : Fin (b+1)→Price) (plan : Vector (ShadowCompiler.Row (Fin v) Price) w) (price : Fin w→ℝ≥0)
    (fee : Link n I Nat→ℝ≥0) (cache : Cache rs embed height plan price fee)
    (a : Member rs) (l r : Tree n I Nat) (e : Link n I Nat) (stored : a.val.tree=.join l e r)
    (full : (NativePhysicalPreorder.run (NativeIntegerRouting.state rs)).sites.Perm (List.finRange n))
local notation "ix" => NativeClippedDiscovery.index rs embed height plan price fee cache full
local notation "idx" => cache.ready.idx
local notation "p" => address rs a
local notation "d" => ((idx).data.get p).size
local notation "k" => ((idx).kids p)
local notation "dir" => NativeRosterFinish.directory rs idx a l r e stored
local notation "positive" => NativeRosterFinish.size_positive rs idx a l r e stored
local notation "base" => cache.label ⟨p,⟨0,positive⟩⟩
local notation "out" => NativeDiscoveryDirectory.run rs embed height plan price fee cache p base
local notation "fit" => NativeDiscoveryMounted.size rs embed height plan price fee cache a l r e stored full
local notation "child" => member rs embed height plan price fee cache a l r e stored full

theorem children : (ix).children a e.height=List.ofFn child := by
  change (((NativeDiscoveryHierarchy.arrays rs embed height plan price fee cache).get p).filter _)=_
  rw [NativeDiscoveryHierarchy.named rs embed height plan price fee cache a l r e stored]
  rw [List.filter_eq_self.mpr ?_]
  · apply List.ext_getElem
    · simp only [List.length_map,List.length_ofFn];exact fit
    · intro i hi hj
      simp only [List.getElem_map,List.getElem_ofFn,member,NativeDiscoveryPackets.data,NativeFinishTimeline.array_get]
  · intro c listed
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp listed
    obtain ⟨q,hit,_,parent⟩ := (idx).covered ((k).get i)
    have addr := parent.symm.trans (congrArg Sigma.fst (Option.some.inj (hit.symm.trans ((idx).read p i))))
    exact decide_eq_true ((NativeRosterChildren.parent_group rs _ a l r e stored).mp addr)

end Children

section Lists
variable {X Y : Type*} (part : X→List Y)
def Adjacent (xs : List Y) (x y : Y) := (x,y)∈xs.zip xs.tail

theorem separate (xs : List X) (alive : ∀u∈xs,∃v,(part u).head?=some v) {x y : Y}
    (hit : Adjacent (xs.flatMap part) x y) :
    (∃u∈xs,Adjacent (part u) x y) ∨
    ∃a b,Adjacent xs a b ∧ (part a).getLast?=some x ∧ (part b).head?=some y := by
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    have here := hit
    unfold Adjacent at here
    rw [List.flatMap_cons,NativeAdjacentBoundaries.append] at here
    rcases List.mem_append.mp here with first|tail
    · rcases List.mem_append.mp first with own|boundary
      · exact .inl ⟨a,List.mem_cons_self,own⟩
      cases xs with
      | nil => simp [NativeAdjacentBoundaries.boundary] at boundary
      | cons b rest =>
        obtain ⟨v,front⟩ := alive b (by simp)
        have h : ((b::rest).flatMap part).head?=some v := by simp [List.head?_append,front]
        unfold NativeAdjacentBoundaries.boundary at boundary
        rw [h] at boundary
        cases fin : (part a).getLast? with
        | none => simp [fin] at boundary
        | some u =>
          rw [fin] at boundary
          obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp boundary)
          exact .inr ⟨a,b,List.mem_cons_self,fin,front⟩
    · rcases ih (fun u hu => alive u (List.mem_cons_of_mem _ hu)) tail with own|bridge
      · obtain ⟨u,listed,local_⟩ := own
        exact .inl ⟨u,List.mem_cons_of_mem _ listed,local_⟩
      · obtain ⟨u,v,adj,l,r⟩ := bridge
        refine .inr ⟨u,v,?_,l,r⟩
        cases xs with
        | nil => contradiction
        | cons b rest => exact List.mem_cons_of_mem _ adj

theorem fromFn {k : Nat} (f : Fin (k+1)→X) {a b : X} (adj : Adjacent (List.ofFn f) a b) :
    ∃i : Fin k,f i.castSucc=a ∧ f i.succ=b := by
  obtain ⟨i,hi,read⟩ := List.mem_iff_getElem.mp adj
  have inside : i<k := by simpa using hi
  refine ⟨⟨i,inside⟩,?_⟩
  simp only [List.getElem_zip,List.getElem_tail,List.getElem_ofFn] at read
  exact Prod.mk.inj read

end Lists
section Actual
variable {n m : Nat} (es : OriginalSSSP.Edges n m) (q : ℝ≥0) (conn : TruncatedPrim.Connected (OriginalLocal.tagged es))
  (s : Fin n) (j C : Nat) (pos : 0<C) (qp : 0<q)
local notation "src" => NativeOrdinarySpanningHeader.source es q conn s j C pos
local notation "place" => NativeSubatomSparseInput.place es conn s j
local notation "plan" => NativeSubatomSparseInput.planning es conn s j
local notation "price" => NativeSubatomClockDispatch.weight es conn s j
local notation "H" => NativeClippedDiscovery.height es q conn s j C pos
local notation "fee" => fun e => NativeOrdinaryHeaderSource.grade (NativeSubatomScaleSource.fee es conn s j) (NativeSubatomExteriorBridges.fee es conn s j) e.id
local notation "cache" => NativeClippedDiscovery.cache src place H plan price fee
local notation "pre" => NativeClippedDiscovery.preorder es q conn s j C pos qp
local notation "ix" => NativeClippedDiscovery.index src place H plan price fee cache pre
local notation "cat" => NativeCatalogBoundaries.catalog src
local notation "part" => NativeCatalogLeafOrder.part cat ix
local notation "inventory" => NativeClippedBoundaryTape.inventory es q conn s j C pos qp
local notation "registration" => NativeOrdinaryAnchorReceipts.register es q conn s j C pos qp
local notation "arcs" => NativeClippedBoundaryTape.parent es q conn s j C pos qp

private theorem crossing (a : Member src) (l r) (e) (stored : a.val.tree=.join l e r)
    (i : Fin (((cache).ready.idx.data.get (address src a)).size-1)) :
    let kids := member src place H plan price fee cache a l r e stored pre
    let left := NativeIndexedGroups.rebuild ix (kids i.castSucc)
    let right := NativeIndexedGroups.rebuild ix (kids i.succ)
    ∃o∈arcs a,o.src=(finish left).val ∧ o.dst=(start right).val := by
  unfold NativeClippedBoundaryTape.parent NativeOrdinaryAnchorReceipts.register
  split
  next _ bad => rw [stored] at bad;contradiction
  next l0 k0 r0 eq =>
    have eq_ := stored.symm.trans eq
    cases eq_
    dsimp only [Option.elim_some]
    refine ⟨_,List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩,?_,?_⟩
    · exact Vector.getElem_ofFn _
    · exact Vector.getElem_ofFn _

theorem within (a : Member src) (x y) (adj : Adjacent (part a) x y) :
    ∃e∈inventory,e.src=x ∧ e.dst=y := by
  cases eq : a.val.tree with
  | leaf z =>
    change Adjacent (NativeIndexedGroups.rebuild ix a).leaves x y at adj
    rw [NativeIndexedGroups.leaf ix a z eq] at adj
    contradiction
  | join l e r =>
    let kids := member src place H plan price fee cache a l r e eq pre
    have issued := children src place H plan price fee cache a l r e eq pre
    rw [NativeCatalogLeafOrder.flattened cat ix a l r e eq] at adj
    obtain inside|between := separate part ((ix).children a e.height)
      (fun child _ => ⟨_,head (NativeIndexedGroups.rebuild ix child)⟩) adj
    · obtain ⟨child,listed,sub⟩ := inside
      have smaller := (ix).smaller a l r e eq child listed
      exact within child x y sub
    · obtain ⟨u,v,neighbor,atU,atV⟩ := between
      rw [issued] at neighbor
      obtain ⟨i,ui,vi⟩ := fromFn kids neighbor
      obtain ⟨o,listed,src_,dst_⟩ := crossing es q conn s j C pos qp a l r e eq i
      refine ⟨o,List.mem_flatMap.mpr ⟨a,List.mem_attach _ _,listed⟩,?_,?_⟩
      · change _=(finish (NativeIndexedGroups.rebuild ix (kids i.castSucc))).val at src_
        rw [ui] at src_
        exact src_.trans (Option.some.inj ((last _).symm.trans atU))
      · change _=(start (NativeIndexedGroups.rebuild ix (kids i.succ))).val at dst_
        rw [vi] at dst_
        exact dst_.trans (Option.some.inj ((head _).symm.trans atV))
termination_by NativeLevelGroups.size a.val.tree
decreasing_by assumption

theorem covers (span : NativeOrdinarySpanningHeader.Spans es q) (x y)
    (adj : Adjacent (NativeClippedDiscovery.tree es q conn s j C pos qp).leaves x y) :
    ∃e∈inventory,e.src=x ∧ e.dst=y := by
  let root := NativeSubatomBusinessRows.handle es conn s j (LocalCopies.native s .inward)
  obtain ⟨t,one⟩ := NativeClippedRowPayments.single src place H plan price fee cache pre root
    (NativeClippedRowPayments.joinable es q conn s j C pos qp span)
  let ts := NativeClippedDiscovery.ordered es q conn s j C pos qp
  change ts=[t] at one
  have stored : t∈ts := one ▸ List.mem_cons_self
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp stored
  change Adjacent (NativeOrdinaryCappedTree.packed _ _ _ ts).leaves x y at adj
  rw [NativeOrdinaryCappedTree.ordered,one] at adj
  · exact within es q conn s j C pos qp a x y (by simpa only [NativeCatalogLeafOrder.part,List.flatMap_cons,List.flatMap_nil,List.append_nil] using adj)
  · rw [one];exact List.cons_ne_nil _ _

end Actual
end UndirectedSSSP.NativeClippedBoundaryCoverage
