import NativeOuterScaleOwners
import NativeGraftOuterSupport
import NativeBufferedHostOwners

/-! Every binary fork produced by a buffered DFS comes from one real maximal
catalogue group. A suffix fork has the same owner and covers only the original
ports of that group. The statement concerns the emitted roots and includes
forks inside recursively rebuilt children. -/
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1200000
namespace UndirectedSSSP.NativeBufferedForkCatalogue
open NativeMergeHierarchy (Tree Link)
open NativeForestCatalog (Catalog Member)
open NativeBufferedHostOwners (Tagged erase rebuild)
open NativeChildBuckets (Index)
open NativeLevelGroups (weld bundle size)
open NativeCertificateRestrictions (Node)
variable {n : Nat} {I : Type*} {c : Catalog n I}

def Owner (c : Catalog n I) (key : Nat×Nat) (names : List (Fin n)) : Prop :=
  ∃a : Member c,∃l r e,a.val.tree=.join l e r ∧ (e.height,a.val.node)=key ∧ names⊆a.val.tree.leaves

def Covered (c : Catalog n I) : Tagged n→Prop
  | .leaf _ => True
  | .join l e r => Owner c e.height (l.leaves++r.leaves) ∧ Covered c l ∧ Covered c r

private theorem smaller {key : Nat×Nat} {xs ys : List (Fin n)} (h : Owner c key xs) (sub : ys⊆xs) :
    Owner c key ys := by
  obtain ⟨a,l,r,e,read,tag,saved⟩ := h
  exact ⟨a,l,r,e,read,tag,fun _ h => saved (sub h)⟩

private theorem welded (key : Nat×Nat) (t : Tagged n) (xs : List (Tagged n)) (ok : Covered c t)
    (children : ∀u∈xs,Covered c u) (owner : Owner c key (weld key t xs).leaves) :
    Covered c (weld key t xs) := by
  induction xs generalizing t with
  | nil => exact ok
  | cons u xs ih =>
    exact ⟨owner,ok,ih u (children u List.mem_cons_self)
      (fun v h => children v (List.mem_cons_of_mem u h)) (smaller owner (fun x h => List.mem_append_right _ h))⟩

private theorem bundled (key : Nat×Nat) (x : Fin n) (ts : List (Tagged n))
    (kids : ∀t∈ts,Covered c t) (owner : Owner c key (bundle key (.leaf x) ts).leaves) :
    Covered c (bundle key (.leaf x) ts) := by
  cases ts with
  | nil => trivial
  | cons t ts => exact welded key t ts (kids _ List.mem_cons_self) (fun z h => kids _ (List.mem_cons_of_mem _ h)) owner

private theorem sameNames (index : Index c) (a : Member c) : (rebuild index a).leaves.Perm a.val.tree.leaves := by
  have eq : (erase (rebuild index a)).leaves=(rebuild index a).leaves := by
    simp [erase,NativeGraftSourceMap.leaves]
  rw [←eq,NativeBufferedHostOwners.forgot]
  exact NativeIndexedGroups.leaves ..

theorem generated (index : Index c) (a : Member c) : Covered c (rebuild index a) := by
  cases read : a.val.tree with
  | leaf x => rw [rebuild,read];trivial
  | join l e r =>
    rw [NativeBufferedHostOwners.join_at index a l r e read]
    apply bundled
    · intro t listed
      obtain ⟨kid,seen,rfl⟩ := List.mem_map.mp listed
      exact generated index kid
    · refine ⟨a,l,r,e,read,rfl,?_⟩
      rw [←NativeBufferedHostOwners.join_at index a l r e read]
      exact (sameNames index a).subset
termination_by size a.val.tree
decreasing_by exact index.smaller a l r e read kid seen

theorem node {t : Tagged n} (known : Covered c t) (u : Node t) {l r : Tagged n} {e}
    (read : u.tree=.join l e r) : Owner c e.height u.tree.leaves := by
  induction u with
  | @root t => change t=.join l e r at read;subst t;exact known.1
  | left u ih => exact ih known.2.1 read
  | right u ih => exact ih known.2.2 read

open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
variable {N M : Nat} {es : InputEdges N M ℝ≥0} {s : Fin N} {mask : SourceMask es s}
    (q : mask.Quotient) (limit : Nat)
local notation "rows" => NativeShadowMerge.records q limit
local notation "old" => NativeCatalogBoundaries.catalog rows
local notation "emitted" => NativeBufferedHostOwners.run q limit

private theorem assembled (ready : NativeBufferedForest.Ready rows (NativeShadowGroups.embed q) (NativeShadowGroups.height q limit) (NativeShadowRouting.planning q limit)) (t : Tagged (NativeGraftSourceProgram.oldCount q)) (kept : t∈NativeBufferedHostOwners.assemble q limit ready) : Covered old t := by
  unfold NativeBufferedHostOwners.assemble at kept
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp kept
  exact generated _ a

private theorem complete (t : Tagged (NativeGraftSourceProgram.oldCount q)) (kept : t∈emitted) : Covered old t :=
  assembled q limit _ t kept

theorem actual (t : Tagged (NativeGraftSourceProgram.oldCount q)) (kept : t∈emitted)
    (u : Node t) {l r : Tagged _} {e} (read : u.tree=.join l e r) : Owner old e.height u.tree.leaves :=
  node (complete q limit t kept) u read

private theorem memberTree (xs : List (Tree n I Nat)) (start : Nat) (past : List (NativeGroupRosters.Entry n I))
    (a : NativeGroupRosters.Entry n I) (seen : a∈(NativeForestCatalog.run xs start past).entries) :
    a∈past ∨ ∃t∈xs,∃u : Node t,a.tree=u.tree := by
  induction xs generalizing start past with
  | nil => exact .inl seen
  | cons t xs ih =>
    rcases ih _ _ seen with first|⟨v,kept,u,eq⟩
    · rcases NativeBufferedScaleRead.located a t none start past first with orig|⟨u,eq,_⟩
      · exact .inl orig
      · exact .inr ⟨t,List.mem_cons_self,u,eq⟩
    · exact .inr ⟨v,List.mem_cons_of_mem _ kept,u,eq⟩

private theorem cuts {t : Tree n I Nat} (u : Node t) (ordered : t.Ordered) (high : ∃e∈u.tree.links,0<e.height) :
    u.tree.cutSubtrees (fun h => decide (h<1))⊆t.cutSubtrees (fun h => decide (h<1)) := by
  induction u with
  | root => exact fun _ x => x
  | @left l r e u ih =>
    obtain ⟨z,found,pos⟩ := high
    have hp : e.height≠0 := Nat.ne_of_gt (pos.trans_le (ordered.2.2 z
      (List.mem_append_left _ (NativeLocalShoulders.links u found))))
    intro a seen
    simp only [Tree.cutSubtrees,decide_eq_true_eq,ite_eq_right (by omega : ¬e.height<1),List.mem_append]
    exact .inl (ih ordered.1 ⟨z,found,pos⟩ seen)
  | @right l r e u ih =>
    obtain ⟨z,found,pos⟩ := high
    have hp : e.height≠0 := Nat.ne_of_gt (pos.trans_le (ordered.2.2 z
      (List.mem_append_right _ (NativeLocalShoulders.links u found))))
    intro a seen
    simp only [Tree.cutSubtrees,decide_eq_true_eq,ite_eq_right (by omega : ¬e.height<1),List.mem_append]
    exact .inr (ih ordered.2.1 ⟨z,found,pos⟩ seen)

open NativeShadowSeeds (seed back)
open NativeVariableCenters (Prepared)
variable {q limit}
variable {p : Prepared q (seed q limit) (back q limit)} {index : NativeAtomCapIndex.Compiled q limit}
    {ε : ℝ≥0} (b : NativeAtomBank.Bank q limit p index ε) (eps : 0<ε) (C : Nat) (cp : 0<C)
local notation "baseTrees" => NativeCatalogBoundaries.trees rows
local notation "source" => NativeGraftCombinedForest.tree b
local notation "units" => NativeBufferedScaleSlots.slots b C cp
local notation "unitAt" => NativeBufferedScaleSlots.unit units (NativeBufferedWidths.width index ε)

include eps in
/-- Every positive exterior fork of an emitted clock, including an intermediate
binary suffix, is covered by a genuine source owner at its installed unit. -/
theorem calibrated (t : Tagged (NativeGraftSourceProgram.oldCount q)) (kept : t∈emitted)
    (v : Node t) {L R : Tagged _} {f} (hit : v.tree=.join L f R) (positive : 0<f.height.1) :
    ∃root∈baseTrees,∃h∈NativePreplacementClocks.hosts C cp (source root),
      h.level.now.tape.unit=unitAt f.height.1 f.height.2 ∧
      ∀x∈v.tree.leaves,NativeGraftInnerSources.old q x∈h.source.tree.leaves := by
  obtain ⟨a,l,r,e,raw,tags,names⟩ := actual q limit t kept v hit
  have atHeight : e.height=f.height.1 := congrArg Prod.fst tags
  have ep : 0<e.height := atHeight.symm ▸ positive
  obtain ⟨root,inRoot,h,issued,price,cover⟩ := NativeOuterScaleOwners.actual b C cp eps a raw ep
  obtain ⟨g,used,u,entry⟩ := (memberTree (baseTrees) 0 [] a.val a.property).resolve_left (by simp)
  obtain ⟨k,stored⟩ := (NativeMergeHierarchy.mem_forest _ _).mp used
  let good := NativeIntegerRouting.good rows
  have ordered := NativeIntegerRouting.ordered rows g used
  have present : ∃z∈u.tree.links,0<z.height := by rw [←entry,raw];exact ⟨e,List.mem_cons_self,ep⟩
  have law := NativeGraftCombinedForest.subtree b eps u.tree
    (fun z found => NativeRecordLegs.link q limit k g stored z (NativeLocalShoulders.links u found))
    (u.joined (good.joined k g stored)) (NativeGraftOuterSupport.unique u (good.unique k g stored))
    (fun z hz => List.mem_flatMap.mpr ⟨g,used,cuts u ordered present hz⟩)
  refine ⟨root,inRoot,h,issued,?_,?_⟩
  · simpa only [←tags] using price
  · intro x seen
    apply cover
    rw [entry]
    exact law.contains _ (entry ▸ names seen)

end UndirectedSSSP.NativeBufferedForkCatalogue
