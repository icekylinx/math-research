import NativeBufferedMeet
import NativeBufferedHostOwners
import NativeGraftCombinedForest

/-! Resolve a pair of portals in distinct actual children to the numeric
address used by the exterior quotation reader. -/
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 300000
namespace UndirectedSSSP.NativeBufferedOwnerChain
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupKeys (Member)
open NativeGroupProjection (address)
open NativeBufferedMeet (Meet)
open NativeBufferedHostOwners (rebuild Tagged)
open NativeMergeHierarchy (Tree)
variable {n m : Nat} {s : Fin n} {es : InputEdges n m ℝ≥0} {mask : SourceMask es s}
    (q : mask.Quotient) (limit : Nat)
local notation "rows" => NativeShadowMerge.records q limit
local notation "idx" => NativeRosterDirectory.build rows
local notation "bank" => NativeShadowChildren.build q limit idx
local notation "kids" => NativeShadowChildren.index q limit idx bank
local notation "make" => rebuild kids
local notation "N" => NativeGraftSourceProgram.oldCount q
local notation "roots" => NativeShadowRootOrder.roots q limit

private theorem index_eq {v : Nat} {I : Type*} {c : NativeForestCatalog.Catalog v I}
    (a b : NativeChildBuckets.Index c) (h : a.table=b.table) : a=b := by
  cases a
  cases b
  congr

private theorem canonical (ready : NativeBufferedForest.Ready rows (NativeShadowGroups.embed q)
    (NativeShadowGroups.height q limit) (NativeShadowRouting.planning q limit)) :
    NativeBufferedHostOwners.assemble q limit ready=(roots).map make := by
  let table : NativeBatchedFinish.Tables q limit ready.idx ready.data :=
    ⟨ready.edges,ready.seeds,ready.retained,ready.located⟩
  have eq := NativeBatchRebuild.array_eq q limit ready.idx ready.data table ready.members ready.roster
  let ix : NativeChildBuckets.Index (NativeCatalogBoundaries.catalog rows) :=
    ⟨NativeBatchRebuild.array q limit ready.idx ready.data table ready.members,by
      rw [eq]
      exact (NativeShadowChildren.index q limit ready.idx (NativeShadowChildren.build q limit ready.idx)).proper⟩
  have converted : ix=NativeShadowChildren.index q limit ready.idx (NativeShadowChildren.build q limit ready.idx) :=
    index_eq _ _ eq
  have chosen : ready.idx=idx := by
    rcases ready.idx with ⟨data,back,stored,inverse⟩
    subst data
    subst back
    rfl
  have ordered : ready.roots=roots := ready.sorted (NativeShadowGroups.acyclic q limit)
  change ready.roots.map (rebuild ix)=_
  rw [converted,ordered]
  exact congrArg (fun ix : NativeRosterDirectory.Compiled rows => (roots).map
    (rebuild (NativeShadowChildren.index q limit ix (NativeShadowChildren.build q limit ix)))) chosen

theorem emitted : NativeBufferedHostOwners.run q limit=(roots).map make := canonical q limit _

private theorem sameNames (a : Member rows) : (make a).leaves.Perm a.val.tree.leaves := by
  have eq : (NativeBufferedHostOwners.erase (make a)).leaves=(make a).leaves := by
    simp [NativeBufferedHostOwners.erase,NativeGraftSourceMap.leaves]
  rw [←eq,NativeBufferedHostOwners.forgot]
  exact NativeIndexedGroups.leaves ..

variable (g : Member (NativeShadowMerge.records q limit)) (l r : NativeRecordLegs.Outer q)
    (e : NativeGraftCombinedForest.Edge q) (fork : g.val.tree=.join l e r)
local notation "plan" => NativeShadowFinish.build q limit idx g l r e fork
local notation "layout" => NativeRosterFinish.directory rows idx g l r e fork
local notation "roster" => (idx).kids (address rows g)
local notation "d" => ((idx).data.get (address rows g)).size
local notation "region" => fun i => ((layout).children ((plan).order.get i).1).tree.leaves

theorem at_group (i j : Fin (d-1+1)) (different : i≠j) (x y : Fin N) (hx : x∈region i) (hy : y∈region j) :
    Meet (make g) x y (address rows g).val := by
  let a := fun k => (roster).get (NativeFinishRoster.child plan k)
  have order := NativeShadowChildren.exact q limit idx g bank l r e fork
  change (kids).children g e.height=_ at order
  have listed (k) : a k∈(kids).children g e.height := by
    rw [order]
    change (roster).get (NativeFinishRoster.child plan k)∈_
    rw [←NativeFinishRoster.at_position plan roster k]
    exact List.getElem_mem ..
  have member (k) (z : Fin N) (hz : z∈region k) : z∈(make (a k)).leaves := by
    apply (sameNames q limit (a k)).mem_iff.mpr
    exact (congrArg Tree.leaves ((layout).child_tree ((plan).order.get k).1)) ▸ hz
  have distinct : a i≠a j := by
    intro same
    have first := (NativeRosterFinish.lookup_at rows idx (address rows g) (a i) (NativeFinishRoster.child plan i)).mpr rfl
    have last := (NativeRosterFinish.lookup_at rows idx (address rows g) (a i) (NativeFinishRoster.child plan j)).mpr same
    exact different (NativeFinishRoster.injective plan (Option.some.inj (first.symm.trans last)))
  rw [NativeBufferedHostOwners.join_at kids g l r e fork]
  exact NativeBufferedMeet.across make (e.height,g.val.node) _ _ (listed i) (listed j) distinct
    (member i x hx) (member j y hy)

include fork in
private theorem parent_lift (a : Member rows) (up : a.val.parent=some (g.val.node,e.height)) {x y : Fin N} {h : Nat}
    (meet : Meet (make a) x y h) : Meet (make g) x y h := by
  have parent := (NativeRosterChildren.parent_group rows a g l r e fork).mpr up
  have stored := (NativeRosterDirectory.listed rows (address rows g) a).mpr parent
  have seen : a∈(roster).toList := Array.mem_toList_iff.mpr stored
  have present := (NativeFinishRoster.perm plan (NativeRosterFinish.size_positive rows idx g l r e fork) roster).mem_iff.mpr seen
  have order := NativeShadowChildren.exact q limit idx g bank l r e fork
  change (kids).children g e.height=_ at order
  rw [NativeBufferedHostOwners.join_at kids g l r e fork]
  exact NativeBufferedMeet.lift make _ _ _ (order.symm ▸ present) meet

theorem at_root (a : Member rows) {x y : Fin N} {h : Nat} (meet : Meet (make a) x y h) :
    ∃t∈NativeBufferedHostOwners.run q limit,Meet t x y h := by
  generalize bound : a.val.node=k
  induction k using Nat.strong_induction_on generalizing a with
  | ind k ih =>
    cases up : a.val.parent with
    | none =>
      rw [emitted]
      exact ⟨make a,List.mem_map_of_mem ((NativeShadowRootOrder.root_iff q limit a).mpr up),meet⟩
    | some p =>
      obtain ⟨g,atG,l,e,r,fork,height⟩ := NativeGroupParents.exists_parent rows a p up
      have linked : a.val.parent=some (g.val.node,e.height) := by rw [atG,height];exact up
      have smaller : g.val.node<k := by
        rw [atG,←bound]
        exact (NativeCatalogBoundaries.catalog rows).parents a.val a.property p up
      exact ih g.val.node smaller g (parent_lift q limit g l r e fork a linked meet) rfl

theorem vectorNames {I : Type} {m : Nat} (ts : List (Tree m I Nat)) :
    NativeForestLCA.names ts.toArray.toVector=ts.flatMap Tree.leaves := by
  have vec {k : Nat} (v : Vector (Tree m I Nat) k) : NativeForestLCA.names v=v.toList.flatMap Tree.leaves := by
    have eq : (List.finRange k).map v.get=v.toList := by
      apply List.ext_getElem
      · simp
      · intro j h h'
        simp
        rfl
    simpa only [NativeForestLCA.names,List.flatMap_map,Function.comp_def] using congrArg (List.flatMap Tree.leaves) eq
  simpa using vec ts.toArray.toVector

end UndirectedSSSP.NativeBufferedOwnerChain
