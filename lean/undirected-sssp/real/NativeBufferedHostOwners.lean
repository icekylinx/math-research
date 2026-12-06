import NativeBufferedForest
import NativeGraftSourceMap

/-! Preserve the original scale owner when the buffered DFS order is
expanded into binary forks. Every fork of a multi-child bundle reads
the same native catalogue slot, including proper suffixes of its
ordered child list. -/
noncomputable section
set_option quotPrecheck false
namespace UndirectedSSSP.NativeBufferedHostOwners
open NativeMergeHierarchy (Tree Link)
open NativeForestCatalog (Catalog Member)
open NativeChildBuckets (Index)
open NativeLevelGroups (bundle weld size)
variable {n : Nat} {I : Type*} {c : Catalog n I}

abbrev Tagged (n : Nat) := Tree n Unit (Nat×Nat)

def erase (t : Tagged n) : Tree n Unit Nat :=
  NativeGraftSourceMap.map id (fun _ => ()) (fun e => e.height.1) t

private theorem first (t : Tagged n) : NativeLevelGroups.first (erase t)=NativeLevelGroups.first t := by
  induction t with
  | leaf => rfl
  | join l e r il ir => exact il

private theorem joined (h : Nat×Nat) (l r : Tagged n) :
    erase (NativeLevelGroups.join h l r)=NativeLevelGroups.join h.1 (erase l) (erase r) := by
  simp only [erase,NativeLevelGroups.join,NativeGraftSourceMap.map,NativeGraftSourceMap.edge,id_eq]
  rw [show NativeLevelGroups.first (NativeGraftSourceMap.map id (fun _ => ()) (fun e => e.height.1) l)=_ from first l,
    show NativeLevelGroups.first (NativeGraftSourceMap.map id (fun _ => ()) (fun e => e.height.1) r)=_ from first r]

private theorem welded (h : Nat×Nat) (t : Tagged n) (xs : List (Tagged n)) :
    erase (weld h t xs)=weld h.1 (erase t) (xs.map erase) := by
  induction xs generalizing t with
  | nil => rfl
  | cons u xs ih => simp only [weld,joined,List.map_cons,ih]

private theorem bundled (h : Nat×Nat) (t : Tagged n) (xs : List (Tagged n)) :
    erase (bundle h t xs)=bundle h.1 (erase t) (xs.map erase) := by
  cases xs with
  | nil => rfl
  | cons u xs => exact welded h u xs

def rebuild (index : Index c) (a : Member c) : Tagged n :=
  match _atTree : a.val.tree with
  | .leaf x => .leaf x
  | .join _l e _r =>
    let ts := (index.children a e.height).attach.map (fun x => rebuild index x.val)
    bundle (e.height,a.val.node) (.leaf e.tail) ts
termination_by size a.val.tree
decreasing_by exact index.smaller a _l _r e _atTree x.val x.property

theorem forgot (index : Index c) (a : Member c) : erase (rebuild index a)=NativeIndexedGroups.rebuild index a := by
  cases atTree : a.val.tree with
  | leaf x => rw [rebuild,atTree,NativeIndexedGroups.leaf index a x atTree];rfl
  | join l e r =>
    rw [rebuild,atTree,NativeIndexedGroups.join index a l r e atTree,bundled]
    congr 1
    rw [List.map_map]
    apply List.map_congr_left
    intro child _
    exact forgot index child.val
termination_by size a.val.tree
decreasing_by exact index.smaller a l r e atTree child.val child.property

theorem join_at (index : Index c) (a : Member c) (l r : Tree n I Nat) (e : Link n I Nat)
    (read : a.val.tree=.join l e r) :
    rebuild index a=bundle (e.height,a.val.node) (.leaf e.tail) ((index.children a e.height).map (rebuild index)) := by
  rw [rebuild,read]
  apply congrArg (bundle (e.height,a.val.node) (.leaf e.tail))
  simpa only [List.map_map,Function.comp_def] using
    congrArg (List.map (rebuild index)) (List.attach_map_subtype_val (index.children a e.height))

open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
variable {N M : Nat} {es : InputEdges N M ℝ≥0} {s : Fin N} {mask : SourceMask es s}
  (q : mask.Quotient) (limit : Nat)
local notation "rows" => NativeShadowMerge.records q limit
local notation "π" => NativeShadowGroups.embed q
local notation "scale" => NativeShadowGroups.height q limit
local notation "plan" => NativeShadowRouting.planning q limit

def assemble (ready : NativeBufferedForest.Ready rows π scale plan) :=
  let table : NativeBatchedFinish.Tables q limit ready.idx ready.data :=
    ⟨ready.edges,ready.seeds,ready.retained,ready.located⟩
  let kids := NativeBatchRebuild.array q limit ready.idx ready.data table ready.members
  let index : Index (NativeCatalogBoundaries.catalog rows) := ⟨kids,by
    rw [show kids=NativeShadowChildren.arrays q limit ready.idx (NativeShadowChildren.build q limit ready.idx) from
      NativeBatchRebuild.array_eq q limit ready.idx ready.data table ready.members ready.roster]
    exact (NativeShadowChildren.index q limit ready.idx (NativeShadowChildren.build q limit ready.idx)).proper⟩
  ready.roots.map (rebuild index)

theorem assembled (ready : NativeBufferedForest.Ready rows π scale plan) :
    (assemble q limit ready).map erase=NativeBufferedForest.rebuild q limit ready := by
  unfold assemble NativeBufferedForest.rebuild NativeBatchRebuild.assemble
  simp only [List.map_map,Function.comp_def,forgot]

def run :=
  let rs := NativeShadowRun.records q limit
  let window := NativeGateIndex.table q limit
  let height := NativeBufferedForest.prices q limit window
  have recorded : rs=rows := NativeShadowRun.exact q limit
  have heq : height=scale := rfl
  let ready := NativeBufferedForest.prepare rs π height plan (by rw [recorded,heq];exact NativeShadowGroups.acyclic q limit)
  let identical := congrArg₂ (fun xs levels => NativeBufferedForest.Ready xs π levels plan) recorded heq
  assemble q limit (cast identical ready)

theorem actual : (run q limit).map erase=NativeBufferedForest.run q limit :=
  assembled q limit _

end UndirectedSSSP.NativeBufferedHostOwners
