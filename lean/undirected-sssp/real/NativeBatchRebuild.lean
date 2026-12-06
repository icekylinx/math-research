import NativeBatchedFinish
import NativeRootTips

/-! Rebuild the finite shadow groups from their batched numerical DFS
orders. The optional geometric proof records need not be evaluated to
compute or to recurse through the ordered forest. -/

noncomputable section
set_option maxHeartbeats 1600000
set_option quotPrecheck false
namespace UndirectedSSSP.NativeBatchRebuild
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeMergeHierarchy (Tree Link)
open NativeGroupKeys (Member)
open NativeGroupProjection (address)
open NativeRosterDirectory (Compiled Parent)
open NativeCatalogBoundaries (catalog)
open NativeBatchedFinish (Tables)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s} (q : mask.Quotient) (limit : Nat)
local notation "old" => NativeShadowMerge.records q limit
variable (idx : Compiled (NativeShadowMerge.records q limit)) (data : NativeStoredShadow.Shared q limit) (table : Tables q limit idx data)

def kids (a : Member old) :=
  match a.val.tree with
  | .leaf _ => []
  | .join _ _ _ => NativeBatchedFinish.children q limit idx data table (address old a)

theorem kids_eq (a : Member old) : kids q limit idx data table a=(NativeShadowChildren.packet q limit idx a).kids := by
  unfold kids
  split
  next x read =>
    unfold NativeShadowChildren.packet
    split
    next => rfl
    next _ _ _ wrong => cases read.symm.trans wrong
  next l e r read =>
    rw [NativeBatchedFinish.children_eq q limit idx data table a l r e read,NativeShadowChildren.at_join q limit idx a l r e read]

private theorem scatterMap {h : Nat} {A B : Type*} (f : A→B) (ls : List (Fin h × A)) :
    NativeMergePointers.scatter (ls.map (fun e => (e.1,f e.2)))=(NativeMergePointers.scatter ls).map (Option.map f) := by
  have step (v : Vector (Option A) h) (e : Fin h × A) :
      NativeMergePointers.write (v.map (Option.map f)) (e.1,f e.2)=(NativeMergePointers.write v e).map (Option.map f) := by
    apply Vector.ext
    intro i hi
    let p : Fin h := ⟨i,hi⟩
    change (NativeMergePointers.write _ _).get p=((NativeMergePointers.write v e).map _).get p
    rw [NativeMergePointers.write_read,show ((NativeMergePointers.write v e).map (Option.map f)).get p=_
      from Vector.getElem_map _ p.isLt,show (v.map (Option.map f)).get p=_ from Vector.getElem_map _ p.isLt]
    change (if e.1=p then some (f e.2) else (v.get p).map f)=((NativeMergePointers.write v e).get p).map f
    rw [NativeMergePointers.write_read]
    split <;> rfl
  have loop (xs : List (Fin h × A)) (v : Vector (Option A) h) :
      ((xs.map (fun e => (e.1,f e.2))).foldl NativeMergePointers.write (v.map (Option.map f)))=
        (xs.foldl NativeMergePointers.write v).map (Option.map f) := by
    induction xs generalizing v with
    | nil => rfl
    | cons e xs ih => simp only [List.map_cons,List.foldl_cons,step,ih]
  have blank : (Vector.replicate h (none : Option A)).map (Option.map f)=Vector.replicate h none := by simp
  simpa only [NativeMergePointers.scatter,blank] using loop ls (Vector.replicate h none)

def array (members : List (Member old)) :=
  let assignments := members.map (fun a => (address old a,kids q limit idx data table a))
  (NativeMergePointers.scatter assignments).map (fun o => o.getD [])

theorem array_eq (members : List (Member old)) (all : members=(catalog old).entries.attach) :
    array q limit idx data table members=NativeShadowChildren.arrays q limit idx (NativeShadowChildren.build q limit idx) := by
  subst members
  let writes := NativeShadowChildren.writes q limit idx
  let f := NativeShadowChildren.Packet.kids (M:=Member old) (graph:=NativeSelectedPaths.graph q.numerical) (points:=NativePlanningLegs.points q)
  have agree : ((catalog old).entries.attach.map (fun a => (address old a,kids q limit idx data table a)))=
      writes.map (fun e => (e.1,f e.2)) := by
    simp [writes,NativeShadowChildren.writes,f,kids_eq,List.map_map,Function.comp_def]
  unfold array
  rw [agree]
  dsimp only
  rw [scatterMap]
  simp only [NativeShadowChildren.arrays,NativeShadowChildren.build,Vector.map_map]
  rfl

def assemble (members : List (Member old)) (all : members=(catalog old).entries.attach)
    (roots : List (Member old)) (_rootOrder : roots=NativeShadowRootOrder.roots q limit) :=
  let table_ := array q limit idx data table members
  let index : NativeChildBuckets.Index (catalog old) := ⟨table_,by
    rw [show table_=NativeShadowChildren.arrays q limit idx (NativeShadowChildren.build q limit idx) from array_eq q limit idx data table members all]
    exact (NativeShadowChildren.index q limit idx (NativeShadowChildren.build q limit idx)).proper⟩
  roots.map (NativeIndexedGroups.rebuild index)

theorem assemble_eq (members) (all) (roots) (rootOrder) :
    assemble q limit idx data table members all roots rootOrder=NativeShadowLeafOrder.forest q limit idx (NativeShadowChildren.build q limit idx) := by
  subst roots
  unfold assemble
  simp only [array_eq q limit idx data table members all]
  rfl

end UndirectedSSSP.NativeBatchRebuild
