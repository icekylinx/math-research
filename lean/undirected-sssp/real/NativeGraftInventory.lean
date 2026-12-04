import NativeGraftEnumeration

/-! The callback inventory of the actual memory forest. Every wide-mode
state contributes its one semantic name; numerical shadows and padding
leaves contribute none. No multiplicity bound is supplied by the caller. -/

noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1600000
namespace UndirectedSSSP.NativeGraftInventory
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeWideDefining (Vertex role)
open NativeShadowSeeds (seed back)
open NativeVariableCenters (Prepared)
open NativeAtomBank (Bank)
open NativeGraftedClocks (Zone Root Forest)
open NativeGraftedNames (Book Directory rows labels realPart)
open NativeMemoryGraft (Fees Piece)
open NativeZeroGraft (groups)
open NativeOldFibers (leaves)
open NativeGraftEnumeration
open OrderedCuts (rank)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s} {q : mask.Quotient}
  {limit : Nat} {p : Prepared q (seed q limit) (back q limit)} {index : NativeAtomCapIndex.Compiled q limit}
  {ε : ℝ≥0} {b : Bank q limit p index ε}

theorem row_inventory (r : Root b) :
    ((rows r).map Prod.fst).Perm (r.raw.leaves.filterMap realPart) := by
  have found := scan_inventory Zone.tree labels Zone.site r.shell 0 []
  have original := NativeForestVolume.cut_names (fun h => decide (h<1)) r.raw
  rw [←r.pockets,List.flatMap_map] at original
  have exactly : (groups r.shell).flatMap labels=r.raw.leaves.filterMap realPart := by
    unfold labels
    rw [←List.filterMap_flatMap,original]
  simpa only [rows,List.map_nil,List.append_nil,exactly] using found

theorem row_bound (r : Root b) (e : Vertex q×Nat) (held : e∈rows r) : e.2<rank.lpack r.tree := by
  have found := scan_bound Zone.tree labels Zone.site r.shell 0 [] (by simp) e held
  rw [r.built,NativeGraftRanks.count]
  simpa only [Nat.zero_add] using found

theorem book_inventory (one : Book b) :
    ((leaves one.root.tree).flatMap one.atLeaf).Perm
      ((one.root.raw.leaves.filterMap realPart).map (role q)) := by
  have flat : (leaves one.root.tree).flatMap one.atLeaf=
      (List.finRange (rank.lpack one.root.tree)).flatMap one.names.get := by
    rw [←leaf_indices,List.flatMap_map]
    rfl
  rw [flat,one.stored]
  let key := NativeGraftedNames.destination (q:=q) (rank.lpack one.root.tree)
  have total : ∀e∈rows one.root,∃i,key e=some i := by
    intro e he
    exact ⟨⟨e.2,row_bound one.root e he⟩,dite_eq_left (row_bound one.root e he)⟩
  have buckets := (bucket_inventory key (rows one.root) total).map (fun e => role q e.1)
  have underlying := (row_inventory one.root).map (role q)
  simp only [List.map_flatMap,List.map_map,Function.comp_def] at buckets underlying
  have readRow (i : Fin (rank.lpack one.root.tree)) :
      (NativeGraftedNames.bins one.root).get i=
        ((BusinessIndex.bucketed key (rows one.root)).get i).map (fun e => role q e.1) :=
    Vector.getElem_map _ i.isLt
  rw [show (NativeGraftedNames.bins one.root).get=(fun i =>
    ((BusinessIndex.bucketed key (rows one.root)).get i).map (fun e => role q e.1)) from funext readRow]
  exact buckets.trans underlying

theorem piece_inventory (fees : Fees q ε) (one : Book b) :
    ((leaves (NativeMemoryGraft.install fees one).tree).filterMap
      (NativeMemoryGraft.install fees one).name).Perm
      ((one.root.raw.leaves.filterMap realPart).map (role q)) := by
  have same : (leaves (NativeMemoryGraft.install fees one).tree).filterMap
      (NativeMemoryGraft.install fees one).name=(leaves one.root.tree).flatMap one.atLeaf := by
    change (leaves (NativeCallbackLeaves.output _)).filterMap (NativeCallbackLeaves.name _)=_
    rw [named_output,numbered]
    apply List.flatMap_congr
    intro u _
    rw [Nat.zero_add,NativeMemoryGraft.names_at]
  exact same ▸ book_inventory one

def inventory {N : Nat} (D : NativeMemoryJobs.Forest N) : List (NativeRoles.Address N) :=
  (List.range D.count).flatMap fun i => (leaves (D.trees i)).filterMap (D.names i)

theorem array_indices {X : Type*} (xs : Array X) :
    (List.finRange xs.size).map (fun i => xs[i])=xs.toList :=
  vector_indices (⟨xs,rfl⟩ : Vector X xs.size)

theorem range_indices (h : Nat) : (List.finRange h).map Fin.val=List.range h := by
  apply List.ext_getElem <;> simp

variable {f : Forest b} {d : Directory b f} {fees : Fees q ε}

theorem output_inventory (out : NativeMemoryGraft.Output f d fees) (eps : 0<ε) :
    (inventory (out.forest eps)).Perm
      ((((NativeBufferedForest.run q limit).flatMap NativeMergeHierarchy.Tree.leaves).filterMap realPart).map (role q)) := by
  unfold inventory
  change ((List.range f.roots.size).flatMap _).Perm _
  rw [←range_indices,List.flatMap_map]
  have each (i : Fin f.roots.size) :
      ((leaves ((out.forest eps).trees i.val)).filterMap ((out.forest eps).names i.val)).Perm
        ((f.roots[i].raw.leaves.filterMap realPart).map (role q)) := by
    change ((leaves (NativeMemoryGraft.optTree out.roots[i.val]?)).filterMap
      (NativeMemoryGraft.optName out.roots[i.val]?)).Perm _
    rw [out.get i]
    exact piece_inventory fees (NativeGraftedNames.book f.roots[i])
  have combined := List.Perm.flatMap_left (List.finRange f.roots.size) (fun i _ => each i)
  have original : ((List.finRange f.roots.size).flatMap fun i => f.roots[i].raw.leaves)=
      (NativeBufferedForest.run q limit).flatMap NativeMergeHierarchy.Tree.leaves := by
    have stored := congrArg (List.map Root.raw) (array_indices f.roots)
    simp only [List.map_map,Function.comp_def] at stored
    rw [←List.flatMap_map,stored,f.sources]
  have finish : (List.finRange f.roots.size).flatMap
      (fun i => (f.roots[i].raw.leaves.filterMap realPart).map (role q))=
      ((((NativeBufferedForest.run q limit).flatMap NativeMergeHierarchy.Tree.leaves).filterMap realPart).map (role q)) := by
    rw [←List.map_flatMap,←List.filterMap_flatMap,original]
  exact finish ▸ combined

theorem real_range :
    ((List.finRange _).filterMap (realPart (q:=q))).Perm (List.finRange (4*(8*q.addresses.size))) := by
  have inverse (j) (v : Vertex q) (hit : realPart j=some v) : j=NativeShadowGroups.embed q v := by
    unfold realPart at hit
    cases found : NativeShadowMerge.unnumber q j with
    | inl x => simp only [found] at hit;contradiction
    | inr x =>
      rw [found] at hit
      obtain rfl := Option.some.inj hit
      exact (NativeShadowMerge.number_unnumber q j).symm.trans (congrArg (NativeShadowMerge.number q) found)
  have unique : ((List.finRange _).filterMap (realPart (q:=q))).Nodup :=
    List.Nodup.filterMap (fun x y v hx hy => (inverse x v hx).trans (inverse y v hy).symm) (List.nodup_finRange _)
  apply (List.perm_ext_iff_of_nodup unique (List.nodup_finRange _)).mpr
  intro v
  constructor
  · intro _;exact List.mem_finRange v
  · intro _
    refine List.mem_filterMap.mpr ⟨NativeShadowGroups.embed q v,List.mem_finRange _,?_⟩
    change (match NativeShadowMerge.unnumber q (NativeShadowMerge.number q (.inr v)) with
      | .inl _ => none | .inr y => some y)=some v
    rw [NativeShadowMerge.unnumber_number]

theorem all_names (out : NativeMemoryGraft.Output f d fees) (eps : 0<ε) :
    (inventory (out.forest eps)).Perm ((List.finRange (4*(8*q.addresses.size))).map (role q)) := by
  have emitted := output_inventory out eps
  have numbered := ((NativeBufferedForest.partition q limit).filterMap realPart).trans real_range
  exact emitted.trans (numbered.map (role q))

theorem run_inventory (q : mask.Quotient) (limit : Nat) (ε : ℝ≥0) (eps : 0<ε) :
    (inventory (NativeMemoryGraft.run q limit ε eps)).Perm
      ((List.finRange (4*(8*q.addresses.size))).map (role q)) :=
  all_names (NativeMemoryGraft.compile _ _ _) eps

end UndirectedSSSP.NativeGraftInventory
