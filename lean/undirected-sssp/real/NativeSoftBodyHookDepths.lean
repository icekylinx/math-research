import NativeSoftBodyCompiledHooks

/-! Every command issued by a retained hook indexes a depth actually
allocated for that chain. Past light exits retain the depth of their
strictly earlier parent in compressed preorder. -/
namespace UndirectedSSSP.NativeSoftBodyHookDepths
open NativeSoftBodyHeavyPaths (build next origin Hook Exit)
open NativeSoftBodyHeavyWidths (widths)
open NativeSoftBodyHeavyRows (Info)
open NativeMemorySparseBody (Body)
open NativeSoftBodyCompiledHooks (commands count)
open NativeSoftBodyPathCursors (Command)
open NativeVirtualRosters (nodeRoster lca)
variable {g : MarkTree.Tree ℝ}

private theorem exits (parent : Vector (Fin n) n) (data : Vector (Info n) n)
    (top : ∀i,parent.get i≤i) (x : Fin n) :
    let tab := build parent data
    ∀e∈(tab.get x).exits,e.depth<(widths tab).get e.chain := by
  let tab := build parent data
  change ∀e∈(tab.get x).exits,e.depth<(widths tab).get e.chain
  apply (measure (fun j : Fin n => j.val)).wf.induction x
  intro x ih e present
  have path := congrArg Hook.exits (NativeSoftBodyHeavyPaths.path parent data top x)
  change (tab.get x).exits=(next parent data x (tab.get (parent.get x))).exits at path
  rw [path] at present
  by_cases root : parent.get x=x
  · simp [next,root,origin] at present
  · have earlier : parent.get x<x := lt_of_le_of_ne (top x) root
    cases heavy : (data.get (parent.get x)).heavy with
    | none => simp [next,root,heavy,origin] at present
    | some h =>
      by_cases chosen : h=x
      · simp only [next,root,heavy,chosen,↓reduceIte] at present
        exact ih _ earlier e present
      · simp only [next,root,heavy,chosen,↓reduceIte,List.mem_cons] at present
        rcases present with rfl|rest
        · exact NativeSoftBodyHeavyWidths.bounded parent data top _
        · exact ih _ earlier e rest

theorem bounded (body : Body g) (i : Fin (count body)) (cmd : Command (count body))
    (sent : cmd∈commands (NativeSoftBodyCompiledHooks.build body) i) :
    cmd.2<(NativeSoftBodyCompiledHooks.build body).widths.get cmd.1 := by
  let parent := body.cache.data.ancestors.parents
  let kids := NativeSoftBodyHeavyRows.children parent
  let data := NativeSoftBodyHeavyRows.sweep kids (List.finRange parent.size)
  let sites := nodeRoster lca body.bases
  have same := congrArg NativeMemoryAffordableIndex.Cache.parents body.cache.indexed
  change parent=(NativeMemoryAssemblyIndex.build body.times sites).pointers at same
  have top (j) : parent.get j≤j := by rw [same];exact NativeMemoryAssemblyIndex.before body.times sites j
  let tab := build parent data
  change cmd∈((tab.get i).chain,(tab.get i).depth)::(tab.get i).exits.map _ at sent
  rcases List.mem_cons.mp sent with rfl|prev
  · exact NativeSoftBodyHeavyWidths.bounded parent data top i
  · obtain ⟨e,mem,rfl⟩ := List.mem_map.mp prev
    exact exits parent data top i e mem

theorem volume (body : Body g) : ((NativeSoftBodyCompiledHooks.build body).widths.toList).sum≤2*body.bases.length :=
  (NativeSoftBodyHeavyWidths.total _).trans (NativeMemorySparseBody.size body)

end UndirectedSSSP.NativeSoftBodyHookDepths
