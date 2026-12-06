import NativePairJoin
import NativeMergePointers

/-! Scatter sparse batch-join answers into the original request IDs.
Only the actual request range is initialized. -/
noncomputable section
namespace UndirectedSSSP.NativePairJoinIndex
open NativePairJoin (Entry Consistent)
variable {h n d : Nat} {A : Type*}

def build (es : List (Entry h n A (Fin d))) := NativeMergePointers.scatter (NativePairJoin.run es).1

theorem read (es : List (Entry h n A (Fin d))) (coherent : Consistent es)
    (req : Entry h n A (Fin d)) (present : req∈es) (q : Fin d) (tag : req.payload=.inr q)
    (binding : Entry h n A (Fin d)) (bound : binding∈es) (a : A) (value : binding.payload=.inl a)
    (same : req.key=binding.key)
    (unique : ∀e∈es,e.payload=.inr q → e.key=req.key) : (build es).get q=some a := by
  apply NativeMergePointers.scatter_read
  · exact NativePairJoin.hit es coherent req present q tag binding bound a value same
  · intro v output
    obtain ⟨e,atE,query,f,atF,bind,key⟩ := NativePairJoin.origin es q v output
    exact coherent f atF binding bound v a bind value
      (key.symm.trans ((unique e atE query).trans same))

theorem output_count (es : List (Entry h n A (Fin d))) : (NativePairJoin.run es).1.length≤es.length := by
  have one (g : BodyRootVolume.Run (Entry h n A (Fin d))) :
      (NativePairJoin.finish g).1.length≤g.members.length := by
    dsimp only [NativePairJoin.finish]
    split
    · exact Nat.zero_le _
    · exact List.length_filterMap_le _ _
  have loop (gs : List (BodyRootVolume.Run (Entry h n A (Fin d)))) :
      (gs.flatMap (fun g => (NativePairJoin.finish g).1)).length≤(gs.map (fun g => g.members.length)).sum := by
    induction gs with
    | nil => rfl
    | cons g gs ih =>
      have bound := one g
      simp only [List.flatMap_cons,List.length_append,List.map_cons,List.sum_cons]
      omega
  simpa only [NativePairJoin.run,List.flatMap_map,Function.comp_def,NativePairGroups.volume] using
    loop (NativePairGroups.groups Entry.key es)

theorem cells (es : List (Entry h n A (Fin d))) :
    d+(NativePairJoin.run es).2+(NativePairJoin.run es).1.length≤d+3*es.length := by
  have reads := NativePairJoin.work es
  have writes := output_count es
  omega

end UndirectedSSSP.NativePairJoinIndex
