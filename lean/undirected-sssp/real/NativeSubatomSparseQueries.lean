import NativeSubatomSparseInput

/-! Retain the exact LCA answer of each actual emitted routing
occurrence. A finite answer is its real bucket ordinal; failure
is observed only at the external boundary. -/
namespace UndirectedSSSP.NativeSubatomSparseQueries
open NativeMergeHierarchy (Link)
open NativeIntegerRouting (Request locate)
open NativeBucketQueries (Ask)
open NativeSparseGroupGraph (Arc requests emit run)
variable {n b v d : Nat} {I D : Type*} [LinearOrder D]
variable (rows : List (Link n I (Fin b))) (embed : Fin v→Fin n) (height : Fin (b+1)→D) (data : Vector (ShadowCompiler.Row (Fin v) D) d)
set_option quotPrecheck false
local notation "qs" => NativePreQueries.queries rows (requests embed data)
local notation "idx" => NativeIntegerRouting.index rows

omit [LinearOrder D] in
theorem observed (q : Ask n b (Fin d)) (mem : q∈qs) : q.tail≠q.head ∧
    ((∃i : Fin b,locate rows q.tail q.head=some i.val ∧ q.cut=i.castSucc) ∨
      (locate rows q.tail q.head=none ∧ q.cut=Fin.last b)) := by
  obtain ⟨r,_,made⟩ := List.mem_filterMap.mp mem
  by_cases same : r.tail=r.head
  · simp [NativePreQueries.ask,same] at made
  · cases found : locate rows r.tail r.head with
    | none =>
      change NativeForestLCA.query idx r.tail r.head=none at found
      simp only [NativePreQueries.ask,same,ite_false,found,Option.some.injEq] at made
      subst q
      exact ⟨same,.inr ⟨found,rfl⟩⟩
    | some k =>
      have fit := NativeIntegerRouting.bounded rows r.tail r.head same k found
      change NativeForestLCA.query idx r.tail r.head=some k at found
      simp only [NativePreQueries.ask,same,ite_false,found,Option.some.injEq] at made
      subst q
      exact ⟨same,.inl ⟨⟨k,fit⟩,found,Fin.ext (Nat.min_eq_left fit.le)⟩⟩

theorem original (a : Arc rows d) (mem : a∈run rows embed height data) :
    ∃q∈qs,q.id=a.id ∧ q.cut=a.boundary := by
  obtain ⟨q,seen,made⟩ := List.mem_filterMap.mp mem
  obtain ⟨u,z,L,R,_,_,_,_⟩ := NativeGroupMatch.complete rows (requests embed data) (NativeSparseGroupGraph.numbered embed data) q seen
  by_cases cheap : (data.get q.id).cost<height q.cut
  · by_cases same : NativeGroupProjection.address rows u=NativeGroupProjection.address rows z
    · simp [emit,cheap,L,R,same] at made
    · simp only [emit,cheap,ite_true,L,R,same,ite_false,Option.some.injEq] at made
      subst a
      exact ⟨q,seen,rfl,rfl⟩
  · simp [emit,cheap] at made

theorem landing (a : Arc rows d) (mem : a∈run rows embed height data) :
    let x := embed (data.get a.id).tail
    let y := embed (data.get a.id).head
    x≠y ∧ ((∃i : Fin b,locate rows x y=some i.val ∧ a.boundary=i.castSucc) ∨ (locate rows x y=none ∧ a.boundary=Fin.last b)) := by
  obtain ⟨q,seen,id,cut⟩ := original rows embed height data a mem
  obtain ⟨l,r⟩ := NativeSparseGroupGraph.query_origin rows embed data q seen
  have read := observed rows embed data q seen
  simpa only [l,r,id,cut] using read

end UndirectedSSSP.NativeSubatomSparseQueries
