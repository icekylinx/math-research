import NativeSparseGroupGraph

/-! Completeness at the physical LCA, including the final interroot
boundary. Every strictly cheap nontrivial input occurrence is retained
with its original ID, endpoints and the two distinct catalog pointers. -/

noncomputable section
namespace UndirectedSSSP.NativeSparseComplete
open NativeMergeHierarchy (Link Class)
open NativeSparseGroupGraph (Arc run requests)
open NativeBucketQueries (Ask)
open NativeIntegerRouting (Request locate)
open NativeCatalogBoundaries (cut)
open NativeGroupProjection (address)
variable {n v b d : Nat} {I W : Type*} [LinearOrder W]
variable (rows : List (Link n I (Fin b)))

def boundary (x y : Fin n) : Fin (b+1) :=
  ((locate rows x y).map (fun h => NativeIntegerRouting.boundary h b)).getD (Fin.last b)

theorem separate (x y : Fin n) (different : x≠y) :
    ¬Class (NativeIntegerRouting.state rows) (·<(boundary rows x y).val) x y := by
  cases h : locate rows x y with
  | none =>
    exact NativeIntegerRouting.outside rows _ (fun a b => a.trans_lt b) x y different h
  | some i =>
    have small := NativeIntegerRouting.bounded rows x y different i h
    have range : (boundary rows x y).val=i := by simp [boundary,h,NativeIntegerRouting.boundary,Nat.min_eq_left small.le]
    rw [range]
    exact (NativeIntegerRouting.meeting rows x y different i h).1

def request (embed : Fin v→Fin n) (data : Vector (ShadowCompiler.Row (Fin v) W) d) (i : Fin d) : Request n (Fin d) :=
  ⟨i,embed (data.get i).tail,embed (data.get i).head⟩

theorem query (r : Request n (Fin d)) (different : r.tail≠r.head) :
    NativePreQueries.ask (NativeIntegerRouting.index rows) r=
      some (⟨r.id,boundary rows r.tail r.head,r.tail,r.head⟩ : Ask n b (Fin d)) := by
  cases found : locate rows r.tail r.head with
  | none => simp [NativePreQueries.ask,different,boundary,NativeIntegerRouting.locate] at found ⊢;simp [found];rfl
  | some h => simp [NativePreQueries.ask,different,boundary,NativeIntegerRouting.locate] at found ⊢;simp [found]

variable (embed : Fin v→Fin n) (heights : Fin (b+1)→W) (data : Vector (ShadowCompiler.Row (Fin v) W) d)

theorem retained (i : Fin d) (different : embed (data.get i).tail≠embed (data.get i).head)
    (cheap : (data.get i).cost<heights (boundary rows (embed (data.get i).tail) (embed (data.get i).head))) :
    ∃a∈run rows embed heights data,a.id=i ∧ a.boundary=boundary rows (embed (data.get i).tail) (embed (data.get i).head) := by
  let r := request embed data i
  let h := boundary rows r.tail r.head
  let item : Ask n b (Fin d) := ⟨i,h,r.tail,r.head⟩
  let rs := requests embed data
  let qs := NativePreQueries.queries rows rs
  have seen : r∈rs := List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩
  have asked : item∈qs := List.mem_filterMap.mpr ⟨r,seen,query rows r different⟩
  obtain ⟨a,z,atA,atZ,ac,zc,ax,zy⟩ := NativeGroupMatch.complete rows rs (NativeSparseGroupGraph.numbered embed data) item asked
  have apart : address rows a≠address rows z := by
    intro equal
    have same := NativeGroupProjection.address_injective rows equal
    apply separate rows r.tail r.head different
    exact (NativeGroupProjection.same_class rows qs item.cut item.tail item.head a z ac zc ax zy).mp same
  refine ⟨⟨i,h,a,z⟩,List.mem_filterMap.mpr ⟨item,asked,?_⟩,rfl,rfl⟩
  have low : (data.get item.id).cost<heights item.cut := cheap
  dsimp only [rs] at atA atZ
  simp only [NativeSparseGroupGraph.emit,ite_eq_left low,atA,atZ,ite_eq_right apart]
  rfl

end UndirectedSSSP.NativeSparseComplete
