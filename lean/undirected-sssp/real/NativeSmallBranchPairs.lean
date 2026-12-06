import NativeSmallBranchInput
import NativeParallelNames

/-! The rooted auxiliary keeps the cheapest eligible parallel, after
the per-original radial test. Packing each unordered pair transfers the
actual MST, all pivot-deleted branch bounds, and exact distances at
the common root. -/
noncomputable section
namespace UndirectedSSSP.NativeSmallBranchPairs
open scoped NNReal
open NativeSmallBranchInput (Input Step Result)
open LocalArms (Uses)
open OriginalOutput (OriginalWalk IsDistance)
open OriginalSSSP (Edges)
open Bottleneck (Path)
variable {n m h : Nat}

theorem remap (es : Edges n m) {x y : Fin n} {i : Fin m} (hop : Uses es x i y) :
    let r := NativeParallelNames.names es i
    Uses (NativeParallelNames.edges es) x r y ∧ ((NativeParallelNames.edges es).get r).weight≤(es.get i).weight := by
  let r := NativeParallelNames.names es i
  obtain ⟨same,low⟩ := NativeParallelNames.named es i
  have ends := HostReferencePairs.same_ends es ((NativeParallelNames.best es).get r) i same
  obtain ⟨_,read,_,way⟩ := hop
  obtain rfl := Option.some.inj read
  refine ⟨⟨_,rfl,rfl,?_⟩,low⟩
  rw [NativeParallelNames.row]
  rcases ends with ⟨a,b⟩|⟨a,b⟩ <;> rw [a,b]
  · exact way
  · rcases way with ⟨a,b⟩|⟨a,b⟩
    · exact .inr ⟨b,a⟩
    · exact .inl ⟨b,a⟩

private theorem back (es : Edges n m) {x y : Fin n} {i : Fin m}
    (hop : Uses (NativeParallelNames.edges es) x (NativeParallelNames.names es i) y) : Uses es x i y := by
  let r := NativeParallelNames.names es i
  have ends := HostReferencePairs.same_ends es ((NativeParallelNames.best es).get r) i (NativeParallelNames.named es i).1
  obtain ⟨_,read,_,way⟩ := hop
  obtain rfl := Option.some.inj read
  rw [NativeParallelNames.row] at way
  refine ⟨_,rfl,rfl,?_⟩
  rcases ends with ⟨a,b⟩|⟨a,b⟩ <;> rw [a,b] at way
  · exact way
  · rcases way with ⟨a,b⟩|⟨a,b⟩
    · exact .inr ⟨b,a⟩
    · exact .inl ⟨b,a⟩

def pack (P : Input n m h) : Input n (HostReferencePairs.runs P.edges).length h := by
  let ids := NativeParallelNames.names P.edges
  let E := NativeParallelNames.edges P.edges
  let T := P.retained.map ids
  have fwd {u v} {ok : ℝ≥0 → Prop} (down : ∀{a b},a≤b → ok b → ok a) (e : Step P.edges P.retained ok u v) :
      Step E T ok u v := by
    obtain ⟨i,mem,used,cheap⟩ := e
    obtain ⟨hit,pay⟩ := remap P.edges used
    exact ⟨ids i,List.mem_map_of_mem mem,hit,down pay cheap⟩
  refine ⟨E,P.source,T,by simpa [T] using P.count,fun x => (P.reaches x).mono (fwd (fun _ z => z)),?_,?_⟩
  · intro r
    let i := (NativeParallelNames.best P.edges).get r
    have eq : E.get r=P.edges.get i := NativeParallelNames.row P.edges r
    rw [eq]
    exact (P.minimax i).mono (fwd (fun l h => l.trans h))
  · intro x away
    obtain ⟨vs,size,cover⟩ := P.branch x away
    refine ⟨vs,size,fun y path => cover y (path.mono ?_)⟩
    rintro u v ⟨⟨r,stored,uses,_⟩,l,rgt⟩
    obtain ⟨i,mem,rfl⟩ := List.mem_map.mp stored
    exact ⟨⟨i,mem,back P.edges uses,trivial⟩,l,rgt⟩

theorem expand {P : Input n m h} {u v : Fin n} {w : ℝ≥0} (path : OriginalWalk (OriginalSSSP.Graph (pack P).edges) u v w) :
    OriginalWalk (OriginalSSSP.Graph P.edges) u v w := by
  induction path with
  | nil => exact .nil
  | @snoc x y c e i _ hop _ ih =>
    obtain ⟨row,read,cost,ends⟩ := hop
    have identity := (NativeParallelNames.row P.edges i).symm.trans (Option.some.inj read)
    exact .snoc ih ⟨row,congrArg some identity,cost,ends⟩ trivial

theorem shorten {P : Input n m h} {u v : Fin n} {w : ℝ≥0} (path : OriginalWalk (OriginalSSSP.Graph P.edges) u v w) :
    ∃c≤w,OriginalWalk (OriginalSSSP.Graph (pack P).edges) u v c := by
  induction path with
  | nil => exact ⟨0,le_rfl,.nil⟩
  | @snoc x y a b i _ hop _ ih =>
    obtain ⟨c,cheap,old⟩ := ih
    obtain ⟨_,read,price,way⟩ := hop
    obtain rfl := Option.some.inj read
    have edge : Uses P.edges x i y := ⟨_,rfl,rfl,way⟩
    obtain ⟨step,low⟩ := remap P.edges edge
    exact ⟨_,add_le_add cheap (low.trans_eq price),.snoc old step trivial⟩

def unpack (P : Input n m h) (result : Result (pack P)) : Result P where
  labels := result.labels
  exact := by
    intro x
    obtain ⟨path,least⟩ := result.exact x
    refine ⟨expand path,fun w route => ?_⟩
    obtain ⟨c,below,shorter⟩ := shorten route
    exact (least c shorter).trans below

end UndirectedSSSP.NativeSmallBranchPairs
