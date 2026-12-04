import NativeIntegerMerge

/-! Count the parent arcs in the actual immutable-tree merge interpreter.
Its two searches and ranked union are the same operations as the amortized
union-find stream; tree records do not introduce an additional search. -/
namespace UndirectedSSSP.NativeMergeCost
open NativeMergeHierarchy (Link State Valid measuredStep step)
variable {n : Nat} {I W : Type*}

def run (s : State n I W) : List (Link n I W) → State n I W × Nat
  | [] => (s,0)
  | e::es =>
    let one := measuredStep s e
    let rest := run one.1 es
    (rest.1,one.2+rest.2)

def operations (es : List (Link n I W)) : List (RankedUnionFind.Operation n) :=
  es.map (fun e => .unite e.tail e.head)

theorem state (s : State n I W) (es : List (Link n I W)) :
    (run s es).1=es.foldl step s := by
  induction es generalizing s with
  | nil => rfl
  | cons e es ih => exact ih (measuredStep s e).1

theorem simulation (s : State n I W) (good : Valid s) (es : List (Link n I W)) :
    ((run s es).1.uf,(run s es).2)=RankedUnionFind.run s.uf (operations es) := by
  induction es generalizing s with
  | nil => rfl
  | cons e es ih =>
    have next := NativeMergeHierarchy.step_union_find s good e
    have tail := ih (step s e) (NativeMergeHierarchy.step_valid s good e)
    have left := congrArg Prod.fst tail
    have right := congrArg Prod.snd tail
    dsimp only at left right
    change ((run (step s e) es).1.uf,
      (measuredStep s e).2+(run (step s e) es).2)=
        ((RankedUnionFind.run (RankedUnionFind.perform s.uf (.unite e.tail e.head)).1
          (operations es)).1,
         (RankedUnionFind.perform s.uf (.unite e.tail e.head)).2+
         (RankedUnionFind.run (RankedUnionFind.perform s.uf (.unite e.tail e.head)).1
          (operations es)).2)
    rw [left,right,next]
    rfl

def build (es : List (Link n I W)) := run (NativeMergeHierarchy.initial n) es

theorem exact (es : List (Link n I W)) : (build es).1=NativeMergeHierarchy.build es :=
  state _ es

theorem parent_reads (es : List (Link n I W)) :
    (build es).2≤8*es.length+n*(Accounting.L n+3) := by
  have same := congrArg Prod.snd (simulation (NativeMergeHierarchy.initial n)
    (NativeMergeHierarchy.initial_valid n) es)
  have bound := RankedUnionFind.stream_cost n (operations es)
  change (build es).2=_ at same
  rw [same]
  simpa only [operations,List.length_map,NativeMergeHierarchy.initial] using bound

theorem bucket_reads {b : Nat} (heights : Vector W b) (es : List (Link n I (Fin b))) :
    (build (NativeIntegerMerge.ordered heights es)).2≤8*es.length+n*(Accounting.L n+3) := by
  have bound := parent_reads (NativeIntegerMerge.ordered heights es)
  rwa [NativeIntegerMerge.count] at bound

end UndirectedSSSP.NativeMergeCost
