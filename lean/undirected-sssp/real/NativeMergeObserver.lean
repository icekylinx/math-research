import NativeMergeHierarchy

/-! Interleave actual component observations with the ordered merge
stream. Observations compress parent paths, retain the two integer roots,
and do not rebuild a cut index or scan a component's vertices. -/
namespace UndirectedSSSP.NativeMergeObserver
open NativeMergeHierarchy (Tree Link State Valid History query)
variable {n : Nat} {I W Q : Type*}

structure Inspection (n : Nat) (I W : Type*) where
  state : State n I W
  left : Fin n
  right : Fin n
  reads : Nat

def inspect (s : State n I W) (x y : Fin n) : Inspection n I W :=
  let a := query s x
  let b := query a.1 y
  ⟨b.1,a.2.1,b.2.1,a.2.2+b.2.2⟩

theorem inspect_valid (s : State n I W) (good : Valid s) (x y : Fin n) : Valid (inspect s x y).state :=
  NativeMergeHierarchy.query_valid _ (NativeMergeHierarchy.query_valid s good x) y

theorem inspect_exact (s : State n I W) (good : Valid s) (x y : Fin n) :
    (inspect s x y).left=(inspect s x y).right ↔ NativeMergeHierarchy.Class s (fun _ => True) x y := by
  change (query s x).2.1=(query (query s x).1 y).2.1 ↔ _
  rw [NativeMergeHierarchy.query_keeps]
  exact NativeMergeHierarchy.query_same s good x y

theorem inspect_trees (s : State n I W) (x y : Fin n) : (inspect s x y).state.trees=s.trees := rfl

theorem inspect_simulation (s : State n I W) (x y : Fin n) :
    ((inspect s x y).state.uf,(inspect s x y).reads)=RankedUnionFind.run s.uf [.find x,.find y] := by
  simp only [inspect,query,RankedUnionFind.run,RankedUnionFind.perform,Nat.add_zero,State.compress]

inductive Event (n : Nat) (I W Q : Type*)
  | link (row : Link n I W)
  | inspect (id : Q) (left right : Fin n)

structure Report (n : Nat) (Q : Type*) where
  id : Q
  left : Fin n
  right : Fin n

structure Result (n : Nat) (I W Q : Type*) where
  state : State n I W
  reports : List (Report n Q)
  reads : Nat

def run (s : State n I W) : List (Event n I W Q) → Result n I W Q
  | [] => ⟨s,[],0⟩
  | .link e::rest =>
    let one := NativeMergeHierarchy.measuredStep s e
    let tail := run one.1 rest
    ⟨tail.state,tail.reports,one.2+tail.reads⟩
  | .inspect id x y::rest =>
    let one := inspect s x y
    let tail := run one.state rest
    ⟨tail.state,⟨id,one.left,one.right⟩::tail.reports,one.reads+tail.reads⟩

def commands : Event n I W Q → List (RankedUnionFind.Operation n)
  | .link e => [.unite e.tail e.head]
  | .inspect _ x y => [.find x,.find y]

def links (es : List (Event n I W Q)) : List (Link n I W) :=
  es.filterMap (fun e => match e with | .link e => some e | .inspect _ _ _ => none)

theorem uf_append (s : RankedUnionFind.State n) (a b : List (RankedUnionFind.Operation n)) :
    RankedUnionFind.run s (a++b)=
      let first := RankedUnionFind.run s a
      let last := RankedUnionFind.run first.1 b
      (last.1,first.2+last.2) := by
  induction a generalizing s with
  | nil => simp [RankedUnionFind.run]
  | cons op rest ih => simp [RankedUnionFind.run,ih,Nat.add_assoc]

theorem simulation (s : State n I W) (good : Valid s) (es : List (Event n I W Q)) :
    ((run s es).state.uf,(run s es).reads)=RankedUnionFind.run s.uf (es.flatMap commands) := by
  induction es generalizing s with
  | nil => rfl
  | cons op rest ih =>
    cases op with
    | link e =>
      have tail := ih (NativeMergeHierarchy.step s e) (NativeMergeHierarchy.step_valid s good e)
      have left := congrArg Prod.fst tail
      have right := congrArg Prod.snd tail
      dsimp only at left right
      simp only [List.flatMap_cons,commands,List.singleton_append,RankedUnionFind.run]
      change ((run (NativeMergeHierarchy.step s e) rest).state.uf,
        (NativeMergeHierarchy.measuredStep s e).2+(run (NativeMergeHierarchy.step s e) rest).reads)=_
      rw [left,right,NativeMergeHierarchy.step_union_find s good e]
      rfl
    | inspect id x y =>
      have tail := ih (inspect s x y).state (inspect_valid s good x y)
      have left := congrArg Prod.fst tail
      have right := congrArg Prod.snd tail
      have one := inspect_simulation s x y
      have first := congrArg Prod.fst one
      have cost := congrArg Prod.snd one
      dsimp only at left right first cost
      simp only [List.flatMap_cons,uf_append]
      change ((run (inspect s x y).state rest).state.uf,
        (inspect s x y).reads+(run (inspect s x y).state rest).reads)=_
      rw [left,right,first,cost]
      rfl

theorem parent_reads (es : List (Event n I W Q)) :
    (run (NativeMergeHierarchy.initial n) es).reads≤8*(es.flatMap commands).length+n*(Accounting.L n+3) := by
  have same := congrArg Prod.snd (simulation (NativeMergeHierarchy.initial n) (NativeMergeHierarchy.initial_valid n) es)
  dsimp only at same
  rw [same]
  exact RankedUnionFind.stream_cost n _

theorem command_count (es : List (Event n I W Q)) : (es.flatMap commands).length≤2*es.length := by
  induction es with
  | nil => simp
  | cons e es ih => cases e <;> simp only [List.flatMap_cons,List.length_append,commands,List.length_cons,
      List.length_nil,Nat.mul_succ] <;> omega

theorem linear_queries (es : List (Event n I W Q)) :
    (run (NativeMergeHierarchy.initial n) es).reads≤16*es.length+n*(Accounting.L n+3) := by
  have := parent_reads es
  have := command_count es
  omega

section Ordered
variable [LinearOrder W]

theorem inspect_history {s : State n I W} {past : List (Link n I W)} (old : History s past) (x y : Fin n) :
    History (inspect s x y).state past := NativeMergeHierarchy.query_history (NativeMergeHierarchy.query_history old x) y

theorem history (s : State n I W) (past : List (Link n I W)) (old : History s past)
    (es : List (Event n I W Q)) (sorted : (links es).Pairwise (fun a b => a.height≤b.height))
    (before : ∀ a∈past,∀ b∈links es,a.height≤b.height) :
    History (run s es).state ((links es).reverse++past) := by
  induction es generalizing s past with
  | nil => exact old
  | cons op rest ih =>
    cases op with
    | link e =>
      change (e::links rest).Pairwise _ at sorted
      obtain ⟨first,tail⟩ := List.pairwise_cons.mp sorted
      have next := NativeMergeHierarchy.extend_history old e (fun a mem => before a mem e List.mem_cons_self)
      have more := ih (NativeMergeHierarchy.step s e) (e::past) next tail (by
        intro a mem b inB
        rcases List.mem_cons.mp mem with rfl|prior
        · exact first b inB
        · exact before a prior b (List.mem_cons_of_mem _ inB))
      change History (run (NativeMergeHierarchy.step s e) rest).state ((e::links rest).reverse++past)
      simpa only [List.reverse_cons,List.append_assoc,List.singleton_append] using more
    | inspect id x y => exact ih (inspect s x y).state past (inspect_history old x y) sorted before

theorem observed (es : List (Event n I W Q)) (sorted : (links es).Pairwise (fun a b => a.height≤b.height))
    (x y : Fin n) :
    let state := (run (NativeMergeHierarchy.initial n) es).state
    (inspect state x y).left=(inspect state x y).right ↔
      Bottleneck.Path (NativeMergeHierarchy.Arc (links es) (fun _ => True)) x y := by
  have log := history (NativeMergeHierarchy.initial n) [] (NativeMergeHierarchy.initial_history n) es sorted (by simp)
  rw [List.append_nil] at log
  dsimp only
  rw [inspect_exact _ log.valid,log.exact (fun _ => True) (fun _ h => h)]
  constructor
  · exact Bottleneck.Path.mono (fun ⟨e,mem,allowed,ends⟩ => ⟨e,List.mem_reverse.mp mem,allowed,ends⟩)
  · exact Bottleneck.Path.mono (fun ⟨e,mem,allowed,ends⟩ => ⟨e,List.mem_reverse.mpr mem,allowed,ends⟩)

end Ordered

theorem append (s : State n I W) (a b : List (Event n I W Q)) :
    run s (a++b)=
      let first := run s a
      let last := run first.state b
      ⟨last.state,first.reports++last.reports,first.reads+last.reads⟩ := by
  induction a generalizing s with
  | nil => simp [run]
  | cons op rest ih =>
    cases op <;> simp [run,ih,Nat.add_assoc]

theorem report_at (s : State n I W) (before after : List (Event n I W Q)) (id : Q) (x y : Fin n) :
    let old := run s before
    let actual := inspect old.state x y
    (run s (before++Event.inspect id x y::after)).reports[old.reports.length]?=
      some ⟨id,actual.left,actual.right⟩ := by
  rw [append]
  simp only [run]
  simp

end UndirectedSSSP.NativeMergeObserver
