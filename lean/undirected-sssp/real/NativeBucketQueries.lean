import NativeMergeObserver
import NativeIntegerMerge

/-! A single direct-address bucket sweep answers strict component queries.
Each planning row supplies its chosen integer boundary before the sweep;
queries at that boundary precede all links of the same bucket. -/
namespace UndirectedSSSP.NativeBucketQueries
open NativeMergeHierarchy (Link Class)
open NativeMergeObserver (Event inspect)
open Bottleneck (Path)
open scoped BigOperators
variable {n b : Nat} {I Q : Type*}

structure Ask (n b : Nat) (Q : Type*) where
  id : Q
  cut : Fin (b+1)
  tail : Fin n
  head : Fin n

def inflate (e : Link n I (Fin b)) : Link n I Nat := ⟨e.tail,e.head,e.id,e.height.val⟩
def rowsAt (rows : List (Link n I (Fin b))) := BusinessIndex.bucketed (fun e => some e.height.castSucc) rows
def queriesAt (qs : List (Ask n b Q)) := BusinessIndex.bucketed (fun q => some q.cut) qs

def observation (a : Ask n b Q) : Event n I Nat Q := .inspect a.id a.tail a.head

def emit (rows : List (Link n I (Fin b))) (qs : List (Ask n b Q)) (i : Fin (b+1)) : List (Event n I Nat Q) :=
  ((queriesAt qs).get i).map observation ++ ((rowsAt rows).get i).map (fun e => .link (inflate e))

def before (rows : List (Link n I (Fin b))) (qs : List (Ask n b Q)) (cut : Nat) :=
  ((List.finRange (b+1)).take cut).flatMap (emit rows qs)

def program (rows : List (Link n I (Fin b))) (qs : List (Ask n b Q)) :=
  (List.finRange (b+1)).flatMap (emit rows qs)

theorem emit_links (rows : List (Link n I (Fin b))) (qs : List (Ask n b Q)) (i : Fin (b+1)) :
    NativeMergeObserver.links (emit rows qs i)=((rowsAt rows).get i).map inflate := by
  simp [NativeMergeObserver.links,emit,observation,List.filterMap_map,Function.comp_def]

theorem prefix_links (rows : List (Link n I (Fin b))) (qs : List (Ask n b Q)) (cut : Nat) :
    NativeMergeObserver.links (before rows qs cut)=
      ((List.finRange (b+1)).take cut).flatMap (fun i => ((rowsAt rows).get i).map inflate) := by
  simp only [before,NativeMergeObserver.links,List.filterMap_flatMap]
  exact congrArg (List.flatMap · _) (funext (emit_links rows qs))

theorem range_take (a cut : Nat) (i : Fin a) : i∈(List.finRange a).take cut ↔ i.val<cut := by
  rw [List.mem_take_iff_getElem]
  constructor
  · rintro ⟨j,fit,eq⟩
    have same : j=i.val := by simpa using congrArg Fin.val eq
    rw [List.length_finRange] at fit
    omega
  · intro less
    refine ⟨i.val,by simp; omega,?_⟩
    simp

theorem prefix_mem (rows : List (Link n I (Fin b))) (qs : List (Ask n b Q)) (cut : Nat) (e : Link n I Nat) :
    e∈NativeMergeObserver.links (before rows qs cut) ↔ ∃ raw∈rows,raw.height.val<cut ∧ inflate raw=e := by
  rw [prefix_links]
  constructor
  · rintro mem
    obtain ⟨i,lower,atI⟩ := List.mem_flatMap.mp mem
    obtain ⟨raw,atRaw,rfl⟩ := List.mem_map.mp atI
    rw [rowsAt,BusinessIndex.bucketed_at] at atRaw
    obtain ⟨found,key⟩ := List.mem_filter.mp atRaw
    have same : raw.height.castSucc=i := by simpa using key
    refine ⟨raw,found,?_,rfl⟩
    simpa only [←same,Fin.val_castSucc] using (range_take _ _ i).mp lower
  · rintro ⟨raw,found,lower,rfl⟩
    apply List.mem_flatMap.mpr
    refine ⟨raw.height.castSucc,(range_take _ _ _).mpr lower,List.mem_map.mpr ⟨raw,?_,rfl⟩⟩
    rw [rowsAt,BusinessIndex.bucketed_at]
    exact List.mem_filter.mpr ⟨found,by simp⟩

theorem prefix_sorted (rows : List (Link n I (Fin b))) (qs : List (Ask n b Q)) (cut : Nat) :
    (NativeMergeObserver.links (before rows qs cut)).Pairwise (fun a b => a.height≤b.height) := by
  rw [prefix_links]
  have value {i : Fin (b+1)} {e : Link n I Nat} (mem : e∈((rowsAt rows).get i).map inflate) : e.height=i.val := by
    obtain ⟨raw,found,rfl⟩ := List.mem_map.mp mem
    rw [rowsAt,BusinessIndex.bucketed_at] at found
    have same : raw.height.castSucc=i := by simpa using (List.mem_filter.mp found).2
    exact congrArg Fin.val same
  apply List.pairwise_flatMap.mpr
  refine ⟨?_,?_⟩
  · intro i _
    apply List.pairwise_iff_forall_sublist.mpr
    intro x y sub
    rw [value (sub.subset (by simp)),value (sub.subset (by simp))]
  · apply ((List.pairwise_lt_finRange (b+1)).take).imp
    intro i j less x hx y hy
    rw [value hx,value hy]
    exact less.le

def Edge (rows : List (Link n I (Fin b))) (cut : Nat) (x y : Fin n) : Prop :=
  ∃ e∈rows,e.height.val<cut ∧ ((x=e.tail ∧ y=e.head) ∨ (x=e.head ∧ y=e.tail))

theorem prefix_arc (rows : List (Link n I (Fin b))) (qs : List (Ask n b Q)) (cut : Nat) (x y : Fin n) :
    NativeMergeHierarchy.Arc (NativeMergeObserver.links (before rows qs cut)) (fun _ => True) x y ↔ Edge rows cut x y := by
  constructor
  · rintro ⟨e,mem,_,ends⟩
    obtain ⟨raw,found,cheap,rfl⟩ := (prefix_mem rows qs cut e).mp mem
    exact ⟨raw,found,cheap,ends⟩
  · rintro ⟨raw,found,cheap,ends⟩
    exact ⟨inflate raw,(prefix_mem rows qs cut _).mpr ⟨raw,found,cheap,rfl⟩,trivial,ends⟩

theorem observed (rows : List (Link n I (Fin b))) (qs : List (Ask n b Q)) (cut : Nat) (x y : Fin n) :
    let state := (NativeMergeObserver.run (NativeMergeHierarchy.initial n) (before rows qs cut)).state
    (inspect state x y).left=(inspect state x y).right ↔ Path (Edge rows cut) x y := by
  have exact := NativeMergeObserver.observed (before rows qs cut) (prefix_sorted rows qs cut) x y
  dsimp only at exact ⊢
  apply exact.trans
  exact ⟨Path.mono (fun h => (prefix_arc rows qs cut _ _).mp h),
    Path.mono (fun h => (prefix_arc rows qs cut _ _).mpr h)⟩

def levels (b : Nat) : Vector Nat b := Vector.ofFn Fin.val

theorem levels_read (i : Fin b) : (levels b).get i=i.val := Vector.getElem_ofFn i.isLt

theorem same_cut (rows : List (Link n I (Fin b))) (qs : List (Ask n b Q)) (cut : Nat) (x y : Fin n) :
    let state := (NativeMergeObserver.run (NativeMergeHierarchy.initial n) (before rows qs cut)).state
    (inspect state x y).left=(inspect state x y).right ↔
      Class (NativeIntegerMerge.build (levels b) rows) (·<cut) x y := by
  have upward (i j : Fin b) (h : i≤j) : (levels b).get i≤(levels b).get j := by
    rw [levels_read,levels_read]
    exact h
  have queried := observed rows qs cut x y
  dsimp only at queried ⊢
  rw [queried,NativeIntegerMerge.exact _ _ upward _ (fun p h => p.trans_lt h)]
  have edge (x y : Fin n) : NativeIntegerMerge.Step (levels b) rows (·<cut) x y ↔ Edge rows cut x y := by
    simp only [NativeIntegerMerge.Step,levels_read,Edge]
    constructor
    · rintro ⟨e,mem,cheap,ends⟩
      exact ⟨e,mem,cheap,ends.elim (fun h => .inl ⟨h.1.symm,h.2.symm⟩) (fun h => .inr ⟨h.2.symm,h.1.symm⟩)⟩
    · rintro ⟨e,mem,cheap,ends⟩
      exact ⟨e,mem,cheap,ends.elim (fun h => .inl ⟨h.1.symm,h.2.symm⟩) (fun h => .inr ⟨h.2.symm,h.1.symm⟩)⟩
  exact ⟨Path.mono (fun h => (edge _ _).mpr h),Path.mono (fun h => (edge _ _).mp h)⟩

theorem bucket_volume {A : Type*} {k : Nat} (key : A → Fin k) (xs : List A) :
    (∑ i : Fin k,((BusinessIndex.bucketed (fun x => some (key x)) xs).get i).length)=xs.length := by
  simp only [BusinessIndex.bucketed_at,Option.some.injEq]
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have each (i : Fin k) : ((x::xs).filter (fun a => decide (key a=i))).length=
        (xs.filter (fun a => decide (key a=i))).length+if key x=i then 1 else 0 := by
      by_cases eq : key x=i <;> simp [eq]
    simp only [each,Finset.sum_add_distrib,ih,List.length_cons]
    simp

theorem event_count (rows : List (Link n I (Fin b))) (qs : List (Ask n b Q)) :
    (program rows qs).length=qs.length+rows.length := by
  simp only [program,List.length_flatMap,emit,List.length_append,List.length_map]
  rw [←List.sum_toFinset _ (List.nodup_finRange (b+1)),List.toFinset_finRange,Finset.sum_add_distrib]
  exact congrArg₂ Nat.add (bucket_volume Ask.cut qs) (bucket_volume (fun e : Link n I (Fin b) => e.height.castSucc) rows)

theorem parent_reads (rows : List (Link n I (Fin b))) (qs : List (Ask n b Q)) :
    (NativeMergeObserver.run (NativeMergeHierarchy.initial n) (program rows qs)).reads≤
      16*(qs.length+rows.length)+n*(Accounting.L n+3) := by
  have cost := NativeMergeObserver.linear_queries (program rows qs)
  rwa [event_count] at cost

end UndirectedSSSP.NativeBucketQueries
