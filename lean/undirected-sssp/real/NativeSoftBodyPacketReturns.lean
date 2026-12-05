import NativeSoftBodyPacketStarts

/-! Recover every fresh or resident child call in service order.
The retained hot list contains exactly the memos returned by these
calls, in precisely the order consumed by the following frame. -/
noncomputable section
namespace UndirectedSSSP.NativeSoftBodyPacketReturns
open NativeColdOrder (Service Acc Item hot)
open NativeCappedCallTrace (Call)
open NativeCappedSweep (Step)
open NativeColdPivot (Directory)
open NativeColdIntervals (Range)
open NativeColdPhysical (State)
variable {A T M : Type} (step : Step A T g h m) (d : Directory h m) (srv : Service A T g h m M)
abbrev Tagged (A T M : Type) (g : MarkTree.Tree ℝ) (h m : Nat) := Bool × Call A T M g h m

def trace : List (Item M h m)→Acc A T g h m M→List (Tagged A T M g h m)
  | [],_ => []
  | .cold r::xs,a => (NativeCappedCallTrace.scan step d srv (NativeColdOrder.length r) r a).map (fun c => (true,c))++
      trace xs (NativeCappedSweep.scan step d srv (NativeColdOrder.length r) r a)
  | .hot j v::xs,a => (false,⟨j,v,a.state⟩)::trace xs (hot srv j v a)

theorem calls (xs : List (Item M h m)) (a : Acc A T g h m M) :
    (trace step d srv xs a).map Prod.snd=NativeCappedCallTrace.sweep step d srv xs a := by
  induction xs generalizing a with
  | nil => rfl
  | cons item xs ih => cases item <;> simp [trace,NativeCappedCallTrace.sweep,List.map_map,Function.comp_def,ih]

theorem scan_source (n : Nat) (r : Range h) (a : Acc A T g h m M) (c : Call A T M g h m)
    (member : c∈NativeCappedCallTrace.scan step d srv n r a) :
    ∃p : NativeColdPivot.Pivot A h m,c.index=p.index ∧ c.memo=srv.first p := by
  induction n generalizing r a with
  | zero => contradiction
  | succ k ih =>
    rw [NativeCappedCallTrace.scan] at member
    dsimp only at member
    split at member
    · contradiction
    · rename_i p choice
      rcases List.mem_append.mp member with before|rest
      · split at before
        · exact ih _ _ before
        · contradiction
      · rcases List.mem_cons.mp rest with rfl|after_
        · exact ⟨_,rfl,rfl⟩
        · split at after_
          · exact ih _ _ after_
          · contradiction

theorem born (xs : List (Item M h m)) (a : Acc A T g h m M) (c : Call A T M g h m)
    (mem : (true,c)∈trace step d srv xs a) :
    ∃p : NativeColdPivot.Pivot A h m,c.index=p.index ∧ c.memo=srv.first p := by
  induction xs generalizing a with
  | nil => contradiction
  | cons x xs ih =>
    cases x with
    | cold r =>
      rcases List.mem_append.mp mem with head|tail
      · obtain ⟨v,h,eq⟩ := List.mem_map.mp head
        obtain rfl : v=c := congrArg Prod.snd eq
        exact scan_source step d srv _ _ _ _ h
      · exact ih _ tail
    | hot i val =>
      rcases List.mem_cons.mp mem with wrong|next
      · exact Bool.noConfusion (congrArg Prod.fst wrong)
      · exact ih _ next

def read (i : Fin (m+1)) : Item M h m→Option M
  | .cold _ => none
  | .hot j v => if j=i then some v else none

def resume_ (i : Fin (m+1)) (c : Tagged A T M g h m) :=
  if !c.1 && c.2.index=i then some c.2.memo else none

def newborn (i : Fin (m+1)) (c : Tagged A T M g h m) : Bool := c.1 && c.2.index=i

def returned (i : Fin (m+1)) (c : Call A T M g h m) :=
  if c.index=i then (srv.visit c.index c.memo c.before).2 else none

theorem incoming (i : Fin (m+1)) (xs : List (Item M h m)) (a : Acc A T g h m M) :
    (trace step d srv xs a).filterMap (resume_ i)=xs.filterMap (read i) := by
  induction xs generalizing a with
  | nil => rfl
  | cons item xs ih =>
    cases item with
    | cold r => simp [trace,List.filterMap_cons,read,ih,List.filterMap_map,Function.comp_def,resume_]
    | hot j v => by_cases eq : j=i <;> simp [trace,read,resume_,eq,ih]

theorem fresh (i : Fin (m+1)) (xs : List (Item M h m)) (a : Acc A T g h m M) :
    ((trace step d srv xs a).filter (newborn i)).length=NativeSoftBodyPacketStarts.births step d srv i xs a := by
  induction xs generalizing a with
  | nil => rfl
  | cons item xs ih =>
    cases item with
    | cold r =>
      simp [trace,List.filter_map,Function.comp_def,newborn,ih,NativeSoftBodyPacketStarts.births,NativeSoftBodyPacketStarts.count]
    | hot j v => simp [trace,newborn,NativeSoftBodyPacketStarts.births,ih]

theorem hot_out (i j : Fin (m+1)) (v : M) (a : Acc A T g h m M) :
    (hot srv j v a).reverse.filterMap (read i)=
      ((returned srv i ⟨j,v,a.state⟩).toList)++a.reverse.filterMap (read i) := by
  by_cases eq : j=i
  · subst j
    cases saved : (srv.visit i v a.state).2 <;> simp [hot,saved,returned,read]
  · cases saved : (srv.visit j v a.state).2 <;> simp [hot,saved,returned,read,eq]

def Written (i : Fin (m+1)) (xs : List (Call A T M g h m)) (a b : Acc A T g h m M) :=
  b.reverse.filterMap (read i)=(xs.filterMap (returned srv i)).reverse++a.reverse.filterMap (read i)

theorem joined {i} {xs ys : List (Call A T M g h m)} {a b c}
    (first : Written srv i xs a b) (last : Written srv i ys b c) : Written srv i (xs++ys) a c := by
  dsimp only [Written] at first last ⊢
  rw [last,first,List.filterMap_append,List.reverse_append,List.append_assoc]

theorem scanned (i : Fin (m+1)) (n : Nat) (r : Range h) (a : Acc A T g h m M) :
    Written srv i (NativeCappedCallTrace.scan step d srv n r a) a (NativeCappedSweep.scan step d srv n r a) := by
  induction n generalizing r a with
  | zero => simp [Written,List.filterMap_cons,NativeCappedCallTrace.scan,NativeCappedSweep.scan,read]
  | succ k ih =>
    let out := step r a.opened a.state
    cases hit : out.pivot with
    | none => simp [Written,List.filterMap_cons,NativeCappedCallTrace.scan,NativeCappedSweep.scan,show (step r a.opened a.state).pivot=none from hit,read]
    | some p =>
      let part := d.bounds.get p.index
      let opened := {a with state:=out.physical,opened:=out.opened,probes:=a.probes+1,starts:=a.starts+1}
      let left := if before : r.first.val<part.first.val then NativeCappedSweep.scan step d srv k (NativeColdIntervals.left r part before) opened else opened
      let lc := if before : r.first.val<part.first.val then NativeCappedCallTrace.scan step d srv k (NativeColdIntervals.left r part before) opened else []
      let mid := hot srv p.index (srv.first p) left
      let call : Call A T M g h m := ⟨p.index,srv.first p,left.state⟩
      let rc := if after_ : part.last.val<r.last.val then NativeCappedCallTrace.scan step d srv k (NativeColdIntervals.right r part after_) mid else []
      let final_ := if after_ : part.last.val<r.last.val then NativeCappedSweep.scan step d srv k (NativeColdIntervals.right r part after_) mid else mid
      have first : Written srv i lc a left := by
        change Written srv i lc opened left
        dsimp [lc,left]
        split
        · exact ih ..
        · simp [Written]
      have center : Written srv i [call] left mid := by
        have eq := hot_out srv i p.index (srv.first p) left
        change mid.reverse.filterMap (read i)=(returned srv i call).toList++_ at eq
        change mid.reverse.filterMap (read i)=_
        rw [eq]
        cases result : returned srv i call <;> simp [result]
      have last : Written srv i rc mid final_ := by
        dsimp [rc,final_]
        split
        · exact ih ..
        · simp [Written]
      simp only [NativeCappedCallTrace.scan,NativeCappedSweep.scan,show (step r a.opened a.state).pivot=some p from hit]
      exact joined srv first (joined srv center last)

theorem swept (i : Fin (m+1)) (xs : List (Item M h m)) (a : Acc A T g h m M) :
    Written srv i (NativeCappedCallTrace.sweep step d srv xs a) a (NativeCappedSweep.sweep step d srv xs a) := by
  induction xs generalizing a with
  | nil => simp [Written,NativeCappedCallTrace.sweep,NativeCappedSweep.sweep]
  | cons item xs ih =>
    cases item with
    | cold r => exact joined srv (scanned step d srv i _ r a) (ih _)
    | hot j v =>
      let c : Call A T M g h m := ⟨j,v,a.state⟩
      have one : Written srv i [c] a (hot srv j v a) := by
        have seen := hot_out srv i j v a
        change _=(returned srv i c).toList++_ at seen
        unfold Written
        rw [seen]
        cases val : returned srv i c <;> simp [val]
      exact joined srv one (ih _)

theorem outgoing (i : Fin (m+1)) (xs : List (Item M h m)) (bits : Vector Bool (m+1)) (s : State A T g h) :
    (NativeCappedSweep.frame step d srv xs bits s).2.filterMap (read i)=
      (NativeCappedCallTrace.frame step d srv xs bits s).filterMap (returned srv i) := by
  let a : Acc A T g h m M := ⟨s,bits,[],0,0,0,0⟩
  have eq := swept step d srv i xs a
  simp only [Written,List.filterMap_nil,List.append_nil,a] at eq
  exact (List.filterMap_reverse ..).trans (by rw [eq,List.reverse_reverse];rfl)

end UndirectedSSSP.NativeSoftBodyPacketReturns
