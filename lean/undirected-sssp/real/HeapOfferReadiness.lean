import HeapReadiness

/-! Readiness preserved by every ordinary queue operation. The row layout,
finite parent ranking, and live key invariant certify the actual insert,
decrease-key and delete-min implementations. -/
namespace UndirectedSSSP.HeapOfferReadiness

open HandledHeap
open HeapReadiness (Rows)

variable {n : Nat} {W : Type*} [LinearOrder W]

structure Invariant (q : Queue n W) : Prop where
  rows : Nonempty (Rows q.forest)
  parents : Parents q.forest
  ordered : HeapOrdered q
  keyLive : ∀ v, q.forest.live.get v=true ↔ ∃ k, q.key.get v=some k
  minimum : Minimum q.key q.minimum
  minRoot : ∀ v, q.minimum=some v → HeapConsolidation.Root q.forest v

theorem Invariant.ready {q : Queue n W} (inv : Invariant q) (v : Site n) (least : q.minimum=some v) :
    HeapDeleteMin.Ready q v := by
  obtain ⟨r⟩ := inv.rows
  exact r.delete_ready v (inv.minRoot v least) inv.parents inv.ordered inv.keyLive

theorem blank_invariant (n : Nat) (W : Type*) [LinearOrder W] : Invariant (blank n W) := by
  refine ⟨⟨HeapReadiness.empty_rows n⟩,empty_parents n,?_,?_,blank_minimum n W,?_⟩
  · intro x p a b edge
    simp [blank,empty,Vector.get] at edge
  · simp [blank,empty,Vector.get]
  · simp [blank]

private theorem write_read (t : Vector A n) (x y : Site n) (a : A) :
    (t.set x.val a x.isLt).get y=if y=x then a else t.get y := by
  by_cases same : y=x
  · subst y; exact (Vector.getElem_set_self x.isLt).trans (by simp)
  · have different : x.val≠y.val := fun eq => same (Fin.ext eq.symm)
    rw [ite_eq_right same]
    exact Vector.getElem_set_ne x.isLt y.isLt different

private def choose (q : Queue n W) (x : Site n) (k : W) : Option (Site n) :=
  match q.minimum with
  | none => some x
  | some v => match q.key.get v with
    | none => some x
    | some old => if k<old then some x else some v

private theorem insert_minimum_slot (q : Queue n W) (x : Site n) (k : W) :
    (insert q x k).minimum=choose q x k := rfl

private theorem decrease_minimum_slot (q : Queue n W) (x : Site n) (k : W) :
    (decrease q x k).1.minimum=choose q x k := rfl

private theorem insert_parent (q : Queue n W) (x y : Site n) (k : W) :
    (insert q x k).forest.parent.get y=if y=x then none else q.forest.parent.get y :=
  write_read q.forest.parent x y none

private theorem insert_live (q : Queue n W) (x y : Site n) (k : W) :
    (insert q x k).forest.live.get y=if y=x then true else q.forest.live.get y :=
  write_read q.forest.live x y true

private theorem insert_key (q : Queue n W) (x y : Site n) (k : W) :
    (insert q x k).key.get y=if y=x then some k else q.key.get y :=
  write_read q.key x y (some k)

private theorem decrease_key (q : Queue n W) (x y : Site n) (k : W) :
    (decrease q x k).1.key.get y=if y=x then some k else q.key.get y :=
  write_read q.key x y (some k)

theorem insert_invariant {q : Queue n W} (inv : Invariant q) (x : Site n) (k : W)
    (fresh : q.forest.live.get x=false) : Invariant (insert q x k) := by
  obtain ⟨r⟩ := inv.rows
  obtain ⟨updated,_⟩ := HeapReadiness.insert_rows r x inv.parents fresh
  have noKey : q.key.get x=none := by
    cases old : q.key.get x with
    | none => rfl
    | some v =>
      have on := (inv.keyLive x).mpr ⟨v,old⟩
      simp [fresh] at on
  refine ⟨⟨updated⟩,insertRoot_parents inv.parents x,?_,?_,insert_minimum q x k noKey inv.minimum,?_⟩
  · intro a b u v edge keyA keyB
    have awayA : a≠x := by intro eq; simp [insert_parent,eq] at edge
    have actual : q.forest.parent.get a=some b := by simpa [insert_parent,awayA] using edge
    have beforeA : q.key.get a=some u := by simpa [insert_key,awayA] using keyA
    have on := (inv.keyLive a).mpr ⟨u,beforeA⟩
    have oldB := inv.parents.liveParent a b on actual
    have awayB : b≠x := by intro eq; simp [eq,fresh] at oldB
    exact inv.ordered a b u v actual beforeA (by simpa [insert_key,awayB] using keyB)
  · intro y
    by_cases yx : y=x <;> simp [insert_key,insert_live,yx,inv.keyLive]
  · intro v found
    have newRoot : HeapConsolidation.Root (insert q x k).forest x := by
      simp [HeapConsolidation.Root,insert_live,insert_parent]
    have oldRoot (v : Site n) (old : q.minimum=some v) : HeapConsolidation.Root (insert q x k).forest v := by
      by_cases same : v=x
      · exact same ▸ newRoot
      · obtain ⟨on,root⟩ := inv.minRoot v old
        exact ⟨by simpa [insert_live,same] using on,by simpa [insert_parent,same] using root⟩
    have atSite : v=x ∨ q.minimum=some v := by
      rw [insert_minimum_slot] at found
      cases cache : q.minimum with
      | none => exact Or.inl (Option.some.inj (by simpa [choose,cache] using found)).symm
      | some p =>
        cases key : q.key.get p with
        | none => exact Or.inl (Option.some.inj (by simpa [choose,cache,key] using found)).symm
        | some best =>
          by_cases lower : k<best
          · exact Or.inl (Option.some.inj (by simpa [choose,cache,key,lower] using found)).symm
          · exact Or.inr (by simpa [choose,cache,key,lower] using found)
    exact atSite.elim (fun same => same ▸ newRoot) (oldRoot v)

private theorem cascade_live (h : Forest n) (x : Site n) (fuel : Nat) :
    (cascade h x fuel).forest.live=h.live := by
  induction fuel generalizing h x with
  | zero => rfl
  | succ fuel ih =>
    cases parent : h.parent.get x with
    | none => simp [cascade,parent]
    | some p =>
      cases mark : h.marked.get x with
      | false => simp [cascade,parent,mark,setMark]
      | true =>
        have same : (cut h x p).live=h.live := rfl
        simpa [cascade,parent,mark] using (ih (cut h x p) p).trans same

private theorem decrease_topology {q : Queue n W} (inv : Invariant q) (x : Site n) (k : W)
    (live : q.forest.live.get x=true) :
    let new := (decrease q x k).1
    Nonempty (Rows new.forest) ∧ Parents new.forest ∧ new.forest.live=q.forest.live := by
  obtain ⟨r⟩ := inv.rows
  have unchanged : Nonempty (Rows q.forest) ∧ Parents q.forest ∧ q.forest.live=q.forest.live :=
    ⟨⟨r⟩,inv.parents,rfl⟩
  cases eq : q.forest.parent.get x with
  | none => simpa [decrease,decreaseTopology,eq] using unchanged
  | some p =>
    cases old : q.key.get p with
    | none => simpa [decrease,decreaseTopology,eq,old] using unchanged
    | some kp =>
      by_cases less : k<kp
      · have parents := cascade_parents (cut q.forest x p) p n (cut_parents inv.parents x p)
        have saved : (cutCascade q.forest x p).forest.live=q.forest.live := cascade_live (cut q.forest x p) p n
        have rows := HeapReadiness.cutCascade_rows r x p inv.parents live eq
        simpa [decrease,decreaseTopology,eq,old,less,cutCascade] using And.intro rows (And.intro parents saved)
      · simpa [decrease,decreaseTopology,eq,old,less] using unchanged

private theorem decrease_preserve_root {q : Queue n W} (x v : Site n) (k : W)
    (parent : q.forest.parent.get v=none) : (decrease q x k).1.forest.parent.get v=none := by
  cases new : (decrease q x k).1.forest.parent.get v with
  | none => rfl
  | some p =>
    have old := decrease_parent_subset q x k v p new
    simp [parent] at old

theorem decrease_invariant {q : Queue n W} (inv : Invariant q) (x : Site n) (old k : W)
    (live : q.forest.live.get x=true) (key : q.key.get x=some old) (low : k≤old) :
    Invariant (decrease q x k).1 := by
  obtain ⟨rows,parents,sameLive⟩ := decrease_topology inv x k live
  have lowKey : ∀ u, q.key.get x=some u → k≤u := fun u read => Option.some.inj (key.symm.trans read) ▸ low
  refine ⟨rows,parents,decrease_ordered q x old k key low inv.parents inv.ordered,?_,
    decrease_minimum q x k lowKey inv.minimum,?_⟩
  · intro v
    rw [sameLive,decrease_key]
    by_cases eq : v=x <;> simp [eq,live,inv.keyLive]
  · intro v found
    obtain ⟨previous,prevRow⟩ : ∃ p, q.minimum=some p := by
      cases oldMin : q.minimum with
      | none =>
        have noneLive := inv.minimum
        rw [oldMin] at noneLive
        have bad := noneLive x
        simp [key] at bad
      | some p => exact ⟨p,rfl⟩
    have oldMin := inv.minimum
    rw [prevRow] at oldMin
    obtain ⟨best,foundBest,least⟩ := oldMin
    rw [decrease_minimum_slot] at found
    by_cases improves : k<best
    · have equal : x=v := Option.some.inj (by simpa [choose,prevRow,foundBest,improves] using found)
      subst v
      refine ⟨by rwa [sameLive],?_⟩
      cases parent : q.forest.parent.get x with
      | none => exact decrease_preserve_root x x k parent
      | some p =>
        have on := inv.parents.liveParent x p live parent
        obtain ⟨w,read⟩ := (inv.keyLive p).mp on
        exact decrease_root_of_violation q x p k w parent read (improves.trans_le (least p w read))
    · have equal : previous=v := Option.some.inj (by simpa [choose,prevRow,foundBest,improves] using found)
      subst v
      obtain ⟨on,dad⟩ := inv.minRoot previous prevRow
      exact ⟨by rwa [sameLive],decrease_preserve_root x previous k dad⟩

theorem finish_invariant {q : Queue n W} (inv : Invariant q) (x : Site n)
    (small : q.minimum=some x) (capacity : Nat) : Invariant (HeapDeleteMin.finish q x capacity) := by
  have ready := inv.ready x small
  obtain ⟨r⟩ := inv.rows
  obtain ⟨parents,sorted⟩ := HeapReadiness.finish_order ready capacity
  exact ⟨HeapReadiness.finish_rows r x capacity ready,parents,sorted,HeapReadiness.finish_key_live ready capacity,
    HeapDeleteMin.finish_minimum ready capacity,fun v least => (HeapReadiness.finish_ready r ready capacity v least).root⟩

end UndirectedSSSP.HeapOfferReadiness
