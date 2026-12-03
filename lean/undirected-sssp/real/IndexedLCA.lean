import EulerLCA

/-! The caller supplies vertex identifiers. A pass over published Euler
entries sets one direct slot per physical vertex. All queries share one
shape table and one macro table. -/
namespace UndirectedSSSP.IndexedLCA
open MSTTreeBuilder (Named Good)
open EulerTree (V Entry visit extent entries)
open EulerAncestors (Lowest Proper)
variable {n m : Nat}

def positions (start : Nat) (xs : List (Entry n)) : Vector Nat n := match xs with
  | [] => Vector.replicate n 0
  | (v,_)::tail => (positions (start+1) tail).set v.val start v.isLt

theorem hit (start : Nat) (xs : List (Entry n)) (x : V n) (d : Int) (mem : (x,d)∈xs) :
    ∃ i h, (positions start xs).get x=start+i ∧ xs[i]?=some (x,h) := by
  induction xs generalizing start with
  | nil => simp at mem
  | cons u xs ih =>
    obtain ⟨v,z⟩ := u
    by_cases same : x=v
    · subst x
      refine ⟨0,z,?_,rfl⟩
      change ((positions (start + 1) xs).set v.val start v.isLt)[v.val] = start + 0
      simp
    · have after : (x,d)∈xs := (List.mem_cons.mp mem).resolve_left (by intro e;exact same (congrArg Prod.fst e))
      obtain ⟨i,h,atSlot,atList⟩ := ih (start+1) after
      have neq : v.val≠x.val := fun e => same (Fin.ext e.symm)
      refine ⟨i+1,h,?_,by simpa using atList⟩
      change ((positions (start + 1) xs).set v.val start v.isLt)[x.val] = start + (i + 1)
      rw [Vector.getElem_set_ne _ _ neq]
      exact atSlot.trans (by omega)

theorem seen (t : Named n m) (h : Int) {x : V n} (inside : x∈t.sites) :
    ∃ d, (x,d)∈entries t h := by
  induction t generalizing h with
  | vertex v =>
    obtain rfl : x=v := Finset.mem_singleton.mp inside
    exact ⟨h,by simp [entries]⟩
  | join l d r il ir =>
    rcases Finset.mem_union.mp inside with xl | xr
    · obtain ⟨p,hp⟩ := il h xl
      exact ⟨p,by simp [entries,hp]⟩
    · obtain ⟨p,hp⟩ := ir (h+1) xr
      exact ⟨p,by simp [entries,hp]⟩

structure Index (n m : Nat) where
  ranges : EulerLCA.Oracle n m
  atSlot : Vector Nat n

def build (t : Named n m) : Index n m :=
  let xs := (EulerTree.compile t 0).2 []
  let a := xs.toArray
  let oracle : EulerLCA.Oracle n m := ⟨a,EulerRMQ.build (EulerLCA.depth a) a.size (RMQSize.size a.size)⟩
  ⟨oracle,positions 0 xs⟩

/-- The invalid-address branch of the underlying entry lookup is never
visited on the certified vertex set. -/
def query (t : Named n m) (q : Index n m) (u v : V n) :=
  let a := q.atSlot.get u
  let b := q.atSlot.get v
  (EulerLCA.lookup t q.ranges (min a b) (max a b)).1

theorem occurrence (t : Named n m) {x : V n} (member : x∈t.sites) :
    let i := (build t).atSlot.get x
    i<extent t ∧ (visit t 0 i).1=x := by
  obtain ⟨p,P⟩ := seen t 0 member
  obtain ⟨i,h,slot,witness⟩ := hit 0 (entries t 0) x p P
  have correct := List.getElem?_eq_some_iff.mp witness
  obtain ⟨ok,val⟩ := correct
  have valid : i<extent t := by simpa using ok
  rw [EulerTree.at_index t 0 i valid] at val
  have actual : (build t).atSlot.get x=i := by simpa [build,(EulerTree.materializes t 0).2] using slot
  simp only [actual,valid,true_and]
  exact congrArg Prod.fst val

theorem correct {t : Named n m} (proper : Proper t) (u v : V n) (U : u∈t.sites) (Vv : v∈t.sites) :
    Lowest t (query t (build t) u v) u v := by
  obtain ⟨iu,pu⟩ := occurrence t U
  obtain ⟨iv,pv⟩ := occurrence t Vv
  let a := (build t).atSlot.get u
  let b := (build t).atSlot.get v
  change (visit t 0 a).1=u at pu
  change (visit t 0 b).1=v at pv
  change a<extent t at iu
  change b<extent t at iv
  change Lowest t (EulerLCA.lookup t (EulerLCA.prepare t) (min a b) (max a b)).1 u v
  by_cases order : a≤b
  · have good := (EulerLCA.lookup_correct proper a b order iv).1
    simpa [min_eq_left order,max_eq_right order,pu,pv] using good
  · have rev : b≤a := by omega
    have good := (EulerLCA.lookup_correct proper b a rev iu).1
    rw [pv,pu] at good
    rw [min_eq_right rev,max_eq_left rev]
    exact ⟨good.2.1,good.1,fun x xu xv => good.2.2 x xv xu⟩

theorem extent_count {t : Named n m} (proper : Proper t) : extent t+1=2*t.sites.card := by
  induction proper with
  | leaf v => simp [extent,Named.sites]
  | join d gl gr sep il ir =>
    simp only [extent,Named.sites,Finset.card_union_of_disjoint sep]
    omega

theorem original {t : Named n m} (cert : Good g selected t) {x y : V n}
    (hx : x∈t.sites) (hy : y∈t.sites) : Lowest t (query t (build t) x y) x y :=
  correct (EulerAncestors.from_graph cert) x y hx hy

end UndirectedSSSP.IndexedLCA
