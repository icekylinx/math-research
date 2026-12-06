import BandSites

/-! A single original-handle scan writes the two incidence counters into
each matching stamp. A second linear scan distributes the requests across
their integer batch addresses. -/
namespace UndirectedSSSP.MatchingProgram
open scoped NNReal
open Finset
open DictionaryRun (Input)
variable {n m : Nat}

abbrev Counter (k : Nat) := Vector Nat k
def bump (c : Counter n) (v : Fin n) := c.set v.val (c.get v+1) v.isLt

theorem bump_get (c : Counter n) (v x : Fin n) :
    (bump c v).get x=c.get x+(if v=x then 1 else 0) := by
  by_cases eq : v=x
  · subst x
    rw [if_pos rfl]
    exact Vector.getElem_set_self v.isLt
  · have diff : v.val≠x.val := fun h => eq (Fin.ext h)
    rw [if_neg eq,Nat.add_zero]
    exact Vector.getElem_set_ne v.isLt x.isLt diff

def stamp (d a b : Nat) := d*(a%d)+b%d

theorem stamp_small (d : Nat) (pos : 0<d) (a b : Nat) : stamp d a b<d*d := by
  calc
    _ < d*(a%d+1) := by rw [Nat.mul_succ];exact Nat.add_lt_add_left (Nat.mod_lt _ pos) _
    _ ≤ _ := Nat.mul_le_mul_left d (Nat.mod_lt _ pos)

def stream (d : Nat) (pos : 0<d) (l r : Fin m → Fin n) (L R : Counter n) :
    List (Fin m) → List (Fin m × Fin (d*d))
  | [] => []
  | e::xs =>
    (e,⟨stamp d (L.get (l e)) (R.get (r e)),stamp_small d pos _ _⟩)::
      stream d pos l r (bump L (l e)) (bump R (r e)) xs

theorem identifiers (d : Nat) (pos : 0<d) (l r : Fin m → Fin n) (L R : Counter n)
    (xs : List (Fin m)) : (stream d pos l r L R xs).map Prod.fst=xs := by
  induction xs generalizing L R with
  | nil => rfl
  | cons i xs ih => simp [stream,ih]

theorem at_prefix (d : Nat) (pos : 0<d) (l r : Fin m → Fin n) (L R : Counter n)
    (xs ys : List (Fin m)) (e : Fin m) :
    (e,⟨stamp d (L.get (l e)+(xs.filter (fun i => decide (l i=l e))).length)
      (R.get (r e)+(xs.filter (fun i => decide (r i=r e))).length),stamp_small d pos _ _⟩)∈
    stream d pos l r L R (xs++e::ys) := by
  induction xs generalizing L R with
  | nil => simp [stream]
  | cons i xs ih =>
    apply List.mem_cons_of_mem
    have later := ih (bump L (l i)) (bump R (r i))
    by_cases h : l i=l e <;> by_cases k : r i=r e <;>
      simpa [bump_get,h,k,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using later

theorem prefix_rank (f : Fin m → Fin n) (xs ys : List (Fin m)) (e : Fin m)
    (order : List.finRange m=xs++e::ys) :
    MatchingSlots.position f e=(xs.filter (fun i => decide (f i=f e))).length := by
  have no : e∉xs := by
    have nd := List.nodup_finRange m
    rw [order] at nd
    exact fun mem => (List.nodup_append.mp nd).2.2 e mem e List.mem_cons_self rfl
  have skip : e∉xs.filter (fun i => decide (f i=f e)) := fun h => no (List.mem_filter.mp h).1
  simp [MatchingSlots.position,MatchingSlots.row,order,List.idxOf_append_of_notMem skip]

def events (d : Nat) (pos : 0<d) (l r : Fin m → Fin n) :=
  stream d pos l r (Vector.replicate n 0) (Vector.replicate n 0) (List.finRange m)

def time (d : Nat) (pos : 0<d) (l r : Fin m → Fin n) (e : Fin m) : Fin (d*d) :=
  ⟨MatchingSlots.batch d l r e,MatchingSlots.batch_range d pos l r _⟩

theorem emits (d : Nat) (pos : 0<d) (l r : Fin m → Fin n) (e : Fin m) :
    (e,time d pos l r e)∈events d pos l r := by
  obtain ⟨xs,ys,order⟩ := List.append_of_mem (FiniteMetric.member_range e)
  have event := at_prefix d pos l r (Vector.replicate n 0) (Vector.replicate n 0) xs ys e
  have zero (v : Fin n) : (Vector.replicate n 0).get v=0 := by simp [Vector.get]
  simp only [zero,Nat.zero_add,←prefix_rank l xs ys e order,←prefix_rank r xs ys e order,←order] at event
  exact event

theorem unique_tag {A B : Type*} {xs : List (A×B)} (unique : (xs.map Prod.fst).Nodup) {e p q}
    (first : (e,p)∈xs) (second : (e,q)∈xs) : p=q := by
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp unique
    rcases List.mem_cons.mp first with h | h <;> rcases List.mem_cons.mp second with k | k
    · exact (Prod.mk.inj (h.trans k.symm)).2
    · exact (fresh ((congrArg Prod.fst h) ▸ List.mem_map.mpr ⟨_,k,rfl⟩)).elim
    · exact (fresh ((congrArg Prod.fst k) ▸ List.mem_map.mpr ⟨_,h,rfl⟩)).elim
    · exact ih rest h k

def place {k : Nat} (rows : Vector (List (Fin m)) k) (item : Fin m × Fin k) :=
  rows.set item.2.val (item.1::rows.get item.2) item.2.isLt

theorem read_place {k : Nat} (rows : Vector (List (Fin m)) k) (i : Fin m) (j p : Fin k) :
    (place rows (i,j)).get p=if j=p then i::rows.get p else rows.get p := by
  by_cases eq : j=p
  · subst p
    rw [if_pos rfl]
    exact Vector.getElem_set_self j.isLt
  · have neq : j.val≠p.val := fun h => eq (Fin.ext h)
    rw [if_neg eq]
    exact Vector.getElem_set_ne j.isLt p.isLt neq

def grid (d : Nat) (pos : 0<d) (l r : Fin m → Fin n) :=
  (events d pos l r).foldl place (Vector.replicate (d*d) [])

theorem grid_member (d : Nat) (pos : 0<d) (l r : Fin m → Fin n) (e : Fin m) (j : Fin (d*d)) :
    e∈(grid d pos l r).get j ↔ time d pos l r e=j := by
  have loop (xs : List (Fin m × Fin (d*d))) (v : Vector (List (Fin m)) (d*d)) :
      e∈(xs.foldl place v).get j ↔ (e,j)∈xs ∨ e∈v.get j := by
    induction xs generalizing v with
    | nil => simp
    | cons pair xs ih =>
      obtain ⟨i,k⟩ := pair
      simp only [List.foldl_cons,ih,read_place,List.mem_cons,Prod.mk.injEq]
      by_cases h : k=j <;> simp [h] <;> aesop
  have one : ((events d pos l r).map Prod.fst).Nodup := by rw [events,identifiers];exact List.nodup_finRange _
  have occurs : (e,time d pos l r e)∈events d pos l r := emits ..
  have equivalence := loop (events d pos l r) (Vector.replicate _ [])
  have empty : (Vector.replicate (d*d) ([] : List (Fin m))).get j=[] := by simp [Vector.get]
  simp only [empty,List.not_mem_nil,or_false] at equivalence
  change e∈((events d pos l r).foldl place (Vector.replicate _ [])).get j ↔ _
  exact equivalence.trans ⟨fun seen => unique_tag one occurs seen,fun eq => eq ▸ occurs⟩

noncomputable section
def jobs (G : Input n m) (d : Nat) (pos : 0<d) :=
  let rows := grid d pos (fun e => BandSites.encode G e false) (fun e => BandSites.encode G e true)
  (List.finRange (d*d)).map (fun i => rows.get i)

theorem scheduled (G : Input n m) (d : Nat) (pos : 0<d) (e : Fin m) :
    ∃ b∈jobs G d pos,e∈b := by
  let l := fun i => BandSites.encode G i false
  let r := fun i => BandSites.encode G i true
  let j := time d pos l r e
  exact ⟨(grid d pos l r).get j,List.mem_map.mpr ⟨j,FiniteMetric.member_range _,rfl⟩,(grid_member _ _ _ _ _ _).mpr rfl⟩

theorem clone_bound (G : Input n m) (d : Nat) (pos : 0<d) :
    (MatchingSlots.vertices d (fun e => BandSites.encode G e false) (fun e => BandSites.encode G e true)).card
      ≤2*(8*n+m/d) :=
  (MatchingSlots.vertex_bound d pos _ _).trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right (BandSites.total G) _))

end
end UndirectedSSSP.MatchingProgram
