import BusinessIndex
import NativeBareAtoms

/-! Give every member of disjoint numbered rosters its local rank using
one shared direct-address vector. An empty or omitted roster writes no
slots. Local IDs may repeat between rosters. -/
namespace UndirectedSSSP.NativeGroupedSlots
open scoped BigOperators
variable {n c : Nat}

def numbered (groups : Vector (List (Fin n)) c) :=
  (List.finRange c).flatMap (fun i => (groups.get i).zipIdx)

def scatter (entries : List (Fin n × Nat)) :=
  entries.foldr (fun x slots => slots.set x.1.val x.2 x.1.isLt) (Vector.replicate n 0)

def slots (groups : Vector (List (Fin n)) c) := scatter (numbered groups)

private theorem scatter_at (ls : List (Fin n × Nat)) {x : Fin n} {j} (present : (x,j)∈ls)
    (one : ∀k,(x,k)∈ls → k=j) : (scatter ls).get x=j := by
  induction ls with
  | nil => contradiction
  | cons e rest ih =>
    rcases e with ⟨y,k⟩
    by_cases equal : y=x
    · subst x
      exact (Vector.getElem_set_self y.isLt).trans (one k List.mem_cons_self)
    · have skip : (scatter ((y,k)::rest)).get x=(scatter rest).get x := Vector.getElem_set_ne y.isLt x.isLt (fun e => equal (Fin.ext e))
      rw [skip]
      exact ih ((List.mem_cons.mp present).resolve_left (fun eq => equal (congrArg Prod.fst eq).symm))
        (fun v h => one v (List.mem_cons_of_mem _ h))

theorem read (gs : Vector (List (Fin n)) c) (distinct : ∀i,(gs.get i).Nodup)
    (disjoint : ∀i j x,x∈gs.get i → x∈gs.get j → i=j) (a : Fin c) (i : Fin (gs.get a).length) :
    (slots gs).get ((gs.get a).get i)=i.val := by
  let x := (gs.get a).get i
  have found : (x,i.val)∈(gs.get a).zipIdx :=
    List.mk_mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem i.isLt)
  apply scatter_at (numbered gs) (List.mem_flatMap.mpr ⟨a,FiniteMetric.member_range a,found⟩)
  intro j mem
  obtain ⟨b,_,hb⟩ := List.mem_flatMap.mp mem
  obtain rfl := disjoint a b x (List.get_mem _ _) (List.fst_mem_of_mem_zipIdx hb)
  have jb : j<(gs.get a).length := by simpa using List.snd_lt_of_mem_zipIdx hb
  let ix : Fin (gs.get a).length := ⟨j,jb⟩
  have read : (gs.get a).get ix=x := Option.some.inj ((List.getElem?_eq_getElem jb).symm.trans (List.mk_mem_zipIdx_iff_getElem?.mp hb))
  exact congrArg Fin.val ((distinct _).get_inj_iff.mp read : ix=i)

def index (slots : Vector Nat n) (length : Nat) (positive : 0<length) (x : Fin n) : Fin length :=
  ⟨min (slots.get x) (length-1),by omega⟩

theorem index_at (t : Vector Nat n) (x : Fin n) {len : Nat} (positive : 0<len) {i : Fin len} (hit : t.get x=i.val) :
    index t len positive x=i := by apply Fin.ext; simp only [index,hit]; omega

theorem bucket_mass {α : Type*} (owner : α → Option (Fin c)) (xs : List α) :
    (∑ a : Fin c,((BusinessIndex.bucketed owner xs).get a).length)≤xs.length := by
  simp only [BusinessIndex.bucketed_at]
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have each (a : Fin c) : ((x::xs).filter (fun y => decide (owner y=some a))).length=
        (if owner x=some a then 1 else 0)+(xs.filter (fun y => decide (owner y=some a))).length := by
      by_cases h : owner x=some a <;> simp [h,Nat.add_comm]
    simp only [each,Finset.sum_add_distrib,List.length_cons]
    cases h : owner x with
    | none => simp [ih.trans (Nat.le_succ _)]
    | some a => simpa [Nat.add_comm] using Nat.add_le_add_right ih 1

end UndirectedSSSP.NativeGroupedSlots
