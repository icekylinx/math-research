import TreeUpper
import Kruskal

/-! The computed minimax and additive marks on an input spanning tree yield
graph-scale boxes. Branch size is measured in the actual tree with all marks
deleted. The shortest viable arm used in the proof is not algorithmic input. -/
namespace UndirectedSSSP.NearestMarks
open UndirectedSSSP.MarkTree
open UndirectedSSSP.TreeUpper (W)
open Relation (ReflTransGen)

noncomputable section

/-- All actual original vertex occurrences, in deterministic left-to-right order. -/
def sites : (g : MarkTree.Tree W) → List (Site g)
  | .vertex m => [.vertex m]
  | .join l _ r => (sites l).map Site.left ++ (sites r).map Site.right

theorem sites_complete {g : MarkTree.Tree W} (x : Site g) : x ∈ sites g := by
  induction x with
  | vertex m => simp [sites]
  | left _ ih => exact List.mem_append_left _ (List.mem_map_of_mem ih)
  | right _ ih => exact List.mem_append_right _ (List.mem_map_of_mem ih)

theorem edgeAt_price {a : W} {g : MarkTree.Tree W} {x y : Site g} (e : EdgeAt a x y) :
    ∃ w, TreeUpper.Edge x w y ∧ w ≤ a := by
  induction e with
  | left _ ih => obtain ⟨w,hw,ha⟩ := ih; exact ⟨w,hw.left,ha⟩
  | right _ ih => obtain ⟨w,hw,ha⟩ := ih; exact ⟨w,hw.right,ha⟩
  | forward h => exact ⟨_,.forward _ _ _,h⟩
  | backward h => exact ⟨_,.backward _ _ _,h⟩

theorem price_edgeAt {a : W} {g : MarkTree.Tree W} {x y : Site g} {w : W}
    (e : TreeUpper.Edge x w y) (h : w ≤ a) : EdgeAt a x y := by
  induction e with
  | left _ ih => exact (ih h).left
  | right _ ih => exact (ih h).right
  | forward => exact .forward h
  | backward => exact .backward h

section Walk
variable {V : Type u} {G : V → V → Prop}

/-- A finite original-edge walk. All endpoints of its incidences are retained. -/
inductive Walk {V : Type u} (G : V → V → Prop) : V → V → Type u
  | nil {x} : Walk G x x
  | cons {x y z} : G x y → Walk G y z → Walk G x z

def Walk.append {x y z : V} : Walk G x y → Walk G y z → Walk G x z
  | .nil, q => q
  | .cons e p, q => .cons e (p.append q)

def Walk.support : {x y : V} → Walk G x y → List V
  | x, _, .nil => [x]
  | x, _, .cons _ p => x :: p.support

/-- All edge tails, excluding the terminal vertex. -/
def tails : {x y : V} → Walk G x y → List V
  | _, _, .nil => []
  | x, _, .cons _ q => x :: tails q

def Walk.length {x y : V} (p : Walk G x y) := (tails p).length

theorem tails_support {x y : V} (p : Walk G x y) : tails p ++ [y] = p.support := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [tails,Walk.support,ih]

theorem first_tail {x y z : V} (p : Walk G x y) (mem : z ∈ tails p) : x ∈ tails p := by
  cases p with
  | nil => cases mem
  | cons e q => exact List.mem_cons_self

private theorem suffix_simple {x y z : V} (p : Walk G y z) (simple : p.support.Nodup)
    (inside : x ∈ p.support) : ∃ s : Walk G x z, s.support.Nodup := by
  induction p with
  | nil => obtain rfl : x = _ := List.mem_singleton.mp inside; exact ⟨.nil,simple⟩
  | cons e p ih =>
    rcases List.mem_cons.mp inside with rfl | later
    · exact ⟨.cons e p,simple⟩
    · exact ih (List.nodup_cons.mp simple).2 later

private theorem walk_simple {x y : V} (p : Walk G x y) : ∃ q : Walk G x y, q.support.Nodup := by
  classical
  induction p with
  | nil => exact ⟨.nil,by simp [Walk.support]⟩
  | @cons a b z e p ih =>
    obtain ⟨q,simple⟩ := ih
    by_cases repeated : a ∈ q.support
    · exact suffix_simple q simple repeated
    · exact ⟨.cons e q,List.nodup_cons.mpr ⟨repeated,simple⟩⟩

theorem reach_simple {x y : V} (p : ReflTransGen G x y) : ∃ q : Walk G x y, q.support.Nodup := by
  have route : Nonempty (Walk G x y) := by
    induction p with
    | refl => exact ⟨.nil⟩
    | tail _ e ih => obtain ⟨q⟩ := ih; exact ⟨q.append (.cons e .nil)⟩
  obtain ⟨q⟩ := route
  exact walk_simple q

/-- Cut at the first mark and retain simplicity and every actual incidence. -/
theorem first_mark (marked : V → Prop) {x y : V} (p : Walk G x y) (my : marked y)
    (simple : p.support.Nodup) :
    ∃ z, marked z ∧ ∃ q : Walk G x z, q.support ⊆ p.support ∧ q.support.Nodup ∧
      ∀ u ∈ tails q, ¬marked u := by
  classical
  induction p with
  | nil => exact ⟨_,my,.nil,fun _ h => h,simple,by simp [tails]⟩
  | @cons a b endV e p ih =>
    by_cases ma : marked a
    · exact ⟨a,ma,.nil,by simp [Walk.support],by simp [Walk.support],by simp [tails]⟩
    · obtain ⟨z,mz,q,sub,simpleQ,avoid⟩ := ih my (List.nodup_cons.mp simple).2
      refine ⟨z,mz,.cons e q,List.cons_subset_cons _ sub,?_,?_⟩
      · exact List.nodup_cons.mpr ⟨fun h => (List.nodup_cons.mp simple).1 (sub h),simpleQ⟩
      · intro u hu
        exact (List.mem_cons.mp hu).elim (fun eq => eq ▸ ma) (avoid u)

/-- Every tail of a mark-avoiding prefix belongs to the actual deleted
component of the source, by edges of that prefix. -/
theorem tail_component (marked : V → Prop) {x y : V} (p : Walk G x y)
    (avoid : ∀ u ∈ tails p, ¬marked u) {z : V} (mem : z ∈ tails p) :
    ReflTransGen (fun a b => G a b ∧ ¬marked a ∧ ¬marked b) x z := by
  induction p with
  | nil => cases mem
  | @cons a b endV e p ih =>
    rcases List.mem_cons.mp mem with rfl | later
    · exact .refl
    · have inner : ∀ u ∈ tails p, ¬marked u := fun u hu => avoid u (List.mem_cons_of_mem _ hu)
      exact .head ⟨e,avoid a List.mem_cons_self,inner b (first_tail p later)⟩ (ih inner later)

end Walk

/-- Actual unmarked component of a tree site after deleting all marked
vertices. Its card is the branch size used in the algorithm's input bound. -/
def deletedMember {g : MarkTree.Tree W} (x y : Site g) :=
  ¬mark y ∧ ReflTransGen (fun a b : Site g =>
    (∃ w, TreeUpper.Edge a w b) ∧ ¬mark a ∧ ¬mark b) x y

def deleted {g : MarkTree.Tree W} (x : Site g) : Finset (Site g) := by
  classical
  exact (sites g).toFinset.filter (deletedMember x)

def BranchesSmall (g : MarkTree.Tree W) (k : Nat) : Prop :=
  ∀ x : Site g, ¬mark x → (deleted x).card ≤ k

theorem weighted_walk {g : MarkTree.Tree W} {a : W} {x y : Site g} (p : Walk (EdgeAt a) x y) :
    ∃ s, TreeUpper.Route TreeUpper.Edge x y p.length s ∧ s ≤ p.length * a := by
  induction p with
  | nil => exact ⟨0,.nil _,by simp [Walk.length,tails]⟩
  | cons e _ ih =>
    obtain ⟨w,he,hw⟩ := edgeAt_price e
    obtain ⟨s,path,hs⟩ := ih
    refine ⟨_,.cons he path,?_⟩
    simpa [Walk.length,tails,Nat.cast_add,add_mul,add_comm] using (add_le_add hw hs)

/-- A real marked tree with branch caps supplies a path to a mark using at
most k edges of weight at most the computed minimax price. -/
theorem short_arm {g : MarkTree.Tree W} {k : Nat} (small : BranchesSmall g k)
    {x q : Site g} {b : W} (mq : mark q) (reach : connected b x q) :
    ∃ z : Site g, mark z ∧ ∃ n s, TreeUpper.Route TreeUpper.Edge x z n s ∧ n ≤ k ∧ s ≤ n*b := by
  classical
  obtain ⟨p,hp⟩ := reach_simple ((connected_walk x q).mp reach)
  obtain ⟨z,mz,first,_,simple,avoids⟩ := first_mark mark p mq hp
  obtain ⟨s,path,priced⟩ := weighted_walk first
  refine ⟨z,mz,first.length,s,path,?_,priced⟩
  by_cases empty : tails first = []
  · rw [Walk.length,empty]; exact Nat.zero_le _
  · have origin : x ∈ tails first := first_tail first (List.getLast_mem empty)
    have sub : (tails first).toFinset ⊆ deleted x := by
      intro u hu
      have mem := List.mem_toFinset.mp hu
      have step := tail_component mark first avoids mem
      have realStep : ReflTransGen (fun i j : Site g =>
          (∃ w, TreeUpper.Edge i w j) ∧ ¬mark i ∧ ¬mark j) x u := by
        refine ReflTransGen.mono ?_ x u step
        intro i j h
        obtain ⟨w,edge,_⟩ := edgeAt_price h.1
        exact ⟨⟨w,edge⟩,h.2⟩
      exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (sites_complete _),avoids u mem,realStep⟩
    have nodup : (tails first).Nodup := List.nodup_append.mp ((tails_support first) ▸ simple) |>.1
    rw [Walk.length,←List.toFinset_card_of_nodup nodup]
    exact (Finset.card_le_card sub).trans (small x (avoids x origin))

/-- The actual prices from the independent two-pass computations meet the
numerical nearest-mark enclosure with the *input deletion component size*. -/
theorem enclosure {g : MarkTree.Tree W} {k : Nat} (small : BranchesSmall g k)
    (x : Site g) (nonempty : ∃ q : Site g, mark q) :
    ∃ b U, TreeUpper.get x (MarkTree.solve 0 g) = some b ∧
      TreeUpper.get x (TreeUpper.solve g) = some U ∧ b ≤ U ∧ U ≤ k*b := by
  obtain ⟨b,U,hb,hU,le,⟨q,mq,hq⟩,_,_,umin⟩ := TreeUpper.attained_pair x nonempty
  obtain ⟨z,mz,n,s,path,hops,priced⟩ := short_arm small mq ((TreeUpper.peak_iff x q b).mp hq.le)
  exact ⟨b,U,hb,hU,le,(umin _ mz).trans ((TreeUpper.distance_lower path).trans
    (priced.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hops) zero_le)))⟩

end
end UndirectedSSSP.NearestMarks
