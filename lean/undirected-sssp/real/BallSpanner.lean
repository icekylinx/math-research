import MatchingBatches
import Mathlib.Data.Finset.Image

/-! A sparse logarithmic-hop subgraph from disjoint breadth-first balls. -/
namespace UndirectedSSSP.BallSpanner
open UndirectedSSSP.MatchingBatches
variable {V : Type u} {E : Type v} [DecidableEq V] [DecidableEq E]

omit [DecidableEq E] in
theorem closed_neighbor {es : Finset E} {l r : E → V} {s x : Finset V}
    {e : E} (he : e ∈ inside es l r s) (meets : l e ∈ x ∨ r e ∈ x) :
    l e ∈ grow es l r s x ∧ r e ∈ grow es l r s x := by
  by_cases hl : l e ∈ x <;> by_cases hr : r e ∈ x
  · exact ⟨Finset.mem_union_left _ hl,Finset.mem_union_left _ hr⟩
  · have hcross : e ∈ cross es l r s x := Finset.mem_filter.mpr ⟨he,by simp [hl,hr]⟩
    exact ⟨Finset.mem_union_left _ hl,Finset.mem_union_right _ (Finset.mem_image.mpr
      ⟨e,hcross,by simp [outer,hl]⟩)⟩
  · have hcross : e ∈ cross es l r s x := Finset.mem_filter.mpr ⟨he,by simp [hl,hr]⟩
    exact ⟨Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e,hcross,by simp [outer,hl]⟩),
      Finset.mem_union_left _ hr⟩
  · exact (meets.elim hl hr).elim

omit [DecidableEq E] in
theorem tame_ball (es : Finset E) (l r : E → V) (s : Finset V) {u : V} (hu : u ∈ s) :
    ∃ j ≤ s.card.log2, (ball es l r s u (j+1)).card ≤ 2*(ball es l r s u j).card := by
  by_contra! bad
  have big (j : Nat) (hj : j ≤ s.card.log2+1) : 2^j ≤ (ball es l r s u j).card := by
    induction j with
    | zero => simp [ball]
    | succ j ih =>
      have a := ih (by omega)
      have b := bad j (by omega)
      rw [Nat.pow_succ]
      omega
  have impossible := big (s.card.log2+1) (Nat.le_refl _)
  have upper := Finset.card_le_card (ball_inside es l r s hu (s.card.log2+1))
  have limit := Nat.lt_log2_self (n := s.card)
  omega

private theorem log_mono {x y : Nat} (h : x ≤ y) : x.log2 ≤ y.log2 := by
  by_cases z : x=0
  · simp [z]
  · exact (Nat.le_log2 (by omega)).2 ((Nat.log2_self_le z).trans h)

section Algorithm
variable [LinearOrder V] [LinearOrder E]

def choices (es : Finset E) (l r : E → V) (s x : Finset V) (v : V) :=
  (cross es l r s x).filter (fun e => outer l r x e = v)

omit [LinearOrder V] [LinearOrder E] [DecidableEq E] in
theorem nonempty_choices {es : Finset E} {l r : E → V} {s x : Finset V} {v : V}
    (hv : v ∈ neighbors es l r s x) : (choices es l r s x v).Nonempty := by
  obtain ⟨e,h,eq⟩ := Finset.mem_image.mp hv
  exact ⟨e,Finset.mem_filter.mpr ⟨h,eq⟩⟩

def pick (es : Finset E) (l r : E → V) (s x : Finset V)
    (v : {v // v ∈ neighbors es l r s x}) : E :=
  (choices es l r s x v).min' (nonempty_choices v.property)

omit [LinearOrder V] [DecidableEq E] in
theorem pick_spec (es : Finset E) (l r : E → V) (s x : Finset V)
    (v : {v // v ∈ neighbors es l r s x}) :
    let e := pick es l r s x v
    e ∈ cross es l r s x ∧ outer l r x e = v.val :=
  Finset.mem_filter.mp (Finset.min'_mem _ _)

def treeEdges (es : Finset E) (l r : E → V) (s : Finset V) (u : V) : Nat → Finset E
  | 0 => ∅
  | j+1 =>
    let x := ball es l r s u j
    treeEdges es l r s u j ∪ (neighbors es l r s x).attach.image (pick es l r s x)

def candidateRadii (es : Finset E) (l r : E → V) (s : Finset V) (u : V) :=
  (Finset.range (s.card.log2+1)).filter (fun j =>
    (ball es l r s u (j+1)).card ≤ 2*(ball es l r s u j).card)

omit [LinearOrder V] [LinearOrder E] [DecidableEq E] in
theorem hasRadius (es : Finset E) (l r : E → V) (s : Finset V) {u : V} (hu : u ∈ s) :
    (candidateRadii es l r s u).Nonempty := by
  obtain ⟨j,hj,ok⟩ := tame_ball es l r s hu
  exact ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),ok⟩⟩

def radius (es : Finset E) (l r : E → V) (s : Finset V) (u : V) (h : u ∈ s) :=
  (candidateRadii es l r s u).min' (hasRadius es l r s h)

omit [LinearOrder V] [LinearOrder E] [DecidableEq E] in
theorem radius_spec (es : Finset E) (l r : E → V) (s : Finset V) {u : V} (hu : u ∈ s) :
    let j := radius es l r s u hu
    j ≤ s.card.log2 ∧ (ball es l r s u (j+1)).card ≤ 2*(ball es l r s u j).card := by
  have h := Finset.mem_filter.mp (Finset.min'_mem _ (hasRadius es l r s hu))
  exact ⟨Nat.le_of_lt_succ (Finset.mem_range.mp h.1),h.2⟩

omit [LinearOrder V] [LinearOrder E] [DecidableEq E] in
theorem smaller (es : Finset E) (l r : E → V) (s : Finset V) {u : V} (hu : u ∈ s)
    (j : Nat) : (s\ball es l r s u j).card < s.card := by
  have ux : u ∈ ball es l r s u j := ball_mono es l r s u (Nat.zero_le j)
    (show u ∈ ball es l r s u 0 by simp [ball])
  have cnt := Finset.card_sdiff_add_card_eq_card (ball_inside es l r s hu j)
  have pos := Finset.card_pos.mpr ⟨u,ux⟩
  omega

def build (es : Finset E) (l r : E → V) (s : Finset V) : Finset E :=
  if h : s.Nonempty then
    let u := s.min' h
    let hu := s.min'_mem h
    let j := radius es l r s u hu
    treeEdges es l r s u (j+1) ∪ build es l r (s\ball es l r s u j)
  else ∅
termination_by s.card
decreasing_by
  apply smaller
  exact Finset.min'_mem _ _

omit [LinearOrder V] in
theorem treeEdges_spec (es : Finset E) (l r : E → V) (s : Finset V) (u : V) (j : Nat) :
    let f := treeEdges es l r s u j
    f ⊆ es ∧ f.card ≤ (ball es l r s u j).card ∧
      ∀ v ∈ ball es l r s u j, ∃ k ≤ j, Trail l r (· ∈ f) u v k := by
  classical
  induction j with
  | zero =>
    refine ⟨Finset.empty_subset _,by simp [treeEdges],?_⟩
    intro v h
    have : v=u := by simpa [ball] using h
    subst v
    exact ⟨0,by omega,.nil _⟩
  | succ j ih =>
    let f := treeEdges es l r s u j
    obtain ⟨sub,count,reach⟩ := ih
    let x := ball es l r s u j
    let ns := neighbors es l r s x
    let pickV := pick es l r s x
    have picked := pick_spec es l r s x
    let ptr := ns.attach.image pickV
    let newEdges := f ∪ ptr
    have subPtr : ptr ⊆ es := by
      intro e he
      obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp he
      exact cross_subset (picked v).1
    have ptrSize : ptr.card ≤ ns.card := by
      simpa only [Finset.card_attach] using (Finset.card_image_le (s := ns.attach) (f := pickV))
    refine ⟨Finset.union_subset sub subPtr,?_,?_⟩
    · have unionSize := Finset.card_union_le f ptr
      have eq := grow_count (es := es) (l := l) (r := r) s x
      change newEdges.card ≤ (grow es l r s x).card
      change f.card ≤ x.card at count
      change (grow es l r s x).card = x.card + ns.card at eq
      exact unionSize.trans (eq ▸ Nat.add_le_add count ptrSize)
    · intro v hv
      rcases Finset.mem_union.mp hv with old | newV
      · obtain ⟨k,hk,path⟩ := reach v old
        exact ⟨k,by omega,path.map (fun _ => Finset.mem_union_left _)⟩
      · let e := pickV ⟨v,newV⟩
        have ps := picked ⟨v,newV⟩
        have he : e ∈ cross es l r s x := ps.1
        have eIn : e ∈ newEdges := Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨⟨v,newV⟩,Finset.mem_attach _ _,rfl⟩)
        obtain ⟨k,hk,p⟩ := reach _ (edge_sides he).1
        have con : joins l r e (inner l r x e) (outer l r x e) := by
          by_cases a : l e ∈ x <;> simp [joins,inner,outer,a]
        have dest : outer l r x e=v := ps.2
        exact ⟨k+1,by omega,.snoc (p.map (fun _ => Finset.mem_union_left _)) e eIn (dest ▸ con)⟩


/-- The deterministic program returns a subgraph of the supplied edge set,
retains at most two edges per vertex, and routes every input edge. -/
theorem build_spec (es : Finset E) (l r : E → V) (s : Finset V) :
    let f := build es l r s
    f ⊆ es ∧ f.card ≤ 2*s.card ∧
      ∀ e ∈ inside es l r s, ∃ k ≤ 2*(s.card.log2+1), Trail l r (· ∈ f) (l e) (r e) k := by
  suffices all : ∀ n (s : Finset V), s.card=n →
      let f := build es l r s
      f ⊆ es ∧ f.card ≤ 2*n ∧ ∀ e ∈ inside es l r s,
        ∃ k ≤ 2*(n.log2+1), Trail l r (· ∈ f) (l e) (r e) k by
    exact all _ s rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro s size
    by_cases h : s.Nonempty
    · let u := s.min' h
      have hu : u ∈ s := s.min'_mem h
      let j := radius es l r s u hu
      let x := ball es l r s u j
      let rest := s\x
      let a := treeEdges es l r s u (j+1)
      let b := build es l r rest
      have eq : build es l r s = a ∪ b := by
        rw [build]; simp only [dif_pos h]; rfl
      rw [eq]
      have stop := radius_spec es l r s hu
      change j ≤ s.card.log2 ∧ (ball es l r s u (j+1)).card ≤ 2*x.card at stop
      have decr : rest.card < n := size ▸ smaller es l r s hu j
      obtain ⟨ha,small,reach⟩ := treeEdges_spec es l r s u (j+1)
      obtain ⟨hb,bs,more⟩ := ih _ decr rest rfl
      refine ⟨Finset.union_subset ha hb,?_,?_⟩
      · have left := Finset.card_sdiff_add_card_eq_card (ball_inside es l r s hu j)
        change rest.card+x.card=s.card at left
        have bound : a.card ≤ 2*x.card := small.trans stop.2
        have sum := Finset.card_union_le a b
        change b.card ≤ 2*rest.card at bs
        omega
      · intro e he
        by_cases hits : l e ∈ x ∨ r e ∈ x
        · have ends := closed_neighbor he hits
          obtain ⟨i,ci,left⟩ := reach _ ends.1
          obtain ⟨k,ck,right⟩ := reach _ ends.2
          have bound : j ≤ n.log2 := size ▸ stop.1
          exact ⟨i+k,by omega,(left.reverse.append right).map (fun _ => Finset.mem_union_left _)⟩
        · have he' := Finset.mem_filter.mp he
          have inRest : e ∈ inside es l r rest := by
            apply Finset.mem_filter.mpr
            exact ⟨he'.1,Finset.mem_sdiff.mpr ⟨he'.2.1,fun h => hits (.inl h)⟩,
              Finset.mem_sdiff.mpr ⟨he'.2.2,fun h => hits (.inr h)⟩⟩
          obtain ⟨k,ck,path⟩ := more e inRest
          have lg := log_mono (Nat.le_of_lt decr)
          exact ⟨k,by omega,path.map (fun _ => Finset.mem_union_right _)⟩
    · have empty := Finset.not_nonempty_iff_eq_empty.mp h
      rw [build]
      simp [h,empty,inside]

end Algorithm

end UndirectedSSSP.BallSpanner
