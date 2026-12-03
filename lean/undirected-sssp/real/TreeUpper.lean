import MarkTree
import RealWeights

/-! Two-pass additive distance to the nearest mark on the actual input tree.
The same cached tree representation is used by the minimax pass. -/
namespace UndirectedSSSP.TreeUpper
open scoped NNReal
open UndirectedSSSP.MarkTree

abbrev W := NNReal

noncomputable section

def shift (w : W) : Option W → Option W := Option.map (w+·)

def up : MarkTree.Tree W → Node W × Option W
  | .vertex m => (.vertex m, seed 0 m)
  | .join l w r =>
    let (ln,vl) := up l
    let (rn,vr) := up r
    (.join ln vl w rn vr, best vl (shift w vr))

def down : Node W → Option W → Label (Option W)
  | .vertex m, ext => .leaf (best (seed 0 m) ext)
  | .join l vl w r vr, ext =>
    .join (down l (best ext (shift w vr))) (down r (shift w (best ext vl)))

def solve (g : MarkTree.Tree W) := down (up g).1 none

def get : {g : MarkTree.Tree W} → Site g → Label (Option W) → Option W
  | _, .vertex _, .leaf v => v
  | _, .left x, .join l _ => get x l
  | _, .right x, .join _ r => get x r
  | _, _, _ => none

/-- The sum on the actual unique tree route. -/
def distance : {g : MarkTree.Tree W} → Site g → Site g → W
  | _, .vertex _, .vertex _ => 0
  | _, .left x, .left y => distance x y
  | _, .right x, .right y => distance x y
  | .join l w r, .left x, .right y => distance x (root l) + w + distance (root r) y
  | .join l w r, .right x, .left y => distance x (root r) + w + distance (root l) y

@[simp] theorem distance_self {g : MarkTree.Tree W} (x : Site g) : distance x x = 0 := by
  induction x with
  | vertex m => rfl
  | left x ih => exact ih
  | right x ih => exact ih

theorem distance_symm {g : MarkTree.Tree W} (x y : Site g) : distance x y = distance y x := by
  induction g with
  | vertex m => cases x; cases y; rfl
  | join l w r il ir =>
    cases x <;> cases y
    · exact il _ _
    · simp only [distance]; rw [il,ir]; ac_rfl
    · simp only [distance]; rw [ir,il]; ac_rfl
    · exact ir _ _

@[simp] theorem shift_none (w : W) : shift w none = none := rfl
@[simp] theorem shift_some (w v : W) : shift w (some v) = some (w+v) := rfl

theorem shift_best (w : W) (u v : Option W) : shift w (best u v) = best (shift w u) (shift w v) := by
  cases u <;> cases v <;> simp [best,shift,min_def]
  split <;> rfl

theorem shift_shift (a b : W) (u : Option W) : shift a (shift b u) = shift (a+b) u := by
  cases u <;> simp [shift,add_assoc]

theorem upward (g : MarkTree.Tree W) (off bound : W) :
    qualifies bound (shift off (up g).2) ↔
      ∃ y : Site g, mark y ∧ off+distance (root g) y ≤ bound := by
  induction g generalizing off with
  | vertex m =>
    cases m <;> simp only [up,seed,root,shift,qualifies,Option.map,add_zero,
      Bool.false_eq_true,↓reduceIte]
    · constructor
      · exact False.elim
      · rintro ⟨y,h,_⟩; cases y; simp [mark] at h
    · constructor
      · exact fun h => ⟨.vertex true,rfl,by simpa [distance] using h⟩
      · rintro ⟨y,_,h⟩; cases y; simpa [distance] using h
  | join l w r il ir =>
    simp only [up,shift_best,shift_shift,qualifies_best,il,ir]
    constructor
    · rintro (⟨y,hm,hd⟩ | ⟨y,hm,hd⟩)
      · exact ⟨.left y,hm,hd⟩
      · exact ⟨.right y,hm,by simpa [root,distance,add_assoc] using hd⟩
    · rintro ⟨y,hm,hd⟩
      cases y with
      | left y => exact Or.inl ⟨y,hm,hd⟩
      | right y => exact Or.inr ⟨y,hm,by simpa [root,distance,add_assoc] using hd⟩

theorem downward {g : MarkTree.Tree W} (x : Site g) (ext : Option W) (bound : W) :
    qualifies bound (get x (down (up g).1 ext)) ↔
      (∃ y : Site g, mark y ∧ distance x y ≤ bound) ∨
      qualifies bound (shift (distance x (root g)) ext) := by
  induction x generalizing ext with
  | vertex m =>
    simp only [up,down,get,qualifies_best,root,distance]
    have zshift : shift 0 ext = ext := by cases ext <;> simp [shift]
    rw [zshift, seed_iff (zero_le : 0 ≤ bound)]
    constructor
    · rintro (hm|other)
      · exact Or.inl ⟨.vertex m,hm,zero_le⟩
      · exact Or.inr other
    · rintro (⟨y,hm,_⟩|other)
      · cases y; exact Or.inl hm
      · exact Or.inr other
  | @left l r w x ih =>
    simp only [up,down,get,ih,shift_best,shift_shift,qualifies_best,upward]
    constructor
    · rintro (⟨y,hm,hd⟩ | remote | ⟨y,hm,hd⟩)
      · exact Or.inl ⟨.left y,hm,hd⟩
      · exact Or.inr remote
      · exact Or.inl ⟨.right y,hm,hd⟩
    · rintro (⟨y,hm,hd⟩|remote)
      · cases y with
        | left y => exact Or.inl ⟨y,hm,hd⟩
        | right y => exact Or.inr (Or.inr ⟨y,hm,hd⟩)
      · exact Or.inr (Or.inl remote)
  | @right l r w x ih =>
    simp only [up,down,get,ih,shift_shift,shift_best,qualifies_best,upward]
    constructor
    · rintro (⟨y,hm,hd⟩ | remote | ⟨y,hm,hd⟩)
      · exact Or.inl ⟨.right y,hm,hd⟩
      · exact Or.inr (by simpa [root,distance] using remote)
      · exact Or.inl ⟨.left y,hm,hd⟩
    · rintro (⟨y,hm,hd⟩|remote)
      · cases y with
        | left y => exact Or.inr (Or.inr ⟨y,hm,hd⟩)
        | right y => exact Or.inl ⟨y,hm,hd⟩
      · exact Or.inr (Or.inl (by simpa [root,distance] using remote))

/-- Every price output by the two actual passes is the exact tree distance
to the marked set. The threshold statement also covers the empty mark set. -/
theorem exact {g : MarkTree.Tree W} (x : Site g) (bound : W) :
    qualifies bound (get x (solve g)) ↔ ∃ y : Site g, mark y ∧ distance x y ≤ bound := by
  simpa [solve,qualifies] using downward x none bound

inductive Edge : {g : MarkTree.Tree W} → Site g → W → Site g → Prop
  | left {l r w} {x y : Site l} : Edge x c y →
      @Edge (.join l w r) (.left x) c (.left y)
  | right {l r w} {x y : Site r} : Edge x c y →
      @Edge (.join l w r) (.right x) c (.right y)
  | forward (l w r) : @Edge (.join l w r) (.left (root l)) w (.right (root r))
  | backward (l w r) : @Edge (.join l w r) (.right (root r)) w (.left (root l))

/-- A length- and hop-indexed walk. Concatenation and maps below retain the
actual incidences, including the two original endpoints of a join. -/
inductive Route {V : Type*} (e : V → W → V → Prop) : V → V → Nat → W → Prop
  | nil (x) : Route e x x 0 0
  | cons : e x w y → Route e y z n s → Route e x z (n+1) (w+s)

theorem Route.append {V : Type*} {e : V → W → V → Prop}
    {x y z : V} {a b : W} {n m : Nat} (p : Route e x y n a) (q : Route e y z m b) :
    Route e x z (n+m) (a+b) := by
  induction p with
  | nil => simpa using q
  | cons edge _ ih =>
    simpa [Nat.succ_add,add_assoc] using Route.cons edge (ih q)

theorem Route.lift {V V' : Type*} {e : V → W → V → Prop} {e' : V' → W → V' → Prop}
    (f : V → V') (preserves : ∀ {x w y}, e x w y → e' (f x) w (f y))
    {x y : V} {n : Nat} {s : W} (p : Route e x y n s) : Route e' (f x) (f y) n s := by
  induction p with
  | nil => exact .nil _
  | cons edge _ ih => exact .cons (preserves edge) ih

theorem distance_attained {g : MarkTree.Tree W} (x y : Site g) :
    ∃ n, Route Edge x y n (distance x y) := by
  induction g with
  | vertex m => cases x; cases y; exact ⟨0,.nil _⟩
  | join l w r il ir =>
    cases x <;> cases y
    · obtain ⟨n,p⟩ := il _ _
      exact ⟨n,p.lift Site.left (fun h => h.left)⟩
    · rename_i x y
      obtain ⟨n,p⟩ := il x (root l)
      obtain ⟨m,q⟩ := ir (root r) y
      have p' : Route Edge (@Site.left _ l r w x) (.left (root l)) _ _ :=
        p.lift Site.left (fun h => h.left)
      have q' : Route Edge (@Site.right _ l r w (root r)) (.right y) _ _ :=
        q.lift Site.right (fun h => h.right)
      exact ⟨_,by simpa [distance,add_assoc] using p'.append (.cons (.forward l w r) q')⟩
    · rename_i x y
      obtain ⟨n,p⟩ := ir x (root r)
      obtain ⟨m,q⟩ := il (root l) y
      have p' : Route Edge (@Site.right _ l r w x) (.right (root r)) _ _ :=
        p.lift Site.right (fun h => h.right)
      have q' : Route Edge (@Site.left _ l r w (root l)) (.left y) _ _ :=
        q.lift Site.left (fun h => h.left)
      exact ⟨_,by simpa [distance,add_assoc] using p'.append (.cons (.backward l w r) q')⟩
    · obtain ⟨n,p⟩ := ir _ _
      exact ⟨n,p.lift Site.right (fun h => h.right)⟩

theorem edge_triangle {g : MarkTree.Tree W} {x y : Site g} {w : W} (e : Edge x w y)
    (z : Site g) : distance x z ≤ w + distance y z := by
  induction e with
  | @left c l r j x y _ ih =>
    cases z with
    | left q => exact ih q
    | right q =>
      have h := add_le_add_left (add_le_add_left (ih (root l)) j) (distance (root r) q)
      simpa [distance,add_assoc] using h
  | @right c l r j x y _ ih =>
    cases z with
    | right q => exact ih q
    | left q =>
      have h := add_le_add_left (add_le_add_left (ih (root r)) j) (distance (root l) q)
      simpa [distance,add_assoc] using h
  | forward l w r =>
    cases z <;> simp [distance,add_assoc]
    exact (le_add_of_nonneg_left (zero_le : 0 ≤ w)).trans (le_add_of_nonneg_left (zero_le : 0 ≤ w))
  | backward l w r =>
    cases z <;> simp [distance,add_assoc]
    exact (le_add_of_nonneg_left (zero_le : 0 ≤ w)).trans (le_add_of_nonneg_left (zero_le : 0 ≤ w))

theorem distance_lower {g : MarkTree.Tree W} {x y : Site g} {n : Nat} {s : W}
    (p : Route Edge x y n s) : distance x y ≤ s := by
  induction p with
  | nil => simp
  | @cons x w y z n s e _ ih =>
    exact (edge_triangle e z).trans (add_le_add_right ih w)

/-- A canonical tree route realizes the selected output and no other tree
walk to any marked site can be better. -/
theorem solve_walk_semantics {g : MarkTree.Tree W} (x : Site g) (b : W) :
    qualifies b (get x (solve g)) ↔
      ∃ y : Site g, mark y ∧ ∃ n s, Route Edge x y n s ∧ s ≤ b := by
  rw [exact]
  constructor
  · rintro ⟨y,hm,within⟩
    obtain ⟨n,p⟩ := distance_attained x y
    exact ⟨y,hm,n,_,p,within⟩
  · rintro ⟨y,hm,_,_,p,within⟩
    exact ⟨y,hm,(distance_lower p).trans within⟩

def peak : {g : MarkTree.Tree W} → Site g → Site g → W
  | _, .vertex _, .vertex _ => 0
  | _, .left x, .left y => peak x y
  | _, .right x, .right y => peak x y
  | .join l w r, .left x, .right y => max (peak x (root l)) (max w (peak (root r) y))
  | .join l w r, .right x, .left y => max (peak x (root r)) (max w (peak (root l) y))

theorem peak_iff {g : MarkTree.Tree W} (x y : Site g) (b : W) :
    peak x y ≤ b ↔ connected b x y := by
  induction g with
  | vertex m => cases x; cases y; simp [peak,connected]
  | join l w r il ir => cases x <;> cases y <;> simp [peak,connected,max_le_iff,il,ir]

theorem get_qual {g : MarkTree.Tree W} (x : Site g) (lab : Label (Option W)) (a : W) :
    qualifies a (get x lab) ↔ readQual a x lab := by
  induction x generalizing lab with
  | vertex m => cases lab <;> rfl
  | left _ ih => cases lab with
    | leaf _ => rfl
    | join l _ => exact ih l
  | right _ ih => cases lab with
    | leaf _ => rfl
    | join _ r => exact ih r

/-- Exact, attained minimax and additive tree bounds on the *same* original
tree, by its two actual upward/downward algorithms. -/
theorem paired_prices {g : MarkTree.Tree W} (x : Site g) (a : W) :
    (qualifies a (get x (MarkTree.solve 0 g)) ↔ ∃ q : Site g, mark q ∧ peak x q ≤ a) ∧
    (qualifies a (get x (solve g)) ↔ ∃ q : Site g, mark q ∧ distance x q ≤ a) := by
  refine ⟨?_, exact x a⟩
  rw [get_qual,exact_all_sites (zero_le : 0 ≤ a)]
  exact exists_congr (fun q => and_congr_right (fun _ =>
    (connected_walk x q).symm.trans (peak_iff x q a).symm))

theorem peak_le_distance {g : MarkTree.Tree W} (x y : Site g) : peak x y ≤ distance x y := by
  induction g with
  | vertex m => cases x; cases y; exact le_rfl
  | join l w r il ir =>
    cases x <;> cases y
    · exact il _ _
    · simp only [peak,distance,max_le_iff]
      exact ⟨(il _ _).trans ((le_add_of_nonneg_right (zero_le : 0 ≤ w)).trans
        (le_add_of_nonneg_right zero_le)),
        (le_add_of_nonneg_left zero_le).trans (le_add_of_nonneg_right zero_le),
        (ir _ _).trans (le_add_of_nonneg_left zero_le)⟩
    · simp only [peak,distance,max_le_iff]
      exact ⟨(ir _ _).trans ((le_add_of_nonneg_right (zero_le : 0 ≤ w)).trans
        (le_add_of_nonneg_right zero_le)),
        (le_add_of_nonneg_left zero_le).trans (le_add_of_nonneg_right zero_le),
        (il _ _).trans (le_add_of_nonneg_left zero_le)⟩
    · exact ir _ _

private theorem threshold_minimum {α : Type*} (marked : α → Prop) (f : α → W)
    (opt : Option W) (h : ∀ a, qualifies a opt ↔ ∃ q, marked q ∧ f q ≤ a)
    (nonempty : ∃ q, marked q) :
    ∃ p, opt = some p ∧ (∃ q, marked q ∧ f q = p) ∧ ∀ q, marked q → p ≤ f q := by
  obtain ⟨q,mq⟩ := nonempty
  have valid := (h (f q)).mpr ⟨q,mq,le_rfl⟩
  cases opt with
  | none => exact valid.elim
  | some p =>
    have least : ∀ q, marked q → p ≤ f q := fun q mq => (h _).mpr ⟨q,mq,le_rfl⟩
    obtain ⟨q',mq',within⟩ := (h p).mp le_rfl
    exact ⟨p,rfl,⟨q',mq',le_antisymm within (least _ mq')⟩,least⟩

/-- The two numeric values are finite, attained, ordered, and are the actual
outputs of the passes whenever the input tree has a mark. -/
theorem attained_pair {g : MarkTree.Tree W} (x : Site g) (nonempty : ∃ q : Site g, mark q) :
    ∃ b U, get x (MarkTree.solve 0 g) = some b ∧ get x (solve g) = some U ∧ b ≤ U ∧
      (∃ q, mark q ∧ peak x q = b) ∧ (∀ q, mark q → b ≤ peak x q) ∧
      (∃ q, mark q ∧ distance x q = U) ∧ (∀ q, mark q → U ≤ distance x q) := by
  obtain ⟨b,hb,bhit,bmin⟩ := threshold_minimum mark (peak x) _ (fun a => (paired_prices x a).1) nonempty
  obtain ⟨U,hU,Uhit,Umin⟩ := threshold_minimum mark (distance x) _ (fun a => (paired_prices x a).2) nonempty
  obtain ⟨q,mq,hq⟩ := Uhit
  exact ⟨b,U,hb,hU,(bmin q mq).trans ((peak_le_distance x q).trans_eq hq),bhit,bmin,⟨q,mq,hq⟩,Umin⟩

/-- Running both preprocessing programs performs four visits to each tree
record. The count includes leaves, joins, and both downward sweeps. -/
theorem paired_visits (g : MarkTree.Tree W) : 4 * visits g + 4 = 8 * vertices g := by
  have := two_pass_visits g
  omega

end
end UndirectedSSSP.TreeUpper
