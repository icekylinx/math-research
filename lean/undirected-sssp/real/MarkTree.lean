import Mathlib.Order.MinMax

/-! Linear-time all-roots minimax propagation on an edge-weighted tree. A
`join l w r` attaches the root of r to the root of l by one edge. Each leaf
represents one input vertex. This is the left-child sibling-list construction
with all edge weights displayed. -/
namespace UndirectedSSSP.MarkTree
variable {W : Type u} [LinearOrder W]

inductive Tree (D : Type u) where
  | vertex (isMark : Bool)
  | join (l : Tree D) (w : D) (r : Tree D)

inductive Label (D : Type u) where
  | leaf (value : D)
  | join (left right : Label D)
  deriving Repr

def best : Option W → Option W → Option W
  | none, v => v
  | u, none => u
  | some u, some v => some (min u v)

def over (w : W) : Option W → Option W := Option.map (max w)

def qualifies (a : W) : Option W → Prop
  | none => False
  | some v => v ≤ a

@[simp] theorem qualifies_best (a : W) (u v : Option W) :
    qualifies a (best u v) ↔ qualifies a u ∨ qualifies a v := by
  cases u <;> cases v <;> simp [best, qualifies, min_le_iff]

@[simp] theorem qualifies_over (a w : W) (v : Option W) :
    qualifies a (over w v) ↔ w ≤ a ∧ qualifies a v := by
  cases v <;> simp [over, qualifies, max_le_iff]

/-- Each internal record caches the two children's values in a single sweep. -/
-- Cached values can be infinite; weights and prices have independent types.
inductive Node (D : Type u) where
  | vertex (m : Bool)
  | join (l : Node D) (vl : Option D) (w : D) (r : Node D) (vr : Option D)

def seed (zero : W) (m : Bool) : Option W :=
  if m then some zero else none

def up (zero : W) : Tree W → Node W × Option W
  | .vertex m => (.vertex m, seed zero m)
  | .join l w r =>
    let (ln, vl) := up zero l
    let (rn, vr) := up zero r
    (.join ln vl w rn vr, best vl (over w vr))

def down (zero : W) : Node W → Option W → Label (Option W)
  | .vertex m, ext => .leaf (best (seed zero m) ext)
  | .join l vl w r vr, ext =>
    .join (down zero l (best ext (over w vr))) (down zero r (over w (best ext vl)))

def solve (zero : W) (g : Tree W) : Label (Option W) :=
  down zero (up zero g).1 none

/-- Threshold connectivity has the same recurrences with Boolean OR and AND.
The next invariant is uniform in the threshold, including edge-weight ties. -/
def reachesRoot (a : W) : Tree W → Prop
  | .vertex m => m = true
  | .join l w r => reachesRoot a l ∨ (w ≤ a ∧ reachesRoot a r)

def cutComponents (a : W) : Tree W → Prop → Label Prop
  | .vertex m, ext => .leaf (m = true ∨ ext)
  | .join l w r, ext => .join (cutComponents a l (ext ∨ (w ≤ a ∧ reachesRoot a r)))
    (cutComponents a r (w ≤ a ∧ (ext ∨ reachesRoot a l)))

def Covers (a : W) : Label (Option W) → Label Prop → Prop
  | .leaf v, .leaf p => qualifies a v ↔ p
  | .join x y, .join i j => Covers a x i ∧ Covers a y j
  | _, _ => False

theorem seed_iff {zero a : W} (hz : zero ≤ a) (m : Bool) :
    qualifies a (seed zero m) ↔ m = true := by
  cases m <;> simp [seed, qualifies, hz]

theorem upwards {zero a : W} (hz : zero ≤ a) (g : Tree W) :
    qualifies a (up zero g).2 ↔ reachesRoot a g := by
  induction g with
  | vertex m => exact seed_iff hz m
  | join l w r il ir =>
    simp [up, reachesRoot, qualifies_best, qualifies_over, il, ir]

theorem downwards {zero a : W} (hz : zero ≤ a) (g : Tree W) (ext : Option W)
    (p : Prop) (he : qualifies a ext ↔ p) :
    Covers a (down zero (up zero g).1 ext) (cutComponents a g p) := by
  induction g generalizing ext p with
  | vertex m =>
    simp [up, down, cutComponents, Covers, qualifies_best, seed_iff hz, he]
  | join l w r il ir =>
    simp only [up, down, cutComponents, Covers]
    exact ⟨il _ _ (by simp [he,upwards hz]), ir _ _ (by simp [he,upwards hz])⟩

theorem solve_spec {zero a : W} (hz : zero ≤ a) (g : Tree W) :
    Covers a (solve zero g) (cutComponents a g False) :=
  downwards hz g none False Iff.rfl

/-- An input vertex is the unique occurrence of a leaf in the join tree. -/
inductive Site : Tree W → Type _
  | vertex (m) : Site (.vertex m)
  | left {l r w} : Site l → Site (.join l w r)
  | right {l r w} : Site r → Site (.join l w r)

def root : (g : Tree W) → Site g
  | .vertex m => .vertex m
  | .join l _ _ => .left (root l)

def mark : {g : Tree W} → Site g → Prop
  | _, .vertex m => m = true
  | _, .left x => mark x
  | _, .right x => mark x

/-- Two sites lie in the same component of the forest cut above threshold a.
The cross cases use precisely the joining edge; the within cases use the
unique path in the corresponding original subtree. -/
def connected (a : W) : {g : Tree W} → Site g → Site g → Prop
  | _, .vertex _, .vertex _ => True
  | _, .left x, .left y => connected a x y
  | _, .right x, .right y => connected a x y
  | .join l w r, .left x, .right y =>
    connected a x (root l) ∧ w ≤ a ∧ connected a (root r) y
  | .join l w r, .right x, .left y =>
    connected a x (root r) ∧ w ≤ a ∧ connected a (root l) y

theorem self_connected (a : W) {g : Tree W} (x : Site g) : connected a x x := by
  induction x with
  | vertex m => trivial
  | left x ih => exact ih
  | right x ih => exact ih

theorem symm_connected (a : W) {g : Tree W} (x y : Site g) :
    connected a x y → connected a y x := by
  induction g with
  | vertex m => cases x; cases y; exact id
  | join l w r il ir =>
    cases x <;> cases y <;> simp only [connected]
    · apply il
    · exact fun ⟨hx,hw,hy⟩ => ⟨ir _ _ hy,hw,il _ _ hx⟩
    · exact fun ⟨hx,hw,hy⟩ => ⟨il _ _ hy,hw,ir _ _ hx⟩
    · apply ir

theorem trans_connected (a : W) {g : Tree W} (x y z : Site g) :
    connected a x y → connected a y z → connected a x z := by
  induction g with
  | vertex m => cases x; cases y; cases z; simp [connected]
  | join l w r il ir =>
    cases x <;> cases y <;> cases z <;> simp only [connected]
    · apply il
    · exact fun h ⟨u,v,k⟩ => ⟨il _ _ _ h u,v,k⟩
    · exact fun ⟨i,_,_⟩ ⟨_,_,k⟩ => il _ _ _ i k
    · exact fun ⟨i,j,k⟩ h => ⟨i,j,ir _ _ _ k h⟩
    · exact fun ⟨i,j,k⟩ h => ⟨i,j,il _ _ _ k h⟩
    · exact fun ⟨i,_,_⟩ ⟨_,_,k⟩ => ir _ _ _ i k
    · exact fun h ⟨u,v,k⟩ => ⟨ir _ _ _ h u,v,k⟩
    · apply ir

inductive EdgeAt (a : W) : {g : Tree W} → Site g → Site g → Prop
  | left {l w r} {x y : Site l} : EdgeAt a x y → @EdgeAt a (.join l w r) (.left x) (.left y)
  | right {l w r} {x y : Site r} : EdgeAt a x y → @EdgeAt a (.join l w r) (.right x) (.right y)
  | forward {l w r} : w ≤ a → @EdgeAt a (.join l w r) (.left (root l)) (.right (root r))
  | backward {l w r} : w ≤ a → @EdgeAt a (.join l w r) (.right (root r)) (.left (root l))

theorem edge_connected {a : W} {g : Tree W} {x y : Site g} (e : EdgeAt a x y) :
    connected a x y := by
  induction e with
  | left _ ih => exact ih
  | right _ ih => exact ih
  | forward h => exact ⟨self_connected _ _, h, self_connected _ _⟩
  | backward h => exact ⟨self_connected _ _, h, self_connected _ _⟩

theorem root_reaches (a : W) (g : Tree W) :
    reachesRoot a g ↔ ∃ x : Site g, mark x ∧ connected a (root g) x := by
  induction g with
  | vertex m =>
    constructor
    · exact fun hm => ⟨.vertex m, hm, trivial⟩
    · rintro ⟨x,h,_⟩; cases x; exact h
  | join l w r il ir =>
    constructor
    · rintro (left | ⟨h,right⟩)
      · obtain ⟨x,m,c⟩ := il.mp left
        exact ⟨.left x,m,c⟩
      · obtain ⟨x,m,c⟩ := ir.mp right
        exact ⟨.right x,m,self_connected _ _,h,c⟩
    · rintro ⟨x,m,c⟩
      cases x with
      | left x => exact Or.inl (il.mpr ⟨x,m,c⟩)
      | right x => exact Or.inr ⟨c.2.1,ir.mpr ⟨x,m,c.2.2⟩⟩

open Relation (ReflTransGen)

theorem connected_walk {a : W} {g : Tree W} (x y : Site g) :
    connected a x y ↔ ReflTransGen (EdgeAt a) x y := by
  constructor
  · induction g with
    | vertex m => cases x; cases y; exact fun _ => .refl
    | join l w r il ir =>
      cases x <;> cases y
      · exact fun h => (il _ _ h).lift Site.left (fun _ _ e => e.left)
      · rintro ⟨u,v,k⟩
        exact ((il _ _ u).lift Site.left (fun _ _ e => e.left)).trans
          (.head (.forward v) ((ir _ _ k).lift Site.right (fun _ _ e => e.right)))
      · rintro ⟨u,v,k⟩
        exact ((ir _ _ u).lift Site.right (fun _ _ e => e.right)).trans
          (.head (.backward v) ((il _ _ k).lift Site.left (fun _ _ e => e.left)))
      · exact fun h => (ir _ _ h).lift Site.right (fun _ _ e => e.right)
  · intro p
    induction p with
    | refl => exact self_connected _ _
    | tail _ e ih => exact trans_connected _ _ _ _ ih (edge_connected e)

def readQual (a : W) : {g : Tree W} → Site g → Label (Option W) → Prop
  | _, .vertex _, .leaf v => qualifies a v
  | _, .left x, .join l _ => readQual a x l
  | _, .right x, .join _ r => readQual a x r
  | _, _, _ => False

def readProp : {g : Tree W} → Site g → Label Prop → Prop
  | _, .vertex _, .leaf p => p
  | _, .left x, .join l _ => readProp x l
  | _, .right x, .join _ r => readProp x r
  | _, _, _ => False

theorem covers_at {a : W} {g : Tree W} (x : Site g)
    {l : Label (Option W)} {r : Label Prop} (h : Covers a l r) :
    readQual a x l ↔ readProp x r := by
  induction x generalizing l r with
  | vertex m => cases l <;> cases r <;> simp_all [Covers,readQual,readProp]
  | left x ih =>
    cases l <;> cases r <;> simp_all [Covers,readQual,readProp]
    exact ih h.1
  | right x ih =>
    cases l <;> cases r <;> simp_all [Covers,readQual,readProp]
    exact ih h.2

theorem components_at (a : W) {g : Tree W} (x : Site g) (p : Prop) :
    readProp x (cutComponents a g p) ↔
    (∃ y : Site g, mark y ∧ connected a x y) ∨ (connected a x (root g) ∧ p) := by
  induction x generalizing p with
  | vertex m =>
    constructor
    · rintro (h | e)
      · exact Or.inl ⟨.vertex m,h,trivial⟩
      · exact Or.inr ⟨trivial,e⟩
    · rintro (⟨y,h,_⟩ | ⟨_,e⟩)
      · cases y; exact Or.inl h
      · exact Or.inr e
  | @left l r w x ih =>
    simp only [cutComponents,readProp,ih,root_reaches]
    constructor
    · rintro (⟨y,m,h⟩ | ⟨k,hp | ⟨hw,y,m,h⟩⟩)
      · exact Or.inl ⟨.left y,m,h⟩
      · exact Or.inr ⟨k,hp⟩
      · exact Or.inl ⟨.right y,m,k,hw,h⟩
    · rintro (⟨y,m,h⟩ | ⟨k,hp⟩)
      · cases y with
        | left y => exact Or.inl ⟨y,m,h⟩
        | right y => exact Or.inr ⟨h.1,Or.inr ⟨h.2.1,y,m,h.2.2⟩⟩
      · exact Or.inr ⟨k,Or.inl hp⟩
  | @right l r w x ih =>
    simp only [cutComponents,readProp,ih,root_reaches]
    constructor
    · rintro (⟨y,m,h⟩ | ⟨k,hw,hp | ⟨y,m,h⟩⟩)
      · exact Or.inl ⟨.right y,m,h⟩
      · exact Or.inr ⟨⟨k,hw,self_connected _ _⟩,hp⟩
      · exact Or.inl ⟨.left y,m,k,hw,h⟩
    · rintro (⟨y,m,h⟩ | ⟨k,hp⟩)
      · cases y with
        | left y => exact Or.inr ⟨h.1,h.2.1,Or.inr ⟨y,m,h.2.2⟩⟩
        | right y => exact Or.inl ⟨y,m,h⟩
      · exact Or.inr ⟨k.1,k.2.1,Or.inl hp⟩

/-- The returned price qualifies at a threshold precisely when the original
weighted tree contains a path to a marked vertex through eligible edges. -/
theorem exact_all_sites {zero a : W} (hz : zero ≤ a) {g : Tree W} (x : Site g) :
    readQual a x (solve zero g) ↔ ∃ y : Site g, mark y ∧ ReflTransGen (EdgeAt a) x y := by
  rw [covers_at x (solve_spec hz g), components_at]
  simp only [and_false, or_false]
  exact exists_congr (fun y => and_congr_right (fun _ => connected_walk x y))

/-- Both passes perform a constant number of local operations per join and
one at each leaf. The count is expressed in the original vertex count. -/
def vertices : Tree W → Nat
  | .vertex _ => 1
  | .join l _ r => vertices l + vertices r

def visits : Tree W → Nat
  | .vertex _ => 1
  | .join l _ r => visits l + visits r + 1

omit [LinearOrder W] in
theorem two_pass_visits (g : Tree W) : 2 * visits g + 2 = 4 * vertices g := by
  induction g with
  | vertex m => rfl
  | join l w r il ir => simp only [vertices, visits]; omega

end UndirectedSSSP.MarkTree
