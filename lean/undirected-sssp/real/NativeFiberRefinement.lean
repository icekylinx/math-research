import NativeCappedForest
import NativeOldFibers

/-! Several real roles at one contracted zero component need distinct
physical callbacks. Replace every such leaf by a positive balanced tree
in the given order of occurrences. A zero-price step inside that leaf
can use its forward order. Any price at least the chosen local cap pays
in both directions. Inter-leaf permits survive the replacement. -/

noncomputable section
namespace UndirectedSSSP.NativeFiberRefinement
open MarkTree (Site)
open NativeCappedForest (ClockTree cap capSite graft inject)
open OrderedCuts (rank Below Hierarchy permits)
open CompleteNativeGrid (PositiveWidths)
open NativeRoles (Address)

def depth (k : Nat) := if k≤1 then 0 else (k-1).log2+1

theorem depth_size (k : Nat) : k≤2^depth k ∧ 2^depth k≤2*max 1 k := by
  by_cases small : k≤1
  · simp [depth,small]
  · have less := Nat.lt_log2_self (n := k-1)
    have lower := Nat.log2_self_le (n := k-1) (by omega)
    simp only [depth,ite_eq_right small]
    constructor
    · omega
    · rw [Nat.pow_succ]
      omega

def packet (price : ℝ) : Nat → ClockTree
  | 0 => .vertex false
  | d+1 => .join (packet price d) price (packet price d)

theorem leaves (price : ℝ) (d : Nat) : rank.lpack (packet price d) = 2^d := by
  induction d with
  | zero => rfl
  | succ d ih => simp [packet,rank.lpack,ih,Nat.pow_succ,Nat.mul_two]

theorem positive {price : ℝ} (good : 0<price) (d : Nat) : PositiveWidths (packet price d) := by
  induction d with
  | zero => trivial
  | succ d ih => exact ⟨good,ih,ih⟩

private theorem below (price : ℝ) (d : Nat) : Below price (packet price d) := by
  induction d with
  | zero => trivial
  | succ d ih => exact ⟨le_rfl,ih,ih⟩

theorem ordered (price : ℝ) (d : Nat) : Hierarchy (packet price d) := by
  induction d with
  | zero => trivial
  | succ d ih => exact ⟨below price d,below price d,ih,ih⟩

private def indexed (price : ℝ) (d : Nat) (i : Fin (2^d)) : {u : Site (packet price d) // rank u=i.val} := by
  induction d with
  | zero =>
    refine ⟨.vertex false,?_⟩
    change 0=i.val
    have h:=i.isLt
    simp at h
    omega
  | succ d ih =>
    by_cases left : i.val<2^d
    · let u := ih ⟨i.val,left⟩
      exact ⟨.left u.val,u.property⟩
    · have range : i.val<2^d*2 := (Nat.pow_succ 2 d) ▸ i.isLt
      let j : Fin (2^d) := ⟨i.val-2^d,by omega⟩
      let u := ih j
      refine ⟨.right u.val,?_⟩
      change rank.lpack (packet price d) + rank u.val = i.val
      rw [leaves,u.property]
      change 2^d+(i.val-2^d)=i.val
      omega

def port (price : ℝ) (d : Nat) (i : Fin (2^d)) := (indexed price d i).val

theorem port_rank (price : ℝ) (d : Nat) (i : Fin (2^d)) : rank (port price d i)=i.val := (indexed price d i).property

private theorem forward {t : ClockTree} {fee : ℝ} (x y : Site t) (ord : rank x≤rank y) : permits fee x y := by
  induction t with
  | vertex => cases x; cases y; trivial
  | join l h r il ir =>
    cases x with
    | left a =>
      cases y with
      | left b => exact il _ _ ord
      | right b => trivial
    | right a =>
      cases y with
      | left b =>
        have limit := OrderedCuts.rank_lt b
        change rank.lpack l + rank a ≤ rank b at ord
        omega
      | right b =>
        change rank.lpack l + rank a ≤ rank.lpack l + rank b at ord
        exact ir _ _ (Nat.le_of_add_le_add_left ord)

/-- In a forest of positive widths two distinct physical callbacks
admit a zero price in exactly their increasing DFS order. -/
theorem zero_iff (t : ClockTree) (widths : PositiveWidths t) (x y : Site t) : permits 0 x y ↔ rank x≤rank y := by
  refine ⟨?_,forward x y⟩
  induction t with
  | vertex => cases x; cases y; exact fun _ => le_rfl
  | join l h r il ir =>
    intro paid
    cases x with
    | left a =>
      cases y with
      | left b => exact il widths.2.1 _ _ paid
      | right b => exact (OrderedCuts.rank_lt a).le.trans (Nat.le_add_right ..)
    | right a =>
      cases y with
      | left b => exact False.elim ((not_le.mpr widths.1) paid)
      | right b => exact Nat.add_le_add_left (ir widths.2.2 _ _ paid) _

private def uncap (price : ℝ) : (tree : ClockTree) → Site (cap price tree) → Site tree
  | .vertex _, .vertex b => .vertex b
  | .join l _ _, .left a => .left (uncap price l a)
  | .join _ _ r, .right b => .right (uncap price r b)

private theorem uncap_left (price : ℝ) {t : ClockTree} (u : Site t) : uncap price t (capSite price u)=u := by
  induction u with
  | vertex => rfl
  | left x ih => exact congrArg Site.left ih
  | right y ih => exact congrArg Site.right ih

def origin : (old : ClockTree) → (inside : Site old → ClockTree) → Site (graft old inside) →
    (x : Site old) ×' Site (inside x)
  | .vertex m, _, u => ⟨.vertex m,u⟩
  | .join l h _, inside, .left u =>
    let p := origin l (fun x => inside (.left x)) (uncap h _ u)
    ⟨.left p.1,p.2⟩
  | .join _ h r, inside, .right u =>
    let p := origin r (fun x => inside (.right x)) (uncap h _ u)
    ⟨.right p.1,p.2⟩

theorem origin_inject {old : ClockTree} (inside : Site old → ClockTree) (x : Site old) (u : Site (inside x)) :
    origin old inside (inject inside x u)=⟨x,u⟩ := by
  induction x with
  | vertex => rfl
  | @left l r h x ih =>
    let child := fun z : Site l => inside (.left z)
    change (fun p : (k : Site l) ×' Site (child k) => (⟨.left p.1,p.2⟩ : (k : Site (.join l h r)) ×' Site (inside k)))
      (origin l child (uncap h _ (capSite h (inject child x u)))) = _
    rw [uncap_left,ih child u]
  | @right l r h x ih =>
    let child := fun z : Site r => inside (.right z)
    change (fun p : (k : Site r) ×' Site (child k) => (⟨.right p.1,p.2⟩ : (k : Site (.join l h r)) ×' Site (inside k)))
      (origin r child (uncap h _ (capSite h (inject child x u)))) = _
    rw [uncap_left,ih child u]

variable {n : Nat} {old : ClockTree}
variable (names : Site old → List (Address n)) (price : Site old → ℝ)

abbrev localTree (x : Site old) := packet (price x) (depth (names x).length)
abbrev tree := graft old (localTree names price)

def address (x : Site old) (i : Fin (names x).length) : Site (tree names price) :=
  inject (localTree names price) x (port (price x) _ ⟨i.val,i.isLt.trans_le (depth_size _).1⟩)

def name (u : Site (tree names price)) : Option (Address n) :=
  let atOld := origin old (localTree names price) u
  (names atOld.1)[rank atOld.2]?

/-- All original occurrences have a physical address whose inverse
returns that exact list entry, including siblings with the same role. -/
theorem name_address (x : Site old) (i : Fin (names x).length) :
    name names price (address names price x i)=some ((names x).get i) := by
  let u := port (price x) (depth (names x).length) ⟨i.val,i.isLt.trans_le (depth_size _).1⟩
  let read := fun p : (y : Site old) ×' Site (localTree names price y) => (names p.1)[rank p.2]?
  apply (congrArg read (origin_inject (localTree names price) x u)).trans
  change (names x)[rank u]?=some ((names x).get i)
  rw [show rank u=i.val from port_rank ..]
  exact List.getElem?_eq_getElem i.isLt

theorem physical_positive (outer : PositiveWidths old) (good : ∀ x, 0<price x) : PositiveWidths (tree names price) :=
  NativeCappedForest.graft_positive _ _ outer (fun x => positive (good x) _)

theorem physical_ordered : Hierarchy (tree names price) :=
  NativeCappedForest.graft_ordered _ _ (fun x => ordered (price x) _)

theorem outside {fee : ℝ} (x y : Site old) (different : x≠y) (step : permits fee x y)
    (i : Fin (names x).length) (j : Fin (names y).length) : permits fee (address names price x i) (address names price y j) :=
  NativeCappedForest.inter _ x y _ _ different step

theorem inside {fee : ℝ} (x : Site old) (i j : Fin (names x).length) (funds : i≤j ∨ price x≤fee) :
    permits fee (address names price x i) (address names price x j) := by
  apply NativeCappedForest.intra (localTree names price) x
  rcases funds with dir | cost
  · apply forward
    simp only [port_rank]
    exact dir
  · exact OrderedCuts.permits_below (OrderedCuts.below_mono cost _ (below (price x) _)) _ _

end UndirectedSSSP.NativeFiberRefinement
