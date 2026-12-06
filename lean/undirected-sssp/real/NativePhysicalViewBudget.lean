import NativePhysicalPacketIncome

/-! Flat child overhead is charged once to each retained instruction.
The remaining per-clock charge is the ratio of the actual named stream
span to that clock's compiled unit. Equal-unit shared wrappers contribute
neither a new cursor nor another constant charge. -/
noncomputable section
set_option maxHeartbeats 1600000
namespace UndirectedSSSP.NativePhysicalViewBudget
open scoped NNReal
open NativeColdGeometry (Tree View)
open NativeColdFrontier (Head Child emit children)
open NativePhysicalPacketStreams (words)
open NativeReserveMetricBounds (span)
open NativePhysicalProgramIncome (charge)
open NativeClockGaps (Anchors Leg)
open NativeCappedWaitingCash (income)
variable {A V I : Type} {G : OriginalOutput.Graph V ℝ≥0 I} {pts : Anchors A V}

def roots : {p : Option ℝ}→{t : Tree}→View A p t→Nat
  | _,_,.quiet _ => 0
  | _,_,.real .. => 1
  | _,_,.clock .. => 1
  | _,_,.share _ _ _ l r => roots l+roots r

theorem emitted {w : ℝ} {full t : Tree} (view : View A (some w) t)
    (route : NativeColdTerminal.Route w full t) (tail : List (Child A w full)) :
    (emit view route tail).length=roots view+tail.length := by
  induction t generalizing tail with
  | vertex b => cases view <;> simp [emit,roots,Nat.add_comm]
  | join l u r il ir =>
    cases view with
    | quiet | clock => simp [emit,roots,Nat.add_comm]
    | share w id band left right =>
      rw [emit,il left (.left route),ir right (.right route)]
      simp only [roots,Nat.add_assoc]

theorem children_roots {w : ℝ} {l r : Tree} (left : View A (some w) l) (right : View A (some w) r) :
    (children left right).length=roots left+roots right := by
  rw [children,emitted,emitted]
  simp

variable (dist : A→A→ℝ≥0)

def potential : {p : Option ℝ}→{t : Tree}→View A p t→ℝ
  | _,_,.quiet _ => 0
  | _,_,.real .. => 4
  | _,_,.share _ _ _ l r => potential l+potential r
  | _,_,.clock w _ _ _ _ l r =>
    6+6*(span dist (words l++words r):ℝ)/w+potential l+potential r

theorem nonnegative {p : Option ℝ} {t : Tree} (view : View A p t) : 0≤potential dist view := by
  induction view with
  | quiet => rfl
  | real => norm_num [potential]
  | share w id band l r il ir => exact add_nonneg il ir
  | clock w pos rad id band l r il ir =>
    change 0≤6+6*(span dist (words l++words r):ℝ)/w+potential dist l+potential dist r
    positivity

variable (read : Nat→Option A) (fallback : A) (spare : Nat→ℝ≥0) (roads : ∀a b,Leg G pts a b)

def Funded : {p : Option ℝ}→{t : Tree}→View A p t→Prop
  | _,_,.quiet _ => True
  | _,_,.real .. => True
  | _,_,.share _ _ _ l r => Funded l ∧ Funded r
  | _,_,.clock w _ rad _ _ l r => Funded l ∧ Funded r ∧
    match children l r with
    | [] => True
    | hd::tail => income (NativePhysicalPackets.packet read fallback spare roads hd tail).paths w rad≤
      6*(span dist (words l++words r):ℝ)+2*w+4*(tail.length+1:Nat)*w

theorem bounded {p : Option ℝ} {t : Tree} (view : View A p t)
    (funded : Funded dist read fallback spare roads view) :
    charge read fallback spare roads view+4*roots view≤potential dist view := by
  induction view with
  | quiet => simp [charge,roots,potential]
  | real => simp [charge,roots,potential]
  | share w id band l r il ir =>
    have a := il funded.1
    have b := ir funded.2
    simp only [charge,roots,potential,Nat.cast_add]
    linarith
  | clock w pos rad id band l r il ir =>
    have a := il funded.1
    have b := ir funded.2.1
    have count := children_roots l r
    have nn : 0≤6*(span dist (words l++words r):ℝ)/w := by positivity
    cases selected : children l r with
    | nil =>
      simp only [selected,List.length_nil] at count
      simp only [charge,selected,roots,potential,Nat.cast_one]
      have both : roots l=0 ∧ roots r=0 := by omega
      rw [both.1] at a
      rw [both.2] at b
      simp only [Nat.cast_zero,mul_zero,add_zero] at a b
      linarith
    | cons hd tail =>
      have amount := funded.2.2
      rw [selected] at amount
      have divided := div_le_div_of_nonneg_right amount pos.le
      have eq : (6*(span dist (words l++words r):ℝ)+2*w+4*(tail.length+1:Nat)*w)/w=
          6*(span dist (words l++words r):ℝ)/w+2+4*(tail.length+1:Nat) := by
        field_simp [ne_of_gt pos]
      rw [eq] at divided
      have length : (tail.length+1:Nat)=roots l+roots r := by simpa only [selected,List.length_cons] using count
      rw [length,Nat.cast_add] at divided
      simp only [charge,selected,roots,potential,Nat.cast_one]
      linarith

theorem charge_le {p : Option ℝ} {t : Tree} (view : View A p t)
    (funded : Funded dist read fallback spare roads view) :
    charge read fallback spare roads view≤potential dist view :=
  (le_add_of_nonneg_right (by positivity)).trans (bounded dist read fallback spare roads view funded)

end UndirectedSSSP.NativePhysicalViewBudget
