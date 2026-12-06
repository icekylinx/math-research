import NativePocketOrigin

/-! Refine the marks of each old leaf into physical callback leaves.
A prefix traversal reads one local mark array per old leaf. The graft
carries ancestor ceilings downward and stores each microtree only once. -/

noncomputable section
namespace UndirectedSSSP.NativeCallbackLeaves
open NativeZeroGraft (Shell plain item port put Positive)
open NativeCappedForest (ClockTree)
open NativeRoles (Address)
open NativeFiberRefinement (depth packet)
open MarkTree (Site)
open OrderedCuts (rank permits Below Hierarchy)
variable {n : Nat}
structure Slot (n : Nat) where
  names : Array (Address n)
  price : ℝ

def Slot.tree (a : Slot n) := packet a.price (depth a.names.size)

def Slot.site (a : Slot n) (i : Fin a.names.size) : Site a.tree :=
  NativeFiberRefinement.port a.price _ ⟨i.val,i.isLt.trans_le (NativeFiberRefinement.depth_size _).1⟩

theorem Slot.rank (a : Slot n) (i : Fin a.names.size) : rank (a.site i)=i.val :=
  NativeFiberRefinement.port_rank ..

theorem Slot.below (a : Slot n) : Below a.price a.tree := by
  change Below a.price (packet a.price (depth a.names.size))
  induction depth a.names.size with
  | zero => trivial
  | succ k ih => exact ⟨le_rfl,ih,ih⟩

variable (data : Nat→Slot n)

def number : ClockTree→Nat→Nat×Shell (Slot n)
  | .vertex _,lo => (lo+1,.pocket (data lo))
  | .join l h r,lo =>
    let left := number l lo
    let right := number r left.1
    (right.1,.branch left.2 h right.2)

theorem extent (t : ClockTree) (lo : Nat) : (number data t lo).1=lo+rank.lpack t := by
  induction t generalizing lo with
  | vertex => rfl
  | join l w r il ir => simp [number,ir,il,rank.lpack,Nat.add_assoc]

def anchor : (t : ClockTree)→(lo : Nat)→Site t→Site (plain (number data t lo).2)
  | .vertex _,_,.vertex _ => .vertex false
  | .join l _ _,lo,.left x => .left (anchor l lo x)
  | .join l _ r,lo,.right y => .right (anchor r (number data l lo).1 y)

theorem indexed (t : ClockTree) (lo : Nat) (x : Site t) :
    item (number data t lo).2 (anchor data t lo x)=data (lo+rank x) := by
  induction x generalizing lo with
  | vertex => exact congrArg data (Nat.add_zero lo).symm
  | left _ ih => exact ih lo
  | @right l r h y ih =>
    change item (number data r (number data l lo).1).2 (anchor data r (number data l lo).1 y)=data (lo+(rank.lpack l+rank y))
    rw [ih,extent,Nat.add_assoc]

theorem ordered (t : ClockTree) (lo : Nat) (x y : Site t) (fee : ℝ) (paid : permits fee x y) :
    permits fee (anchor data t lo x) (anchor data t lo y) := by
  induction t generalizing lo with
  | vertex v => cases x;cases y;trivial
  | join l h r il ir =>
    cases x with
    | left x =>
      cases y with
      | left y => exact il lo x y paid
      | right y => trivial
    | right x =>
      cases y with
      | left y => exact paid
      | right y => exact ir _ x y paid

theorem positive (t : ClockTree) (lo : Nat) (old : CompleteNativeGrid.PositiveWidths t) : Positive (number data t lo).2 := by
  induction t generalizing lo with
  | vertex => trivial
  | join l h r il ir => exact ⟨old.1,il lo old.2.1,ir _ old.2.2⟩

theorem numbers (t : ClockTree) (lo : Nat) (a : Slot n) (held : a∈NativeZeroGraft.groups (number data t lo).2) :
    ∃j,a=data j := by
  induction t generalizing lo with
  | vertex => exact ⟨lo,List.mem_singleton.mp held⟩
  | join l h r il ir =>
    rcases List.mem_append.mp held with left|right
    · exact il lo left
    · exact ir _ right

theorem positive_at (shell : Shell (Slot n)) (b : Option ℝ) (warm : NativeZeroGraft.Warm b)
    (shape : Positive shell) (yes : ∀a∈NativeZeroGraft.groups shell,0<a.price) :
    CompleteNativeGrid.PositiveWidths (put Slot.tree shell b) := by
  induction shell generalizing b with
  | pocket a =>
    have pos := NativeFiberRefinement.positive (yes a (List.mem_singleton_self a)) (depth a.names.size)
    cases b with
    | none => exact pos
    | some h => exact NativeCappedForest.cap_positive warm _ pos
  | branch l h r il ir =>
    have live : 0<NativeZeroGraft.roof b h := by
      cases b with
      | none => exact shape.1
      | some h => exact lt_min warm shape.1
    exact ⟨live,il _ live shape.2.1 (fun a seen => yes a (List.mem_append_left _ seen)),
      ir _ live shape.2.2 (fun a seen => yes a (List.mem_append_right _ seen))⟩

variable (shell : Shell (Slot n))
abbrev output := put Slot.tree shell none

def location (x : Site (plain shell)) (i : Fin (item shell x).names.size) : Site (output shell) :=
  port Slot.tree shell none x ((item shell x).site i)

def name (u : Site (output shell)) : Option (Address n) :=
  let pos := NativePocketOrigin.find Slot.tree shell none u
  (item shell pos.1).names[rank pos.2]?

theorem name_at (x : Site (plain shell)) (i : Fin (item shell x).names.size) :
    name shell (location shell x i)=some ((item shell x).names[i]) := by
  let read (p : (v : Site (plain shell)) ×' Site (item shell v).tree) := (item shell p.1).names[rank p.2]?
  have found := congrArg read (NativePocketOrigin.exact Slot.tree shell none x ((item shell x).site i))
  apply found.trans
  change (item shell x).names[rank ((item shell x).site i)]?=some _
  rw [Slot.rank,Array.getElem?_eq_getElem i.isLt]
  rfl

theorem across (x y : Site (plain shell)) (i : Fin (item shell x).names.size) (j : Fin (item shell y).names.size)
    (fee : ℝ) (apart : x≠y) (paid : permits fee x y) :
    permits fee (location shell x i) (location shell y j) :=
  NativeZeroGraft.external Slot.tree shell none x y _ _ apart paid

theorem within (x : Site (plain shell)) (i j : Fin (item shell x).names.size) (fee : ℝ) (enough : (item shell x).price≤fee) :
    permits fee (location shell x i) (location shell x j) :=
  NativeZeroGraft.internal Slot.tree shell none x _ _
    (OrderedCuts.permits_below (OrderedCuts.below_mono enough _ (item shell x).below) _ _)

end UndirectedSSSP.NativeCallbackLeaves
