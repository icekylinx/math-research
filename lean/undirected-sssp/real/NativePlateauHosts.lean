import NativePhysicalReserveTable
import NativeMemoryAffordableIndex

/-! One host per complete equal-unit native cluster.  Promotion preserves
the selected container's price and includes all of its old sites.  The
preorder table stores the corresponding absolute host ID in one traversal,
so an already selected sparse container needs one indexed host read. -/

noncomputable section
namespace UndirectedSSSP.NativePlateauHosts
open NativeCappedForest (ClockTree)
open AffordablePlacement (Container highest)
open BarrierOrder (HeightOrdered unit)
open NativeClockBlueprint (size)
open NativePhysicalReserveTable (number)
open MarkTree (Site)
variable {t : ClockTree}

def promote : {t : ClockTree}→Container t→Container t
  | _,.here => .here
  | .join _ w _,.left c => if w=c.height then .here else .left (promote c)
  | .join _ w _,.right c => if w=c.height then .here else .right (promote c)

theorem at_top (c : Container t) (same : unit t=c.height) : promote c=Container.here := by
  cases c with
  | here => rfl
  | @left l w r c => change w=c.height at same;simp only [promote,ite_eq_left same]
  | @right l w r c => change w=c.height at same;simp only [promote,ite_eq_left same]

theorem retained (c : Container t) : (promote c).height=c.height := by
  induction c with
  | here => rfl
  | left c ih => simp only [promote];split <;> simp_all [Container.height,unit]
  | right c ih => simp only [promote];split <;> simp_all [Container.height,unit]

theorem contains (c : Container t) : c.Nested (promote c) := by
  induction c with
  | here => trivial
  | left c ih | right c ih => simp only [promote];split <;> first | trivial | exact ih

theorem holds (c : Container t) (x : Site t) (old : c.Holds x) : (promote c).Holds x := by
  induction c with
  | here => trivial
  | left c ih =>
    rw [promote]
    split
    · trivial
    · cases x with
      | left x => exact ih x old
      | right _ => exact False.elim old
  | right c ih =>
    rw [promote]
    split
    · trivial
    · cases x with
      | left _ => exact False.elim old
      | right x => exact ih x old

theorem highest_at (ordered : HeightOrdered t) (c : Container t) (x : Site t) (inside : c.Holds x) :
    promote c=highest c.height x := by
  induction c with
  | here => cases x <;> simp [promote,highest,AffordablePlacement.locate,Container.height,unit]
  | @left l w r c ih =>
    cases x with
    | right _ => exact False.elim inside
    | left x =>
      have bound : c.height≤w := (Container.height_le ordered.2.2.1 c).trans ordered.1
      by_cases same : w=c.height
      · simp [promote,Container.height,AffordablePlacement.highest_left,same]
      · have outside : ¬w≤c.height := by intro h;exact same (le_antisymm h bound)
        simp only [promote,ite_eq_right same,Container.height,AffordablePlacement.highest_left,ite_eq_right outside]
        exact congrArg Container.left (ih ordered.2.2.1 x inside)
  | @right l w r c ih =>
    cases x with
    | left _ => exact False.elim inside
    | right x =>
      have bound : c.height≤w := (Container.height_le ordered.2.2.2 c).trans ordered.2.1
      by_cases same : w=c.height
      · simp [promote,Container.height,AffordablePlacement.highest_right,same]
      · have outside : ¬w≤c.height := by intro h;exact same (le_antisymm h bound)
        simp only [promote,ite_eq_right same,Container.height,AffordablePlacement.highest_right,ite_eq_right outside]
        exact congrArg Container.right (ih ordered.2.2.2 x inside)

def top (roof : Option (ℝ×Nat)) (height : ℝ) (own : Nat) : Nat :=
  match roof with
  | none => own
  | some p => if p.1=height then p.2 else own

def table : (t : ClockTree)→Nat→Option (ℝ×Nat)→List Nat
  | .vertex _,base,roof => [top roof 0 base]
  | .join l w r,base,roof =>
    let host := top roof w base
    host::(table l (base+1) (some (w,host))++table r (base+1+size l) (some (w,host)))

def select : {t : ClockTree}→Container t→Nat→Option (ℝ×Nat)→Nat
  | t,.here,base,roof => top roof (unit t) base
  | .join _ w _,.left c,base,roof => select c (base+1) (some (w,top roof w base))
  | .join l w _,.right c,base,roof => select c (base+1+size l) (some (w,top roof w base))

theorem volume (t : ClockTree) (base : Nat) (roof : Option (ℝ×Nat)) :
    (table t base roof).length=size t := by
  induction t generalizing base roof with
  | vertex => rfl
  | join l w r il ir => simp only [table,List.length_cons,List.length_append,il,ir,size];omega

theorem read (c : Container t) (base : Nat) (roof : Option (ℝ×Nat)) :
    (table t base roof)[number c]?=some (select c base roof) := by
  induction c generalizing base roof with
  | @here tree => cases tree <;> rfl
  | @left l w r c ih =>
    have bound := NativePhysicalReserveTable.below c
    simp only [table,number,Nat.add_comm 1,List.getElem?_cons_succ]
    rw [List.getElem?_append_left (by rw [volume];exact bound)]
    exact ih _ _
  | @right l w r c ih =>
    simp only [table,number]
    rw [show 1+size l+number c=(size l+number c)+1 by omega,List.getElem?_cons_succ]
    rw [List.getElem?_append_right (by rw [volume];omega),volume]
    simpa only [select,Nat.add_sub_cancel_left] using ih (base+1+size l) (some (w,top roof w base))

theorem selected (ordered : HeightOrdered t) (c : Container t) (base : Nat) (roof : Option (ℝ×Nat)) :
    select c base roof=if unit t=c.height then top roof (unit t) base else base+number (promote c) := by
  induction c generalizing base roof with
  | here => simp [select,Container.height]
  | @left l w r c ih =>
    have below : c.height≤unit l := Container.height_le ordered.2.2.1 c
    change select c (base+1) (some (w,top roof w base))=
      if w=c.height then top roof w base else base+number (promote (.left c))
    rw [ih ordered.2.2.1]
    by_cases same : w=c.height
    · have child : unit l=c.height := le_antisymm (same ▸ ordered.1) below
      simp only [child,ite_eq_left same,ite_true,top,same]
    · by_cases child : unit l=c.height
      · rw [ite_eq_left child,ite_eq_right same,top,child,ite_eq_right same,promote,ite_eq_right same,at_top c child]
        simp only [number,Nat.add_zero]
      · simp only [ite_eq_right child,ite_eq_right same,promote,number,Nat.add_assoc]
  | @right l w r c ih =>
    have below : c.height≤unit r := Container.height_le ordered.2.2.2 c
    change select c (base+1+size l) (some (w,top roof w base))=
      if w=c.height then top roof w base else base+number (promote (.right c))
    rw [ih ordered.2.2.2]
    by_cases same : w=c.height
    · have child : unit r=c.height := le_antisymm (same ▸ ordered.2.1) below
      simp only [child,ite_eq_left same,ite_true,top,same]
    · by_cases child : unit r=c.height
      · rw [ite_eq_left child,ite_eq_right same,top,child,ite_eq_right same,promote,ite_eq_right same,at_top c child]
        simp only [number,Nat.add_zero,Nat.add_assoc]
      · simp only [ite_eq_right child,ite_eq_right same,promote,number,Nat.add_assoc]

structure Pass where
  next : Nat
  rows : List Nat
  visits : Nat
  comparisons : Nat

def test : Option (ℝ×Nat)→Nat
  | none => 0
  | some _ => 1

def run : ClockTree→Nat→Option (ℝ×Nat)→List Nat→Pass
  | .vertex _,base,roof,tail => ⟨base+1,top roof 0 base::tail,1,test roof⟩
  | .join l w r,base,roof,tail =>
    let host := top roof w base
    let left := run l (base+1) (some (w,host)) (host::tail)
    let right := run r left.next (some (w,host)) left.rows
    ⟨right.next,right.rows,1+left.visits+right.visits,test roof+left.comparisons+right.comparisons⟩

theorem next (t : ClockTree) (base : Nat) (roof : Option (ℝ×Nat)) (tail : List Nat) :
    (run t base roof tail).next=base+size t := by
  induction t generalizing base roof tail with
  | vertex => rfl
  | join l w r il ir => simp only [run,ir,il,size] <;> omega

theorem rows (t : ClockTree) (base : Nat) (roof : Option (ℝ×Nat)) (tail : List Nat) :
    (run t base roof tail).rows=(table t base roof).reverse++tail := by
  induction t generalizing base roof tail with
  | vertex => rfl
  | join l w r il ir =>
    simp only [run,ir,il,next,table,List.reverse_cons,List.reverse_append,List.append_assoc,
      List.singleton_append]

theorem visits (t : ClockTree) (base : Nat) (roof : Option (ℝ×Nat)) (tail : List Nat) :
    (run t base roof tail).visits=size t := by
  induction t generalizing base roof tail with
  | vertex => rfl
  | join l w r il ir => simp only [run,ir,il,size]

theorem comparisons (t : ClockTree) (base : Nat) (roof : Option (ℝ×Nat)) (tail : List Nat) :
    (run t base roof tail).comparisons≤size t := by
  induction t generalizing base roof tail with
  | vertex => cases roof <;> simp only [run,test,size] <;> omega
  | join l w r il ir =>
    have left := il (base+1) (some (w,top roof w base)) (top roof w base::tail)
    have right := ir (run l (base+1) (some (w,top roof w base)) (top roof w base::tail)).next
      (some (w,top roof w base)) (run l (base+1) (some (w,top roof w base)) (top roof w base::tail)).rows
    have own : test roof≤1 := by cases roof <;> simp only [test] <;> omega
    change test roof+_+_≤1+size l+size r
    omega

def cache (t : ClockTree) : Array Nat := (run t 0 none []).rows.reverse.toArray

theorem cached (t : ClockTree) : cache t=(table t 0 none).toArray := by
  simp only [cache,rows,List.append_nil,List.reverse_reverse]

theorem actual (ordered : HeightOrdered t) (c : Container t) :
    (cache t)[number c]?=some (number (promote c)) := by
  rw [cached,List.getElem?_toArray,read,selected ordered]
  by_cases same : unit t=c.height
  · have root := at_top c same
    simp [same,root,top,number]
  · simp [same]

theorem allocated (t : ClockTree) : (cache t).size=size t := by simp [cached,volume]

theorem work (t : ClockTree) :
    (run t 0 none []).visits+(run t 0 none []).comparisons+(cache t).size≤3*size t := by
  rw [visits,allocated]
  have bound := comparisons t 0 none []
  omega

end UndirectedSSSP.NativePlateauHosts
