import NativeAssignedFlatLCA
import NativeSoftBodyEulerWords

/-! Numeric words carried from a plateau's first node to its descendants.
The semantic descent specifies the payload stored in every Euler slot. -/
noncomputable section
namespace UndirectedSSSP.NativeAssignedFlatEulerTags
open NativeCappedForest (ClockTree)
open NativeSoftBodyEulerWords (Word name owner)
open NativePlateauHosts (promote)
open NativeClockLCA (size)
open AffordablePlacement (Container front rear span)
open BarrierOrder (HeightOrdered unit)
variable {t : ClockTree}

def inheritWord (roof : Option Word) (raw : Word) : Word :=
  match roof with
  | none => raw
  | some prior => if prior.unit=raw.unit then prior else raw

theorem price (roof : Option Word) (raw : Word) : (inheritWord roof raw).unit=raw.unit := by
  cases roof with
  | none => rfl
  | some prior => simp only [inheritWord]; split <;> simp_all

def select : {t : ClockTree} → Container t → Nat → Nat → Option Word → Word
  | t,.here,b,e,roof => inheritWord roof (name b e (.here : Container t))
  | .join l w r,.left c,b,e,roof =>
    select c (b+1) (e+1) (some (inheritWord roof (name b e (.here : Container (.join l w r)))))
  | .join l w r,.right c,b,e,roof =>
    select c (b+span l+2) (e+size l+2) (some (inheritWord roof (name b e (.here : Container (.join l w r)))))

private theorem movedLeft {l r : ClockTree} {w : ℝ} (b e : Nat) (c : Container l) :
    name b e (Container.left (r:=r) (w:=w) c)=name (b+1) (e+1) c := by
  simp [name,front,rear,owner,Container.height,Nat.add_assoc,Nat.add_comm]

private theorem movedRight {l r : ClockTree} {w : ℝ} (b e : Nat) (c : Container r) :
    name b e (Container.right (l:=l) (w:=w) c)=name (b+span l+2) (e+size l+2) c := by
  simp [name,front,rear,owner,Container.height,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

private theorem child {s : ClockTree} (shape : HeightOrdered s) (c : Container s) (parent : Word)
    (b e : Nat) (cap : unit s≤parent.unit) :
    (if unit s=c.height then inheritWord (some parent) (name b e (.here : Container s))
     else name b e (promote c))=
    if parent.unit=c.height then parent else name b e (promote c) := by
  by_cases exactUnit : unit s=c.height
  · rw [if_pos exactUnit,NativePlateauHosts.at_top c exactUnit]
    change (if parent.unit=unit s then parent else _)=_
    rw [exactUnit]
  · have small : parent.unit≠c.height := by
      intro eq
      exact exactUnit (le_antisymm (cap.trans eq.le) (Container.height_le shape c))
    rw [if_neg exactUnit,if_neg small]

theorem selected (shape : HeightOrdered t) (c : Container t) (b e : Nat) (roof : Option Word) :
    select c b e roof=if unit t=c.height then inheritWord roof (name b e (.here : Container t))
      else name b e (promote c) := by
  induction c generalizing b e roof with
  | here => simp [select,Container.height]
  | @left l w r c ih =>
    let head := inheritWord roof (name b e (.here : Container (.join l w r)))
    have cost : head.unit=w := price _ _
    change select c (b+1) (e+1) (some head)=if w=c.height then head else _
    rw [ih shape.2.2.1,child shape.2.2.1 c head _ _ (shape.1.trans cost.symm.le),cost]
    by_cases same : w=c.height
    · simp only [if_pos same]
    · simp only [if_neg same,promote,movedLeft]
  | @right l w r c ih =>
    let head := inheritWord roof (name b e (.here : Container (.join l w r)))
    have cost : head.unit=w := price _ _
    change select c (b+span l+2) (e+size l+2) (some head)=if w=c.height then head else _
    rw [ih shape.2.2.2,child shape.2.2.2 c head _ _ (shape.2.1.trans cost.symm.le),cost]
    by_cases same : w=c.height
    · simp only [if_pos same]
    · simp only [if_neg same,promote,movedRight]

theorem actual (shape : HeightOrdered t) (c : Container t) :
    select c 0 0 none=name 0 0 (promote c) := by
  rw [selected shape]
  by_cases same : unit t=c.height
  · rw [if_pos same,NativePlateauHosts.at_top c same];rfl
  · rw [if_neg same]

end UndirectedSSSP.NativeAssignedFlatEulerTags
