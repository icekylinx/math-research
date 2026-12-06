import NativeColdPhysical
import NativeClockMemory

/-! Populate the common range tape in actual physical DFS order. The
initial tree traversal conses into one continuation and visits each named
or virtual leaf once. The original root inverse identifies its handle's
unique physical slot even after both paid relocations. -/

noncomputable section
namespace UndirectedSSSP.NativeColdLeaves

open MarkTree (Site)
open OrderedCuts (rank)
open NativeColdOffers (Handles)
open NativeSplitBlocks (Index)
open NativePhysicalCalendar (Addressing)

def listed (t : MarkTree.Tree ℝ) (name : Site t → X) : List X :=
  match t with
  | .vertex b => [name (.vertex b)]
  | .join l _ r => listed l (name ∘ .left)++listed r (name ∘ .right)

def emit (t : MarkTree.Tree ℝ) (name : Site t → X) (tail : List X) : List X :=
  match t with
  | .vertex b => name (.vertex b)::tail
  | .join l _ r => emit l (name ∘ .left) (emit r (name ∘ .right) tail)

theorem emitted (t : MarkTree.Tree ℝ) (name : Site t → X) (tail : List X) :
    emit t name tail=listed t name++tail := by
  induction t generalizing tail with
  | vertex => rfl
  | join l w r il ir => simp only [emit,listed,il,ir,List.append_assoc]

theorem size (t : MarkTree.Tree ℝ) (name : Site t → X) : (listed t name).length=rank.lpack t := by
  induction t with
  | vertex => rfl
  | join l w r il ir => simp [listed,rank.lpack,il,ir]

theorem reads (t : MarkTree.Tree ℝ) (name : Site t → X) (x : Site t) :
    (listed t name)[rank x]'(by rw [size];exact OrderedCuts.rank_lt x)=name x := by
  induction x with
  | vertex => rfl
  | @left l r w x ih =>
    simp only [listed,rank]
    rw [List.getElem_append_left (by rw [size];exact OrderedCuts.rank_lt x)]
    exact ih _
  | @right l r w x ih =>
    simp only [listed,rank]
    rw [List.getElem_append_right (by rw [size];exact Nat.le_add_right ..)]
    simpa [size] using ih (name ∘ .right)

def decode (t : MarkTree.Tree ℝ) (i : Fin (rank.lpack t)) : Site t :=
  match t with
  | .vertex b => .vertex b
  | .join l _ r =>
    if first : i.val<rank.lpack l then .left (decode l ⟨i.val,first⟩)
    else .right (decode r ⟨i.val-rank.lpack l,by have e := i.isLt;change i.val<rank.lpack l+rank.lpack r at e;omega⟩)

theorem numbered (t : MarkTree.Tree ℝ) (i : Fin (rank.lpack t)) : rank (decode t i)=i.val := by
  induction t with
  | vertex b => have e := i.isLt;change i.val<1 at e;change 0=i.val;omega
  | join l w r il ir =>
    simp only [decode];split
    · rename_i before;exact il ⟨i.val,before⟩
    · rename_i after_;simp only [rank,ir];omega

def width (t : MarkTree.Tree ℝ) := Accounting.bits (rank.lpack t)
def address (t : MarkTree.Tree ℝ) (x : Site t) : Index (width t) :=
  ⟨rank x,(OrderedCuts.rank_lt x).trans Nat.lt_log2_self⟩

/-- Store the enumerated list as an array before indexed padding. -/
def names (t : MarkTree.Tree ℝ) (loc : Site t → Option A) : Vector (Option A) (2^(width t)) :=
  let written := (emit t loc []).toArray
  Vector.ofFn fun i => if hit : i.val<written.size then written[i.val] else none

theorem named (t : MarkTree.Tree ℝ) (loc : Site t → Option A) (x : Site t) :
    (names t loc).get (address t x)=loc x := by
  have hit : rank x<(listed t loc).length := by rw [size];exact OrderedCuts.rank_lt x
  change (names t loc)[(address t x).val]=_
  simp [names,address,emitted,hit,reads]

theorem virtual (t : MarkTree.Tree ℝ) (loc : Site t → Option A) (i : Index (width t)) (padding : rank.lpack t≤i.val) :
    (names t loc).get i=none := by
  change (names t loc)[i.val]=_
  simp [names,emitted,size,not_lt_of_ge padding]

def handles (t : MarkTree.Tree ℝ) (loc : Addressing A T t) (inverse : ∀x a,loc.handle x=some a → loc.address a=x) :
    Handles A (width t) where
  names := names t loc.handle
  position := fun a => address t (loc.address a)
  inverse i a found := by
    by_cases real : i.val<rank.lpack t
    · let x := decode t ⟨i.val,real⟩
      have number : address t x=i := Fin.ext (numbered t ⟨i.val,real⟩)
      have has := named t loc.handle x
      rw [number,found] at has
      rw [inverse x a has.symm,number]
    · rw [virtual t loc.handle i (le_of_not_gt real)] at found;contradiction

end UndirectedSSSP.NativeColdLeaves
