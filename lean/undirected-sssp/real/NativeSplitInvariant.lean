import NativeSplitValues
import NativeSplitMasks

/-! The actual nested arrays represent one global cut history. Unbroken
upper proxies store the minimum of their entire underlying physical
block. All recursive descriptions below are erased propositions. -/

noncomputable section
namespace UndirectedSSSP.NativeSplitInvariant

open NativeSplitBlocks (Index Block Slot outer inner block slot embed)
open NativeSplitRegisters (Price)
open NativeSplitBank (Bank fill price lower cut)
open NativeSplitValues (Minimum)
open NativeSplitScopes (fragment upper broken)
open NativeSplitPartition (Matches)

def Correct : (k h : Nat) → Bank k h → (Index h → Prop) → Prop
  | 0,_,p,cuts => Matches p cuts
  | k+1,h,p,cuts =>
    Matches p.upper (upper cuts) ∧
    (∀ b,p.broken.get b=true ↔ broken cuts b) ∧
    (∀ b,Correct k (inner h) (p.lower.get b) (fragment cuts b)) ∧
    (∀ b,¬broken cuts b →
      Minimum (price k (inner h) (p.lower.get b)) (p.upper.tape.cells.regs.price.get b))

theorem initial (k h : Nat) (v : Vector Price (2^h)) :
    Correct k h (fill k h v).bank (fun _ => False) := by
  induction k generalizing h with
  | zero => exact NativeSplitPartition.initial h v
  | succ k ih =>
    let empty_ : Index h → Prop := fun _ => False
    let data (b : Block h) := Vector.ofFn fun j : Slot h => v.get (embed b j)
    let children := Vector.ofFn fun b : Block h => fill k (inner h) (data b)
    let names := children.map NativeSplitBank.Built.bank
    let quotes := children.map NativeSplitBank.Built.best
    let pool := NativeSplitService.initial (outer h) quotes
    have members (b : Block h) : names.get b=(fill k (inner h) (data b)).bank := by
      change (children.map _)[b.val]=_;simp [children]
    have costs (b : Block h) : quotes.get b=(fill k (inner h) (data b)).best := by
      change (children.map _)[b.val]=_;simp [children]
    have edges : upper empty_=(fun _ => False) := by funext b;simp [upper,empty_]
    have sub (b : Block h) : fragment empty_ b=(fun _ => False) := by funext j;simp [fragment,empty_]
    refine ⟨?_,?_,?_,?_⟩
    · change Matches pool (upper empty_);rw [edges];exact NativeSplitPartition.initial ..
    · intro b
      change (Vector.replicate (2^(outer h)) false)[b.val]=true ↔ broken empty_ b
      simp [broken,sub]
    · intro b
      change Correct k (inner h) (names.get b) (fragment empty_ b)
      rw [members,sub];exact ih _ _
    · intro b _
      change Minimum (price k (inner h) (names.get b)) (quotes.get b)
      rw [members,costs]
      have ok := NativeSplitValues.filled k (inner h) (data b)
      have same : price k (inner h) (fill k (inner h) (data b)).bank=(data b).get := funext ok.1
      rw [same];exact ok.2

theorem smaller {v : I → Price} {z : Price} (old : Minimum v z) (i : I) (a : Price) [DecidableEq I] :
    Minimum (fun j => if i=j then min (v j) a else v j) (min z a) := by
  obtain ⟨⟨w,attains⟩,all⟩ := old
  constructor
  · by_cases early : a≤z
    · refine ⟨i,?_⟩
      simp [min_eq_right early,min_eq_right (early.trans (all i))]
    · refine ⟨w,?_⟩
      by_cases eq : i=w <;> simp [eq,attains,min_eq_left (le_of_not_ge early)]
  · intro j
    by_cases eq : i=j
    · simp [eq,min_le_min_right a (all j)]
    · simp [eq,(min_le_left z a).trans (all j)]

theorem decreased (k h : Nat) (p : Bank k h) {cuts : Index h → Prop} (good : Correct k h p cuts)
    (i : Index h) (v : ℝ) : Correct k h (lower k h p i v).state cuts := by
  induction k generalizing h with
  | zero => exact NativeSplitPartition.lowered good i v
  | succ k ih =>
    let b := block i
    let j := slot i
    let child := lower k (inner h) (p.lower.get b) j v
    let parent := if p.broken.get b then p.upper else NativeSplitService.lower p.upper b v
    have upper_ : Matches parent (upper cuts) := by
      dsimp only [parent];split
      · exact good.1
      · exact NativeSplitPartition.lowered good.1 b v
    refine ⟨upper_,good.2.1,?_,?_⟩
    · intro q
      change Correct k (inner h) ((NativeSplitRegisters.put p.lower b child.state).get q) _
      rw [NativeSplitRegisters.at_put];split
      · rename_i eq;subst q;exact ih _ _ (good.2.2.1 b) j
      · exact good.2.2.1 q
    · intro q free
      change Minimum (price k (inner h) ((NativeSplitRegisters.put p.lower b child.state).get q))
        (parent.tape.cells.regs.price.get q)
      rw [NativeSplitRegisters.at_put]
      by_cases same : b=q
      · subst q
        have unbroken : ¬p.broken.get b=true := fun yes => free ((good.2.1 b).mp yes)
        rw [ite_eq_left rfl]
        have newTop : parent.tape.cells.regs.price.get b=min (p.upper.tape.cells.regs.price.get b) (v:Price) := by
          dsimp only [parent];rw [ite_eq_right unbroken]
          change (NativeSplitRegisters.put _ b _).get b=_
          simp
        rw [newTop]
        have names : price k (inner h) child.state=fun y => if j=y then min (price k (inner h) (p.lower.get b) y) (v:Price)
            else price k (inner h) (p.lower.get b) y := funext (fun y => NativeSplitValues.lowered ..)
        rw [names];exact smaller (good.2.2.2 b free) j v
      · rw [ite_eq_right same]
        have samePrice : parent.tape.cells.regs.price.get q=p.upper.tape.cells.regs.price.get q := by
          dsimp only [parent];split
          · rfl
          · change (NativeSplitRegisters.put _ b _).get q=_
            simp [same]
        rw [samePrice];exact good.2.2.2 q free

end UndirectedSSSP.NativeSplitInvariant
