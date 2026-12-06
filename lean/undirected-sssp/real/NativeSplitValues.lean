import NativeSplitBank

/-! Physical prices throughout the blocked representation. Initialization
computes the actual minimum of every block; a decrease changes only its
named raw key, and isolating proxies never changes any raw key. -/

noncomputable section
namespace UndirectedSSSP.NativeSplitValues

open NativeSplitRegisters (Price put)
open NativeSplitBlocks (Index Block Slot block slot embed inner outer)
open NativeSplitBank (Bank fill price cut lower)
open NativeSplitBase (origin)

def Minimum (v : I → Price) (a : Price) := (∃i,v i=a) ∧ ∀i,a≤v i

theorem base_best (h : Nat) (v : Vector Price (2^h)) :
    Minimum v.get (NativeSplitService.find (NativeSplitService.initial h v) (origin h)).2 := by
  let p := NativeSplitService.initial h v
  let answer := NativeSplitService.find p (origin h)
  have q := NativeSplitRegisters.minimum p.tape.cells.regs p.valid.2 (origin h)
  have all (i : Index h) : p.tape.cells.regs.group i=origin h := Vector.getElem_replicate _
  exact ⟨⟨answer.1,q.2.1⟩,fun i => q.2.2 i ((all i).trans (all _).symm)⟩

theorem filled (k h : Nat) (v : Vector Price (2^h)) :
    (∀i,price k h (fill k h v).bank i=v.get i) ∧ Minimum v.get (fill k h v).best := by
  induction k generalizing h with
  | zero => exact ⟨fun _ => rfl,base_best ..⟩
  | succ k ih =>
    let data (b : Block h) := Vector.ofFn fun i : Slot h => v.get (embed b i)
    let children := Vector.ofFn fun b : Block h => fill k (inner h) (data b)
    let vTop := children.map NativeSplitBank.Built.best
    have sub (b : Block h) := ih (inner h) (data b)
    have get (b : Block h) (s : Slot h) : (data b).get s=v.get (embed b s) := Vector.getElem_ofFn _
    have best (b : Block h) : vTop.get b=(fill k (inner h) (data b)).best := by
      change (children.map _)[b.val]=_
      simp [children]
    have item (b : Block h) : ((children.map NativeSplitBank.Built.bank).get b)=(fill k (inner h) (data b)).bank := by
      change (children.map _)[b.val]=_
      simp [children]
    have selected := base_best (outer h) vTop
    constructor
    · intro i
      change price k (inner h) ((children.map NativeSplitBank.Built.bank).get (block i)) (slot i)=_
      rw [item,(sub (block i)).1,get,NativeSplitBlocks.embed_parts]
    · change Minimum v.get (NativeSplitService.find (NativeSplitService.initial _ vTop) (origin _)).2
      obtain ⟨⟨b,at_⟩,all⟩ := selected
      obtain ⟨j,named⟩ := (sub b).2.1
      refine ⟨⟨embed b j,(get b j).symm.trans (named.trans ((best b).symm.trans at_))⟩,?_⟩
      intro i
      have upper := all (block i)
      rw [best] at upper
      have here := (sub (block i)).2.2 (slot i)
      rw [get,NativeSplitBlocks.embed_parts] at here
      exact upper.trans here

theorem base_cut (p : NativeSplitService.Pool h) (i : Index h) :
    (NativeSplitService.cut p i).state.tape.cells.regs.price=p.tape.cells.regs.price := by
  simp only [NativeSplitService.cut]
  split
  · rfl
  · simp only [NativeSplitBase.split]
    split
    · exact (NativeSplitSurvivors.stationary (NativeSplitBase.current p.tape i) i.val p.tape.cells).1
    · rfl

theorem cut_price (k h : Nat) (p : Bank k h) (i j : Index h) :
    price k h (cut k h p i).state j=price k h p j := by
  induction k generalizing h with
  | zero => exact congrArg (fun v : Vector Price (2^h) => v.get j) (base_cut p i)
  | succ k ih =>
    simp only [cut]
    split
    · rfl
    · simp only [price,NativeSplitRegisters.at_put]
      by_cases eq : block i=block j
      · rw [ite_eq_left eq,←eq];apply ih
      · rw [ite_eq_right eq]

theorem lowered (k h : Nat) (p : Bank k h) (i j : Index h) (v : ℝ) :
    price k h (lower k h p i v).state j=if i=j then min (price k h p j) (v:Price) else price k h p j := by
  induction k generalizing h with
  | zero =>
    change (put p.tape.cells.regs.price i (min _ _)).get j=_
    rw [NativeSplitRegisters.at_put]
    by_cases eq : i=j <;> simp [eq,price]
  | succ k ih =>
    simp only [lower,price,NativeSplitRegisters.at_put]
    by_cases same : block i=block j
    · rw [ite_eq_left same,←same,ih]
      have sameSlot : slot i=slot j ↔ i=j := by
        refine ⟨fun eq => ?_,fun eq => eq ▸ rfl⟩
        calc
          i=embed (block i) (slot i) := (NativeSplitBlocks.embed_parts _).symm
          _=embed (block j) (slot j) := congrArg₂ embed same eq
          _=j := NativeSplitBlocks.embed_parts _
      by_cases eq : i=j
      · simp [eq]
      · have different : slot i≠slot j := fun yes => eq (sameSlot.mp yes)
        rw [ite_eq_right different,ite_eq_right eq]
    · have distinct : i≠j := fun eq => same (congrArg block eq)
      simp [same,distinct]

end UndirectedSSSP.NativeSplitValues
