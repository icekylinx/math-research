import NativeSplitInvariant

/-! Preservation of the full proxy/fragment invariant by every executed
cut, including a block already broken and cuts at padded boundaries. -/

noncomputable section
namespace UndirectedSSSP.NativeSplitTransitions

open NativeSplitBlocks (Index Block inner outer block slot next)
open NativeSplitBank (Bank cut fence price)
open NativeSplitInvariant (Correct)
open NativeSplitScopes (upper broken fragment)
open NativeSplitPartition (Matches)
open NativeSplitValues (Minimum)

theorem fence_price (p : NativeSplitService.Pool h) (i : Index h) :
    (fence p i).state.tape.cells.regs.price=p.tape.cells.regs.price := by
  cases at_ : next i with
  | none => simpa [fence,at_] using NativeSplitValues.base_cut p i
  | some after_ =>
    simpa [fence,at_] using (NativeSplitValues.base_cut (NativeSplitService.cut p i).state after_).trans
      (NativeSplitValues.base_cut p i)

theorem divided (k h : Nat) (p : Bank k h) {cuts : Index h → Prop} (good : Correct k h p cuts)
    (i : Index h) : Correct k h (cut k h p i).state (NativeSplitScopes.insert cuts i) := by
  induction k generalizing h with
  | zero => exact NativeSplitPartition.divided good i
  | succ k ih =>
    let b := block i
    let j := slot i
    let fresh := NativeSplitScopes.insert cuts i
    by_cases edge : j.val=0
    · simp only [cut,show (slot i).val=0 from edge,↓reduceIte]
      refine ⟨?_,?_,?_,?_⟩
      · rw [NativeSplitMasks.upper_edge cuts i edge];exact NativeSplitPartition.divided good.1 b
      · intro t;rw [NativeSplitMasks.broken_new,show (slot i).val=0 from edge];simp [good.2.1]
      · intro t;rw [NativeSplitMasks.fragment_old cuts i t (.inl edge)];exact good.2.2.1 t
      · intro t still
        have previous : ¬broken cuts t := fun bad => still ((NativeSplitMasks.broken_new ..).mpr (.inr bad))
        change Minimum (price k (inner h) (p.lower.get t)) ((NativeSplitService.cut p.upper b).state.tape.cells.regs.price.get t)
        rw [NativeSplitValues.base_cut];exact good.2.2.2 t previous
    · have pos : 0<(slot i).val := Nat.pos_of_ne_zero edge
      let child := cut k (inner h) (p.lower.get b) j
      let parent := if p.broken.get b then ⟨p.upper,0⟩ else fence p.upper b
      have top_ : Matches parent.state (upper fresh) := by
        dsimp only [parent];split
        · rename_i was
          rw [show upper fresh=upper cuts from NativeSplitMasks.upper_spent cuts i ((good.2.1 b).mp was)]
          exact good.1
        · exact NativeSplitMasks.fence_matches good.1 i pos
      have quotes : parent.state.tape.cells.regs.price=p.upper.tape.cells.regs.price := by
        dsimp only [parent];split
        · rfl
        · exact fence_price p.upper b
      simp only [cut,show ¬(slot i).val=0 from edge,↓reduceIte]
      refine ⟨top_,?_,?_,?_⟩
      · intro t
        change (NativeSplitRegisters.put p.broken b true).get t=true ↔ _
        rw [NativeSplitMasks.broken_new,NativeSplitRegisters.at_put]
        by_cases eq : b=t
        · subst t;simp [b,pos]
        · simp [eq,pos,show t≠block i from Ne.symm eq,good.2.1]
      · intro t
        change Correct k (inner h) ((NativeSplitRegisters.put p.lower b child.state).get t) (fragment fresh t)
        rw [NativeSplitRegisters.at_put]
        by_cases eq : b=t
        · subst t;rw [ite_eq_left rfl,show fragment fresh b=_ from NativeSplitMasks.fragment_hit cuts i pos]
          exact ih _ _ (good.2.2.1 b) j
        · rw [ite_eq_right eq,show fragment fresh t=fragment cuts t from NativeSplitMasks.fragment_old cuts i t (.inr (Ne.symm eq))]
          exact good.2.2.1 t
      · intro t still
        have previous : ¬broken cuts t := fun bad => still ((NativeSplitMasks.broken_new ..).mpr (.inr bad))
        have outside : b≠t := fun eq => still ((NativeSplitMasks.broken_new ..).mpr (.inl ⟨pos,eq.symm⟩))
        change Minimum (price k (inner h) ((NativeSplitRegisters.put p.lower b child.state).get t))
          (parent.state.tape.cells.regs.price.get t)
        rw [NativeSplitRegisters.at_put,ite_eq_right outside,quotes]
        exact good.2.2.2 t previous

end UndirectedSSSP.NativeSplitTransitions
