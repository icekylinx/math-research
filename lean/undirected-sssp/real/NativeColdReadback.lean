import NativeColdOffers

/-! Every reported finite price is read from the named physical winner.
Only interval minimality needs the interval-fence invariant. An
arbitrary endpoint probe still returns an actual current leaf price. -/

noncomputable section
namespace UndirectedSSSP.NativeColdReadback

open NativeSplitRegisters (Price)
open NativeSplitBlocks (Index Block Slot inner block slot last)
open NativeSplitBase (origin)
open NativeSplitBank (Bank Winner query price lift lesser)
open NativeColdOffers (Handles Store Synced)

private theorem chosen (v : Index h → Price) (a b : Winner h)
    (left : v a.1=a.2) (right : v b.1=b.2) : v (lesser a b).1=(lesser a b).2 := by
  unfold lesser;split <;> assumption

/-- The upper tape chooses the middle block, but its scalar is never returned. -/
theorem reads (k h : Nat) (p : Bank k h) (a z : Index h) :
    let w := (query k h p a z).state
    price k h p w.1=w.2 := by
  induction k generalizing h with
  | zero => exact (NativeSplitService.query p a).choose_spec.choose_spec.2.2.2.1
  | succ k ih =>
    have one (b : Block h) (i j : Slot h) :
        let got := (query k (inner h) (p.lower.get b) i j).state
        price (k+1) h p (lift b got).1=(lift b got).2 := by
      simpa [price,lift] using ih (inner h) (p.lower.get b) i j
    simp only [query]
    split
    · exact one _ _ _
    · have ends := chosen (price (k+1) h p) _ _ (one (block a) (slot a) (last (inner h)))
          (one (block z) (origin (inner h)) (slot z))
      split
      · exact chosen _ _ _ ends (one _ _ _)
      · exact ends

theorem synced {slots : Handles A h} {s : Store A B h} (saved : Synced slots s) (a z : Index h) :
    let w := (query 3 h s.bank a z).state
    NativeColdOffers.raw s.machine.key (slots.names.get w.1)=w.2 := by
  exact (saved _).symm.trans (reads 3 h s.bank a z)

end UndirectedSSSP.NativeColdReadback
