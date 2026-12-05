import NativeColdPivot
import NativeSplitLookup

/-! Every returned scalar belongs to the returned leaf, including queries spanning a previous split. -/
noncomputable section
namespace UndirectedSSSP.NativeOrdinaryQueryReceipts
open NativeSplitBlocks (Index Block Slot inner block slot embed)
open NativeSplitBank (Bank Winner query price lift lesser)
open NativeSplitBase (origin)

private theorem cheaper (cost : Index h→NativeSplitRegisters.Price) (a b : Winner h)
    (first : cost a.1=a.2) (second : cost b.1=b.2) :
    cost (lesser a b).1=(lesser a b).2 := by
  unfold lesser
  split <;> assumption

theorem attained (k h : Nat) (p : Bank k h) (a z : Index h) :
    price k h p (query k h p a z).state.1=(query k h p a z).state.2 := by
  induction k generalizing h with
  | zero =>
    obtain ⟨_,_,_,_,_,found,_⟩ := NativeSplitService.query p a
    exact found
  | succ k ih =>
    have landed (b : Block h) (i j : Slot h) :
        let got := lift b (query k (inner h) (p.lower.get b) i j).state
        price (k+1) h p got.1=got.2 := by
      simpa only [price,lift,NativeSplitBlocks.block_embed,NativeSplitBlocks.slot_embed] using
        ih (inner h) (p.lower.get b) i j
    simp only [query]
    split
    · exact landed _ _ _
    · have ends := cheaper (price (k+1) h p) _ _ (landed (block a) (slot a) (NativeSplitBlocks.last (inner h))) (landed (block z) (origin (inner h)) (slot z))
      split
      · exact cheaper _ _ _ ends (landed _ _ _)
      · exact ends

theorem quote {A T : Type} [DecidableEq A] (slots : NativeColdOffers.Handles A h)
    (s : NativeColdPhysical.State A T g h) (d : NativeColdPivot.Directory h m)
    (f : NativeClockMachine.Frame w) (r : NativeColdIntervals.Range h) (opened : Vector Bool (m+1))
    (p : NativeColdPivot.Pivot A h m) (synced : NativeColdOffers.Synced slots s.store)
    (selected : NativeColdPivot.pick slots d f r opened s (query 3 h s.store.bank r.first r.last).state=some p) :
    s.store.machine.key p.handle=p.key := by
  let got := (query 3 h s.store.bank r.first r.last).state
  obtain ⟨leaf,name,value,_⟩ := NativeColdPivot.found slots d f r opened s got selected
  have exact_ := attained 3 h s.store.bank r.first r.last
  change price 3 h s.store.bank got.1=got.2 at exact_
  rw [←leaf,synced p.leaf,name,value] at exact_
  exact WithTop.coe_inj.mp exact_

end UndirectedSSSP.NativeOrdinaryQueryReceipts
