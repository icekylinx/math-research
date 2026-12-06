import NativeSplitTransitions

/-! Combine attained physical winners. The intact interior follows one
actual base-queue proxy and one recursive query to a physical leaf. -/

noncomputable section
namespace UndirectedSSSP.NativeSplitWinners

open NativeSplitRegisters (Price)
open NativeSplitBlocks (Index Block Slot inner block slot embed last)
open NativeSplitBank (Winner Bank lesser lift price query)
open NativeSplitScopes (Span Same upper fragment broken)
open NativeSplitInvariant (Correct)
open NativeSplitBase (origin)

def Wins (value : Index h → Price) (eligible : Index h → Prop) (w : Winner h) :=
  eligible w.1 ∧ value w.1=w.2 ∧ ∀x,eligible x → w.2≤value x

def Inside (a z x : Index h) := a.val≤x.val ∧ x.val≤z.val
def Part (b : Block h) (a z : Slot h) (x : Index h) := block x=b ∧ Inside a z (slot x)

theorem change_scope {p q : Index h → Prop} {value : Index h → Price} {w : Winner h}
    (win : Wins value p w) (same : ∀x,p x ↔ q x) : Wins value q w :=
  ⟨(same _).mp win.1,win.2.1,fun x hit => win.2.2 x ((same _).mpr hit)⟩

theorem choose {a b : Winner h} {P Q : Index h → Prop} {v : Index h → Price} (one : Wins v P a) (two : Wins v Q b) :
    Wins v (fun i => P i ∨ Q i) (lesser a b) := by
  by_cases low : a.2≤b.2
  · rw [lesser,ite_eq_left low]
    exact ⟨.inl one.1,one.2.1,fun i hit => hit.elim (one.2.2 i) (fun y => low.trans (two.2.2 i y))⟩
  · rw [lesser,ite_eq_right low]
    exact ⟨.inr two.1,two.2.1,fun i hit => hit.elim (fun x => (le_of_not_ge low).trans (one.2.2 i x)) (two.2.2 i)⟩

theorem mapped {p : Bank (k+1) h} {a z : Slot h} {b : Block h} {w : Winner (inner h)}
    (small : Wins (price k (inner h) (p.lower.get b)) (Inside a z) w) :
    Wins (price (k+1) h p) (Part b a z) (lift b w) := by
  refine ⟨⟨NativeSplitBlocks.block_embed ..,by simpa [lift] using small.1⟩,?_,?_⟩
  · simpa [price,lift] using small.2.1
  · intro x have_
    obtain ⟨head,inside⟩ := have_
    change w.2≤price k (inner h) (p.lower.get (block x)) (slot x)
    rw [head];exact small.2.2 (slot x) inside

theorem interior {p : Bank (k+1) h} {cuts : Index h → Prop} (valid : Correct (k+1) h p cuts) (j : Block h)
    (intact : ¬broken cuts j) {w : Winner (inner h)}
    (below : Wins (price k (inner h) (p.lower.get (NativeSplitService.find p.upper j).1))
      (Inside (origin (inner h)) (last (inner h))) w) :
    Wins (price (k+1) h p) (fun i => Same (upper cuts) j (block i)) (lift (NativeSplitService.find p.upper j).1 w) := by
  let got := NativeSplitService.find p.upper j
  let b := got.1
  have actual := NativeSplitPartition.minimum valid.1 j
  change Same (upper cuts) j b ∧ p.upper.tape.cells.regs.price.get b=got.2 ∧ _ at actual
  have whole := valid.2.2.2 b (NativeSplitProxies.retained intact actual.1)
  have allSlots (i : Slot h) : Inside (origin (inner h)) (last (inner h)) i := by
    refine ⟨Nat.zero_le _,?_⟩;change i.val≤2^(inner h)-1;have := i.isLt;omega
  have cost : w.2=p.upper.tape.cells.regs.price.get b := by
    obtain ⟨⟨y,named⟩,min_⟩ := whole
    exact le_antisymm ((below.2.2 y (allSlots y)).trans_eq named) (below.2.1 ▸ min_ w.1)
  change Wins _ _ (lift b w)
  refine ⟨by simpa [lift] using actual.1,by simpa [lift,price] using below.2.1,?_⟩
  intro x region
  change w.2≤price k (inner h) (p.lower.get (block x)) (slot x)
  rw [cost,actual.2.1]
  exact (actual.2.2 _ region).trans ((valid.2.2.2 _ (NativeSplitProxies.retained intact region)).2 (slot x))

end UndirectedSSSP.NativeSplitWinners
