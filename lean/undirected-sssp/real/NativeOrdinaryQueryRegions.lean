import NativeOrdinaryQueryReceipts
import NativeSplitProxies

/-! With extra cuts inside a requested range, the literal query stays in a
split component meeting the range. This holds when the requested endpoints
themselves belong to distinct components. -/
noncomputable section
namespace UndirectedSSSP.NativeOrdinaryQueryRegions
open NativeSplitBlocks (Index Block Slot inner block slot embed last)
open NativeSplitBank (Bank Winner query lift lesser)
open NativeSplitBase (origin)
open NativeSplitScopes (Same upper fragment)
open NativeSplitInvariant (Correct)

def Meets (cuts : Index h→Prop) (a z x : Index h) := ∃y,a.val≤y.val ∧ y.val≤z.val ∧ Same cuts y x

private theorem choose (P : Index h→Prop) (l r : Winner h) (left : P l.1) (right : P r.1) : P (lesser l r).1 := by
  unfold lesser
  split <;> assumption

private theorem inBlock {a z : Index h} (same : block a=block z) (ordered : a.val≤z.val) :
    (slot a).val≤(slot z).val := by
  rcases (NativeSplitScopes.order a z).mp ordered with less|pair
  · rw [same] at less
    exact False.elim (lt_irrefl _ less)
  · exact pair.2

private theorem landed {cuts : Index h→Prop} {a z : Index h} (b : Block h) (x y : Slot h)
    (lower : a.val≤(embed b x).val) (higher : (embed b x).val≤z.val)
    (relation : Same (fragment cuts b) x y) : Meets cuts a z (embed b y) :=
  ⟨_,lower,higher,NativeSplitScopes.restricted.mpr relation⟩

theorem reached (k h : Nat) (p : Bank k h) (cuts : Index h→Prop) (valid : Correct k h p cuts)
    (a z : Index h) (ordered : a.val≤z.val) : Meets cuts a z (query k h p a z).state.1 := by
  induction k generalizing h with
  | zero => exact ⟨a,le_rfl,ordered,(NativeSplitPartition.minimum valid a).1⟩
  | succ k ih =>
    simp only [query]
    by_cases same : block a=block z
    · rw [ite_eq_left same]
      obtain ⟨x,low,high,linked⟩ := ih (inner h) _ _ (valid.2.2.1 (block a)) _ _ (inBlock same ordered)
      apply landed (block a) x _ _ _ linked
      · exact (NativeSplitScopes.order ..).mpr (Or.inr ⟨(NativeSplitBlocks.block_embed ..).symm,
          by simpa only [NativeSplitBlocks.slot_embed] using low⟩)
      · exact (NativeSplitScopes.order ..).mpr (Or.inr ⟨(NativeSplitBlocks.block_embed ..).trans same,
          by simpa only [NativeSplitBlocks.slot_embed] using high⟩)
    · rw [ite_eq_right same]
      have across : (block a).val<(block z).val := ((NativeSplitScopes.order ..).mp ordered).resolve_right (fun eq => same eq.1)
      let P := Meets cuts a z
      have left_ : P (lift (block a) (query k (inner h) (p.lower.get (block a)) (slot a) (last (inner h))).state).1 := by
        have extent : (slot a).val≤(last (inner h)).val := by
          change (slot a).val≤2^(inner h)-1
          have := (slot a).isLt
          omega
        obtain ⟨x,low,_,linked⟩ := ih (inner h) _ _ (valid.2.2.1 (block a)) _ _ extent
        apply landed (block a) x _ _ _ linked
        · exact (NativeSplitScopes.order ..).mpr (Or.inr ⟨(NativeSplitBlocks.block_embed ..).symm,
            by simpa only [NativeSplitBlocks.slot_embed] using low⟩)
        · exact (NativeSplitScopes.order ..).mpr (Or.inl (by simpa using across))
      have right_ : P (lift (block z) (query k (inner h) (p.lower.get (block z)) (origin (inner h)) (slot z)).state).1 := by
        obtain ⟨x,_,high,linked⟩ := ih (inner h) _ _ (valid.2.2.1 (block z)) (origin (inner h)) (slot z) (Nat.zero_le (slot z).val)
        apply landed (block z) x _ _ _ linked
        · exact (NativeSplitScopes.order ..).mpr (Or.inl (by simpa using across))
        · exact (NativeSplitScopes.order ..).mpr (Or.inr ⟨NativeSplitBlocks.block_embed ..,
            by simpa only [NativeSplitBlocks.slot_embed] using high⟩)
      have ends := choose P _ _ left_ right_
      split
      next between =>
        apply choose P _ _ ends
        let j : Block h := ⟨(block a).val+1,between.trans (block z).isLt⟩
        let b := (NativeSplitService.find p.upper j).1
        let w := (query k (inner h) (p.lower.get b) (origin (inner h)) (last (inner h))).state
        change Meets cuts a z (embed b w.1)
        have inside (x : Slot h) : a.val≤(embed j x).val ∧ (embed j x).val≤z.val := by
          constructor
          · apply (NativeSplitScopes.order ..).mpr
            exact .inl (by simpa [j] using Nat.lt_succ_self (block a).val)
          · apply (NativeSplitScopes.order ..).mpr
            exact .inl (by simpa [j] using between)
        have tied : Same (upper cuts) j b := (NativeSplitPartition.minimum valid.1 j).1
        by_cases equal : j=b
        · refine ⟨embed j w.1,(inside _).1,(inside _).2,?_⟩
          rw [←equal]
          exact NativeSplitScopes.self _ _
        · have intact : ¬NativeSplitScopes.broken cuts j := fun broken => equal (NativeSplitProxies.isolated broken tied)
          exact ⟨_,(inside (origin (inner h))).1,(inside _).2,
            (NativeSplitProxies.projected intact (NativeSplitProxies.retained intact tied) _ w.1).mp tied⟩
      next => exact ends

end UndirectedSSSP.NativeOrdinaryQueryRegions
