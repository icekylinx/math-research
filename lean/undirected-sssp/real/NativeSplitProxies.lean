import NativeSplitScopes

/-! An intact proxy in the strict interior of a current range cannot
reach a broken proxy. Among intact blocks the upper partition agrees
exactly with the physical cut partition, down to every original slot. -/

noncomputable section
namespace UndirectedSSSP.NativeSplitProxies

open NativeSplitScopes (upper broken fragment Same Span)
open NativeSplitBlocks (Index Block Slot inner block slot embed last)
open NativeSplitBase (origin)

theorem intact_slot {cuts : Index h → Prop} {b : Block h} (intact : ¬broken cuts b) {c : Index h}
    (cut : cuts c) (where_ : block c=b) : (slot c).val=0 := by
  by_contra pos
  apply intact
  exact ⟨slot c,Nat.pos_of_ne_zero pos,by simpa [←where_] using cut⟩

theorem isolated {cuts : Index h → Prop} {b d : Block h} (absent : broken cuts b) (same : Same (upper cuts) b d) :
    b=d := by
  obtain ⟨s,pos,split⟩ := absent
  let c := embed b s
  have here : block c=b := NativeSplitBlocks.block_embed b s
  have positive : 0<(slot c).val := by simpa [c] using pos
  have left : upper cuts b := ⟨c,split,.inl here⟩
  have le := (same b left).mp (Nat.le_refl _)
  apply Fin.ext
  by_contra different
  have lt : b.val<d.val := by omega
  let j : Block h := ⟨b.val+1,Nat.lt_of_le_of_lt lt d.isLt⟩
  have upperEdge : upper cuts j := ⟨c,split,.inr ⟨positive,by rw [here]⟩⟩
  have no := (same j upperEdge).mpr (show j.val≤d.val from lt)
  change b.val+1≤b.val at no
  omega

theorem retained {cuts : Index h → Prop} {b d : Block h} (intact : ¬broken cuts b) (same : Same (upper cuts) b d) :
    ¬broken cuts d := fun bad => intact ((isolated bad (NativeSplitScopes.reverse same)) ▸ bad)

theorem side {cuts : Index h → Prop} {b : Block h} (intact : ¬broken cuts b) (s : Slot h) {c : Index h}
    (used : cuts c) : c.val≤(embed b s).val ↔ (block c).val≤b.val := by
  rw [NativeSplitScopes.order,NativeSplitBlocks.block_embed,NativeSplitBlocks.slot_embed]
  by_cases eq : block c=b
  · simp [eq,intact_slot intact used eq]
  · have diff : (block c).val≠b.val := fun e => eq (Fin.ext e)
    simp only [eq,false_and,or_false]
    omega

theorem projected {cuts : Index h → Prop} {b d : Block h} (intact : ¬broken cuts b) (free : ¬broken cuts d)
    (x y : Slot h) : Same (upper cuts) b d ↔ Same cuts (embed b x) (embed d y) := by
  constructor
  · intro same c used
    rw [side intact x used,side free y used]
    exact same (block c) ⟨c,used,.inl rfl⟩
  · rintro same j ⟨c,used,marked⟩
    have at_ := same c used
    rw [side intact x used,side free y used] at at_
    rcases marked with eq|⟨positive,next⟩
    · exact eq ▸ at_
    · have diffB : (block c).val≠b.val := fun eq => (Nat.ne_of_gt positive) (intact_slot intact used (Fin.ext eq))
      have diffD : (block c).val≠d.val := fun eq => (Nat.ne_of_gt positive) (intact_slot free used (Fin.ext eq))
      omega

theorem whole {cuts : Index h → Prop} {b : Block h} (intact : ¬broken cuts b) :
    Span (fragment cuts b) (origin (inner h)) (last (inner h)) := by
  intro i
  have bound : i.val≤(last (inner h)).val := by change i.val≤2^(inner h)-1;have h := i.isLt;omega
  exact ⟨fun _ => ⟨Nat.zero_le _,bound⟩,fun _ j used => (intact ⟨j,used⟩).elim⟩

theorem inside {cuts : Index h → Prop} {a z : Index h} (range : Span cuts a z) {b : Block h}
    (left : (block a).val<b.val) (right : b.val<(block z).val) (x : Slot h) :
    Same cuts a (embed b x) := by
  apply (range _).mpr
  constructor
  · apply (NativeSplitScopes.order ..).mpr;exact .inl (by simpa using left)
  · apply (NativeSplitScopes.order ..).mpr;exact .inl (by simpa using right)

theorem middle {cuts : Index h → Prop} {a z : Index h} (range : Span cuts a z) {b : Block h}
    (left : (block a).val<b.val) (right : b.val<(block z).val) : ¬broken cuts b := by
  rintro ⟨j,pos,used⟩
  have first := inside range left right (origin (inner h))
  have last_ := inside range left right j
  have both := NativeSplitScopes.compose (NativeSplitScopes.reverse first) last_
  have same := NativeSplitScopes.restricted.mp both j ⟨pos,used⟩
  have no := same.mpr (Nat.le_refl _)
  change j.val≤0 at no
  omega

end UndirectedSSSP.NativeSplitProxies
