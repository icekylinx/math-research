import NativeSplitWinners

/-! A query on any current global interval, through all actual blocking
levels, returns the original physical handle of an attained minimum. -/

noncomputable section
namespace UndirectedSSSP.NativeSplitLookup

open NativeSplitBlocks (Index Block Slot outer inner block slot embed last)
open NativeSplitBase (origin)
open NativeSplitBank (Bank query price)
open NativeSplitScopes (Span Same upper)
open NativeSplitWinners (Inside Part Wins)
open NativeSplitInvariant (Correct)

private theorem last_bound (x : Slot h) : x.val≤(last (inner h)).val := by
  change x.val≤2^(inner h)-1;have := x.isLt;omega

private theorem sides (a z x : Index h) (hit : Inside a z x) :
    (Part (block a) (slot a) (last (inner h)) x ∨ Part (block z) (origin (inner h)) (slot z) x) ∨
      ((block a).val<(block x).val ∧ (block x).val<(block z).val) := by
  have f := (NativeSplitScopes.order a x).mp hit.1
  have l := (NativeSplitScopes.order x z).mp hit.2
  by_cases first : block x=block a
  · have s : (slot a).val≤(slot x).val := by simpa [first] using f
    exact .inl (.inl ⟨first,s,last_bound _⟩)
  · by_cases final : block x=block z
    · have s : (slot x).val≤(slot z).val := by simpa [final] using l
      exact .inl (.inr ⟨final,Nat.zero_le _,s⟩)
    · exact .inr ⟨f.resolve_right (fun bad => first bad.1.symm),l.resolve_right (fun bad => final bad.1)⟩

private theorem ends (a z x : Index h) (across : (block a).val<(block z).val)
    (edge : Part (block a) (slot a) (last (inner h)) x ∨ Part (block z) (origin (inner h)) (slot z) x) :
    Inside a z x := by
  rcases edge with ⟨same,lo,_⟩|⟨same,_,hi⟩
  · exact ⟨(NativeSplitScopes.order ..).mpr (.inr ⟨same.symm,lo⟩),
      (NativeSplitScopes.order ..).mpr (.inl (by simpa [same] using across))⟩
  · exact ⟨(NativeSplitScopes.order ..).mpr (.inl (by simpa [same] using across)),
      (NativeSplitScopes.order ..).mpr (.inr ⟨same,hi⟩)⟩

private theorem full {a z : Index h} {cuts : Index h → Prop} (span : Span cuts a z) {j : Block h}
    (low : (block a).val<j.val) (high : j.val<(block z).val) (x : Index h) :
    ((Part (block a) (slot a) (last (inner h)) x ∨ Part (block z) (origin (inner h)) (slot z) x) ∨
      Same (upper cuts) j (block x)) ↔ Inside a z x := by
  have clear := NativeSplitProxies.middle span low high
  have inside := NativeSplitProxies.inside span low high (origin (inner h))
  constructor
  · rintro (end_|region)
    · exact ends a z x (low.trans high) end_
    · have real := (NativeSplitProxies.projected clear (NativeSplitProxies.retained clear region) (origin (inner h))
          (slot x)).mp region
      rw [NativeSplitBlocks.embed_parts] at real
      exact (span x).mp (NativeSplitScopes.compose inside real)
  · intro hit
    rcases sides a z x hit with limbs|⟨L,R⟩
    · exact .inl limbs
    · apply Or.inr
      apply (NativeSplitProxies.projected clear (NativeSplitProxies.middle span L R) (origin (inner h)) (slot x)).mpr
      rw [NativeSplitBlocks.embed_parts]
      exact NativeSplitScopes.compose (NativeSplitScopes.reverse inside) ((span x).mpr hit)

theorem minimum (k h : Nat) (p : Bank k h) {cuts : Index h → Prop} (valid : Correct k h p cuts)
    (a z : Index h) (span : Span cuts a z) :
    Wins (price k h p) (Inside a z) (query k h p a z).state := by
  induction k generalizing h with
  | zero =>
    have win := NativeSplitPartition.minimum valid a
    exact ⟨(span _).mp win.1,win.2.1,fun x h => win.2.2 _ ((span x).mpr h)⟩
  | succ k ih =>
    simp only [query]
    by_cases equal : block a=block z
    · rw [ite_eq_left equal]
      have win := ih (inner h) _ (valid.2.2.1 (block a)) _ _ (NativeSplitScopes.one span equal)
      apply NativeSplitWinners.change_scope (NativeSplitWinners.mapped win)
      intro x
      constructor
      · rintro ⟨head,lo,hi⟩
        exact ⟨(NativeSplitScopes.order ..).mpr (.inr ⟨head.symm,lo⟩),
          (NativeSplitScopes.order ..).mpr (.inr ⟨head.trans equal,hi⟩)⟩
      · intro hit
        have f := (NativeSplitScopes.order a x).mp hit.1
        have l := (NativeSplitScopes.order x z).mp hit.2
        rw [←equal] at l
        have named : block x=block a := by
          rcases f with lt|eq
          · rcases l with gt|eq
            · exact (lt.asymm gt).elim
            · exact eq.1
          · exact eq.1.symm
        exact ⟨named,by simpa [named] using f,by simpa [named] using l⟩
    · rw [ite_eq_right equal]
      have across := ((NativeSplitScopes.order a z).mp (NativeSplitScopes.interval span).1).resolve_right (fun e => equal e.1)
      have l := ih (inner h) _ (valid.2.2.1 (block a)) _ _ (NativeSplitScopes.left span across)
      have r := ih (inner h) _ (valid.2.2.1 (block z)) _ _ (NativeSplitScopes.right span across)
      have edge := NativeSplitWinners.choose (NativeSplitWinners.mapped (p:=p) l) (NativeSplitWinners.mapped (p:=p) r)
      split
      · rename_i between
        let j : Block h := ⟨(block a).val+1,between.trans (block z).isLt⟩
        let b := (NativeSplitService.find p.upper j).1
        have center := NativeSplitProxies.middle span (b:=j) (Nat.lt_succ_self _) between
        have label := (NativeSplitPartition.minimum valid.1 j).1
        have whole := NativeSplitProxies.whole (NativeSplitProxies.retained center label)
        have sub := ih (inner h) _ (valid.2.2.1 b) _ _ whole
        exact NativeSplitWinners.change_scope (NativeSplitWinners.choose edge (NativeSplitWinners.interior valid j center sub))
          (full span (j:=j) (Nat.lt_succ_self _) between)
      · rename_i adjacent
        apply NativeSplitWinners.change_scope edge
        intro x
        exact ⟨ends a z x across,fun hit => (sides a z x hit).resolve_right (fun e => by omega)⟩

end UndirectedSSSP.NativeSplitLookup
