import NativeColdPivot

/-! The complete first-pivot transition spends a fixed amortized fee.
It includes the blocked minimum, integer child lookup, both physical
cuts and every actually issued neighbor decrease. -/

noncomputable section
namespace UndirectedSSSP.NativeColdSpend

open scoped NNReal
open NativeSplitBlocks (Index)
open NativeSplitBankLedger (credit)
open NativeColdOffers (Store Handles Synced deliver)
open NativeColdPhysical (State)
open NativeColdIntervals (Range)
open NativeColdPivot (Directory Pivot)
open NativeSplitInvariant (Correct)
open NativeClockMachine (Frame)
open NativeGapRelease (Children)
open NativeClockGaps (Anchors)
open OriginalOutput (Graph)
variable [DecidableEq A]

theorem unchanged (slots : Handles A h) (s : Store A B h) (o : WindowExhaustion.Offer A) :
    credit 3 h (deliver slots s o).bank=credit 3 h s.bank := by
  simp only [deliver];split
  · exact NativeSplitBankLedger.lower_credit ..
  · rfl

theorem batched (slots : Handles A h) (s : Store A B h) (os : List (WindowExhaustion.Offer A)) :
    credit 3 h (os.foldl (deliver slots) s).bank=credit 3 h s.bank := by
  induction os generalizing s with
  | nil => rfl
  | cons x xs ih => exact (ih (deliver slots s x)).trans (unchanged slots s x)

variable {G : Graph V ℝ≥0 I} {points : Anchors A V}

omit [DecidableEq A] in
theorem neighbors (c : Children G points m) (opened : Vector Bool (m+1)) (i : Fin (m+1)) :
    (NativeGapRelease.issued c opened i).length≤2 := by
  have len (o : Option (NativeGapRelease.Send c i)) : (NativeGapRelease.available c opened o).toList.length≤1 := by
    cases NativeGapRelease.available c opened o <;> simp
  simp only [NativeGapRelease.issued];split
  · simp
  · rw [List.length_append];exact Nat.add_le_add (len _) (len _)

theorem opened (slots : Handles A h) (c : Children G points m) (d : Directory h m) {w : ℝ} (f : Frame w)
    (tags : Vector Bool (m+1)) (s : State A T g h) (p : Pivot A h m) {cuts : Index h → Prop}
    (ready : Synced slots s.store) (aligned : Correct 3 h s.store.bank cuts) :
    let out := (NativeColdPivot.openChild slots c d f tags s p).physical.store
    out.work+credit 3 h out.bank≤s.store.work+credit 3 h s.store.bank+36 := by
  let sub := d.bounds.get p.index
  let cut := NativeColdIntervals.isolate s.store sub
  let state := {s with store:=cut}
  let sent := NativeColdPhysical.messages c f tags p.index p.key
  have spent := NativeColdIntervals.paid s.store sub
  obtain ⟨save,part⟩ := NativeColdIntervals.actual ready aligned sub
  have fee := (NativeColdPhysical.registered slots c f tags p.index p.key state save part).2.2.2
  have small := neighbors c tags p.index
  have same := batched slots cut sent
  change (sent.foldl (deliver slots) cut).work≤cut.work+8*(NativeGapRelease.issued c tags p.index).length at fee
  change cut.work+credit 3 h cut.bank≤s.store.work+credit 3 h s.store.bank+20 at spent
  change (sent.foldl (deliver slots) cut).work+credit 3 h (sent.foldl (deliver slots) cut).bank≤_
  rw [same];omega

theorem step (slots : Handles A h) (c : Children G points m) (d : Directory h m) {w : ℝ} (f : Frame w)
    (r : Range h) (tags : Vector Bool (m+1)) (s : State A T g h) {cuts : Index h → Prop}
    (ready : Synced slots s.store) (aligned : Correct 3 h s.store.bank cuts) :
    let out := (NativeColdPivot.step slots c d f r tags s).physical.store
    out.work+credit 3 h out.bank≤s.store.work+credit 3 h s.store.bank+123 := by
  let got := NativeSplitBank.query 3 h s.store.bank r.first r.last
  let probed := {s with store:={s.store with work:=s.store.work+got.work+8}}
  have finite : got.work≤79 := NativeSplitBank.query_work 3 h s.store.bank r.first r.last
  simp only [NativeColdPivot.step];split
  · change s.store.work+got.work+8+credit 3 h s.store.bank≤_;omega
  · rename_i p _
    have after_ := opened slots c d f tags probed p ready aligned
    let out := (NativeColdPivot.openChild slots c d f tags probed p).physical.store
    change out.work+credit 3 h out.bank≤(s.store.work+got.work+8)+credit 3 h s.store.bank+36 at after_
    change out.work+credit 3 h out.bank≤_
    omega

end UndirectedSSSP.NativeColdSpend
