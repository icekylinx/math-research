import NativeCappedGridExecution

/-! The frame chain and the actual saved clock identify the same
permanent cap, grid origin, and first effective boundary for any two
descriptions of one native call. -/
noncomputable section
namespace UndirectedSSSP.NativeCappedOpeningAgreement
open NativeClockMachine (Parent Visit Frame)
open NativeCappedPause (Opening)
open NativeCappedContacts (Chain)
local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock

theorem starts {a b z : ℝ} {fs : List (NativeCuts.Slice ℝ)} (first : Chain a z fs) (second : Chain b z fs) : a=b := by
  cases first <;> cases second <;> rfl

theorem chain {w : ℝ} {pos : 0<w} {p : Parent tag} {v : Visit w} (o : Opening w pos p v) :
    Chain (max o.at_ p.lo) (min p.hi.endpoint o.entry.cap) (v.frames.map Frame.slice) := by
  rw [congrArg (fun v : Visit w => v.frames.map Frame.slice) o.chosen]
  exact NativeCappedContacts.advanced _ _ _ _ _ _ _ o.cursor o.fits

theorem same {w : ℝ} {pos : 0<w} {p : Parent tag} {v : Visit w} (a b : Opening w pos p v) :
    a.entry.cap=b.entry.cap ∧ a.entry.origin=b.entry.origin ∧ max a.at_ p.lo=max b.at_ p.lo := by
  obtain ⟨m,kept⟩ : ∃m,v.saved=some m := by rw [a.chosen];exact ⟨_,rfl⟩
  have x := NativeCappedNormalizedCursor.fields a m kept
  have y := NativeCappedNormalizedCursor.fields b m kept
  have cap := x.2.2.symm.trans y.2.2
  exact ⟨cap,x.2.1.symm.trans y.2.1,starts (cap ▸ chain a) (chain b)⟩

end UndirectedSSSP.NativeCappedOpeningAgreement
