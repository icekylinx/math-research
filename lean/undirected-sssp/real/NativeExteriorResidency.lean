import NativeExteriorCursor

/-! The one exterior pause grid passes through every emitted nested
slice unchanged. The native nominal boundary of the parent still
uses its own original local grid. These two certificates suffice
to classify all actual right cuts at every depth. -/
noncomputable section
namespace UndirectedSSSP.NativeExteriorResidency
open NativeExteriorCursor (Admissible)
open NativeAlignment (OnGrid)
open NativeSchedule (meet lowerCut)
open NativeCuts (Cut)
open NativeClockMachine (Parent Frame Memo)
open NativeLocalCursor (Grid scan)
open NativeCappedClockRegular (Inherits)
open NativeCappedPause (Opening)
local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock

theorem combine (g : Grid) (native o q : ℝ) (a b : Cut ℝ) (ha : Admissible g native o q a) (hb : Admissible g native o q b) :
    Admissible g native o q (meet a b) := by
  unfold meet
  split
  · exact ha
  · split
    · exact hb
    next order =>
      have eq : a.endpoint=b.endpoint := le_antisymm (le_of_not_gt order) (le_of_not_gt (by assumption))
      rcases ha with ha|⟨tag,grid⟩
      · rcases hb with hb|⟨tag,grid⟩
        · rcases ha with ha|⟨ta,ga⟩
          · rcases hb with hb|⟨tb,gb⟩
            · apply Or.inl ∘ Or.inl
              cases atag : a.closed <;> cases btag : b.closed <;> simp [Cut.Admits,atag,btag,eq] at ha hb ⊢ <;> assumption
            · exact .inl (.inr ⟨by simp [tb],eq.symm ▸ gb⟩)
          · exact .inl (.inr ⟨by simp [ta],ga⟩)
        · exact .inr ⟨by simp [tag],eq.symm ▸ grid⟩
      · exact .inr ⟨by simp [tag],grid⟩

theorem inherit {w native v o q : ℝ} {pos : 0<w} {m : Memo} {g : Grid} {cut : Cut ℝ}
    (width : g.width=v) (chain : Inherits native v w m) (cap : m.cap≤g.cap)
    (valid : Admissible g native o q cut) (past : cut.Admits m.first) :
    Admissible ⟨w,pos,m.cap⟩ m.origin o q cut :=
  valid.elim (fun p => .inl (NativeCappedClockRegular.parent width chain cap p past)) Or.inr

theorem frames {w : ℝ} {pos : 0<w} {p : Parent tag} {v : NativeClockMachine.Visit w} (opened : Opening w pos p v)
    (o q : ℝ) (grid : OnGrid opened.entry.origin w opened.at_)
    (fit : Admissible ⟨w,pos,opened.entry.cap⟩ opened.entry.origin o q p.hi) :
    ∀f∈v.frames,OnGrid opened.entry.origin w f.nominal ∧ Admissible f.active opened.entry.origin o q f.slice.rightCut := by
  let g : Grid := ⟨w,pos,opened.entry.cap⟩
  have steps := NativeCappedClockRegular.scan_grid g opened.entry.origin p.lo p.hi opened.at_ grid
  intro f seen
  rw [opened.chosen] at seen
  obtain ⟨s,mem,rfl⟩ := List.mem_map.mp seen
  change s∈(NativeLocalCursor.resume g p.lo p.hi opened.entry.next).cells at mem
  rw [opened.cursor] at mem
  have here := steps.2 s mem
  refine ⟨here,?_⟩
  change Admissible g _ o q (meet (lowerCut (s.nominal+0*w+w)) (meet p.hi ⟨opened.entry.cap,true⟩))
  rw [zero_mul,add_zero]
  exact combine g _ o q _ _ (.inl (.inr ⟨rfl,NativeCappedClockRegular.successor here⟩))
    (combine g _ o q _ _ fit (.inl (.inl le_rfl)))

end UndirectedSSSP.NativeExteriorResidency
