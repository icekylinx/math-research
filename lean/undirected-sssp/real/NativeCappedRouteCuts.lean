import NativeCappedPhysicalOrigins

/-! Exact LCA cuts seen outside a serviced physical child. Earlier
siblings read the right cut and later siblings read the left cut,
even across an arbitrary run of flattened equal-width wrappers. -/

noncomputable section
namespace UndirectedSSSP.NativeCappedRouteCuts

open NativeColdTerminal (Route descend)
open NativeClockMachine (Frame)
open NativeClockPhysical (Path)
open NativeCappedShape (embed)
open NativeCappedPhysicalOrigins (offset position)
open NativeCuts (Cut)
open NativeSchedule (lowerCut)
open MarkTree (Site)
open OrderedCuts (rank)
local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock

noncomputable def lift (f : Frame w) : Route w t u → (Site u → Cut ℝ) → Site t → Cut ℝ
  | .here _,cuts => cuts
  | .left old,cuts => lift f old (PhysicalBusiness.leftView f.slice cuts)
  | .right old,cuts => lift f old (PhysicalBusiness.rightView f.slice cuts)

theorem lifted (f : Frame w) (r : Route w t u) (path : Path full t) (cuts : Site u → Cut ℝ) :
    (descend f r path).lift cuts=path.lift (lift f r cuts) := by
  induction r with
  | here => rfl
  | left old ih => exact ih path (PhysicalBusiness.leftView f.slice cuts)
  | right old ih => exact ih path (PhysicalBusiness.rightView f.slice cuts)

theorem local_ (f : Frame w) (r : Route w t u) (cuts : Site u → Cut ℝ) (x : Site u) :
    lift f r cuts (embed r x)=cuts x := by
  induction r with
  | here => rfl
  | left old ih => exact ih (PhysicalBusiness.leftView f.slice cuts) (.left x)
  | right old ih => exact ih (PhysicalBusiness.rightView f.slice cuts) (.right x)

theorem location (f : Frame w) (r : Route w t u) (cuts : Site u → Cut ℝ) (y : Site t) :
    (∃x,embed r x=y) ∨ (rank y<offset r ∧ lift f r cuts y=f.slice.rightCut) ∨
    (offset r+rank.lpack u≤rank y ∧ lift f r cuts y=lowerCut f.slice.lower) := by
  induction r with
  | here => exact .inl ⟨y,rfl⟩
  | @left l r t old ih =>
    rcases ih (PhysicalBusiness.leftView f.slice cuts) y with ⟨x,hx⟩|before|after_
    · cases x with
      | left x => exact .inl ⟨x,hx⟩
      | right x =>
        have pos := position old (.right x)
        rw [hx] at pos
        exact .inr (.inr ⟨by simp only [rank,offset] at pos ⊢;omega,by
          change lift f old (PhysicalBusiness.leftView f.slice cuts) y=_
          rw [←hx];exact local_ f old _ _⟩)
    · exact .inr (.inl before)
    · exact .inr (.inr ⟨by have lim:=after_.1;simp only [rank.lpack,offset] at lim ⊢;omega,after_.2⟩)
  | @right l r t old ih =>
    rcases ih (PhysicalBusiness.rightView f.slice cuts) y with ⟨x,hx⟩|before|after_
    · cases x with
      | left x =>
        have pos := position old (.left x)
        rw [hx] at pos
        exact .inr (.inl ⟨by have lim:=OrderedCuts.rank_lt x;simp only [rank,offset] at pos ⊢;omega,by
          change lift f old (PhysicalBusiness.rightView f.slice cuts) y=_
          rw [←hx];exact local_ f old _ _⟩)
      | right x => exact .inl ⟨x,hx⟩
    · exact .inr (.inl ⟨before.1.trans_le (Nat.le_add_right ..),before.2⟩)
    · exact .inr (.inr ⟨by simpa only [rank.lpack,offset,Nat.add_assoc] using after_.1,after_.2⟩)

def Faithful (path : Path full t) := ∀cuts x,path.lift cuts (path.embed x)=cuts x

theorem descended (f : Frame w) (r : Route w t u) (path : Path full t) (old : Faithful path) : Faithful (descend f r path) := by
  intro cuts x
  rw [lifted,NativeCappedShape.embedded,old,local_]

theorem earlier (f : Frame w) (r : Route w t u) (path : Path full t) (faith : Faithful path) (cuts : Site u → Cut ℝ)
    (outside : ¬∃x,embed r x=y) (witness : Site u) (before : rank y<rank (embed r witness)) :
    (descend f r path).lift cuts (path.embed y)=f.slice.rightCut := by
  rw [lifted,faith]
  rcases location f r cuts y with here|early|late
  · exact (outside here).elim
  · exact early.2
  · rw [position] at before
    have inside := OrderedCuts.rank_lt witness
    have impossible := late.1;omega

theorem later (f : Frame w) (r : Route w t u) (path : Path full t) (faith : Faithful path) (cuts : Site u → Cut ℝ)
    (outside : ¬∃x,embed r x=y) (witness : Site u) (after_ : rank (embed r witness)<rank y) :
    (descend f r path).lift cuts (path.embed y)=lowerCut f.slice.lower := by
  rw [lifted,faith]
  rcases location f r cuts y with here|early|late
  · exact (outside here).elim
  · rw [position] at after_
    have impossible := early.1;omega
  · exact late.2

end UndirectedSSSP.NativeCappedRouteCuts
