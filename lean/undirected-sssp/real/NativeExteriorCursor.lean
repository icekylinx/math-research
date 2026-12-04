import NativeCappedClockRegular

/-! An ordinary atom can be paused on one extra exterior grid. Its
width dominates each inner width. A native nominal cell therefore
contains at most one strict exterior boundary. Charge an extra visit
to that boundary when the scalar cursor actually pauses there. The
proof-only allowance does not alter the runtime cursor. -/
noncomputable section
namespace UndirectedSSSP.NativeExteriorCursor
open NativeAlignment (OnGrid)
open NativeCuts (Cut)
open NativeLocalCursor (Grid Cursor scan resume credit)
open NativeCursorAlignment (ParentCut Stored)
local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock

theorem separated {o q x y : ℝ} (pos : 0<q) (left : OnGrid o q x) (right : OnGrid o q y) (lt : x<y) : x+q≤y := by
  obtain ⟨i,rfl⟩ := left
  obtain ⟨j,rfl⟩ := right
  have before : i<j := by
    by_contra! bad
    have order : (j:ℝ)≤i := by exact_mod_cast bad
    linarith [mul_le_mul_of_nonneg_right order pos.le]
  have ord : (i:ℝ)+1≤j := by exact_mod_cast before
  linarith [mul_le_mul_of_nonneg_right ord pos.le]

def extra (g : Grid) (origin q bound a : ℝ) : Nat := by
  classical
  exact if ∃x,OnGrid origin q x ∧ a<x ∧ x<a+g.width ∧ bound<x then 1 else 0

def balance (g : Grid) (origin q bound : ℝ) : Cursor→Nat
  | none => 0
  | some a => 2*ArchiveRoot.budget a g.cap g.width g.positive+1+extra g origin q bound a

theorem anti (g : Grid) (o q a lo hi : ℝ) (h : lo≤hi) : extra g o q hi a≤extra g o q lo a := by
  classical
  unfold extra
  split
  next yes =>
    obtain ⟨x,grid,first,last,time⟩ := yes
    rw [ite_eq_left (Exists.intro x ⟨grid,first,last,h.trans_lt time⟩)]
  next => exact Nat.zero_le _

theorem cap (g : Grid) (o q bound : ℝ) (c : Cursor) : balance g o q bound c≤2*credit g c := by
  cases c with
  | none => rfl
  | some a =>
    change 2*_+1+extra g o q bound a≤2*(_+1)
    unfold extra
    split <;> omega

def Admissible (g : Grid) (native exterior q : ℝ) (hi : Cut ℝ) :=
  ParentCut g native hi ∨ hi.closed=false ∧ OnGrid exterior q hi.endpoint

theorem charged (g : Grid) (native exterior q lo : ℝ) (hi : Cut ℝ) (a : ℝ)
    (wide : g.width≤q) (ordered : lo≤hi.endpoint) (allowed : Admissible g native exterior q hi) (on : OnGrid native g.width a) :
    (scan g lo hi a).cells.length+balance g exterior q hi.endpoint (scan g lo hi a).next≤balance g exterior q lo (some a) := by
  classical
  have lower : 0<q := g.positive.trans_le wide
  rw [scan.eq_def]
  split
  · exact Nat.zero_le _
  · split
    · change 0+(2*_+1+extra g exterior q hi.endpoint a)≤2*_+1+extra g exterior q lo a
      exact Nat.zero_add _ ▸ Nat.add_le_add_left (anti g exterior q a lo hi.endpoint ordered) _
    next visible =>
      have accepted : hi.Admits (max a lo) := not_not.mp visible
      split
      next more =>
        have recursive := charged g native exterior q lo hi (a+g.width) wide ordered allowed (NativeCappedClockRegular.successor on)
        have shorter := ArchiveRoot.advances a g.cap g.width g.positive
          (not_le.mpr (lt_of_lt_of_le (lt_add_of_pos_right _ g.positive) more.1))
        have last : extra g exterior q lo (a+g.width)≤1 := by unfold extra;split <;> omega
        simp only [NativeLocalCursor.prepend,balance] at recursive ⊢
        split <;> (try simp only [List.length_cons]) <;> omega
      next no =>
        by_cases done : hi.Admits g.cap
        · simp only [ite_eq_left done,List.length_singleton,balance,Nat.add_zero];omega
        have openCut : hi.closed=false ∧ OnGrid exterior q hi.endpoint := by
          rcases allowed with (yes|⟨tag,grid⟩)|ext
          · exact (done yes).elim
          · obtain ⟨i,loc⟩ := on
            have early : a<hi.endpoint := (le_max_left ..).trans_lt (lt_of_not_ge (by simpa [Cut.Admits,tag] using accepted))
            have full := NativeWarmKeys.no_interior g.positive i grid
            rw [←loc] at full
            have reaches := full.resolve_left (not_le_of_gt early)
            have ends := lt_of_not_ge (fun x => no ⟨x,reaches⟩)
            exact (done (by simpa [Cut.Admits,tag] using not_le.mpr (ends.trans_le reaches))).elim
          · exact ext
        have enough : max a lo<hi.endpoint := lt_of_not_ge (by simpa [Cut.Admits,openCut.1] using accepted)
        have first := (le_max_left a lo).trans_lt enough
        have starts := (le_max_right a lo).trans_lt enough
        have live : hi.endpoint≤g.cap := le_of_not_gt (fun h => done (by simpa [Cut.Admits,openCut.1] using not_le.mpr h))
        have last : hi.endpoint<a+g.width := lt_of_not_ge (fun h => no ⟨h.trans live,h⟩)
        have before : extra g exterior q lo a=1 := ite_eq_left ⟨_,openCut.2,first,last,starts⟩
        have after : extra g exterior q hi.endpoint a=0 := by
          apply ite_eq_right
          rintro ⟨x,grid,_,end_,later⟩
          linarith [separated lower openCut.2 grid later]
        simp only [ite_eq_right done,List.length_singleton,balance,before,after]
        omega
termination_by ArchiveRoot.budget a g.cap g.width g.positive
decreasing_by
  apply ArchiveRoot.advances
  have h : a+g.width≤g.cap ∧ a+g.width≤hi.endpoint := by assumption
  linarith [g.positive,h.1]

end UndirectedSSSP.NativeExteriorCursor
