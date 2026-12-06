import NativeCappedWaitingBoundary
import NativeCappedWaitingCells
import NativeCappedProbeLedger

/-! A surviving cold record carries credit from its cheaper boundary
representative. When either boundary receives an adjacent offer the
whole range inherits that bound. Paying one nominal width uses both
unfinished endpoint floors, including for singleton or clipped cells. -/

noncomputable section
namespace UndirectedSSSP.NativeCappedWaitingPotential

open scoped NNReal
local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock
open NativeColdIntervals (Range)
open NativeColdOrder (Item Acc)
open NativeCappedFinalRoster (Piece raw)
open NativeColdPhysical (State)
open NativeClockMachine (Frame)
open NativeGapRelease (Children)
open NativeClockGaps (Anchors)
open OriginalOutput (Graph)
variable {A T V I M : Type} {G : Graph V ℝ≥0 I} {pts : Anchors A V} {zone : Range h}
variable (bands : NativeColdBands.Children zone m) (c : Children G pts m)

def Represents (r : Range h) (e : Fin (m+1) × Fin (m+1)) :=
  ∃order : e.1.val≤e.2.val,r=bands.span e.1 e.2 order

theorem unique {r : Range h} {e d : Fin (m+1) × Fin (m+1)} (first : Represents bands r e) (last : Represents bands r d) : e=d := by
  obtain ⟨eo,rfl⟩ := first
  obtain ⟨ord,same⟩ := last
  have equiv (i : Fin (m+1)) : (e.1.val≤i.val ∧ i.val≤e.2.val) ↔ (d.1.val≤i.val ∧ i.val≤d.2.val) := by
    rw [←NativeCappedBands.members bands e.1 e.2 i eo,same,NativeCappedBands.members]
  exact Prod.ext (Fin.ext (le_antisymm ((equiv d.1).mpr ⟨le_rfl,ord⟩).1 ((equiv e.1).mp ⟨le_rfl,eo⟩).1))
    (Fin.ext (le_antisymm ((equiv e.2).mp ⟨eo,le_rfl⟩).2 ((equiv d.2).mpr ⟨ord,le_rfl⟩).2))

def endpoints (r : Range h) : Option (Fin (m+1) × Fin (m+1)) := by
  classical exact if has : ∃e,Represents bands r e then some has.choose else none

theorem endpoints_span (i j : Fin (m+1)) (ord : i.val≤j.val) :
    endpoints bands (bands.span i j ord)=some (i,j) := by
  have yes : Represents bands (bands.span i j ord) (i,j) := ⟨ord,rfl⟩
  have ex := Exists.intro (i,j) yes
  unfold endpoints;rw [dite_eq_left ex,unique bands ex.choose_spec yes]

def unit (key : A → ℝ) (w t : ℝ) (i j : Fin (m+1)) := max 0 (min (key (c.anchor.get i)) (key (c.anchor.get j))+w-t)

def value (key : A → ℝ) (w t : ℝ) : Item M h m → ℝ
  | .hot _ _ => 0
  | .cold r => ((endpoints bands r).map (fun e => unit c key w t e.1 e.2)).getD 0

def total (key : A → ℝ) (w t : ℝ) (xs : List (Item M h m)) := (xs.map (value bands c key w t)).sum

theorem span (key : A → ℝ) (w t : ℝ) (i j : Fin (m+1)) (ord : i.val≤j.val) :
    value (M:=M) bands c key w t (.cold (bands.span i j ord))=unit c key w t i j := by simp [value,endpoints_span]

theorem unit_nonneg (key : A → ℝ) (w t : ℝ) (i j : Fin (m+1)) : 0≤unit c key w t i j := le_max_left ..

theorem mono {old new : A → ℝ} (keys : ∀a,new a≤old a) {w t u : ℝ} (time : t≤u) (xs : List (Item M h m)) :
    total bands c new w u xs≤total bands c old w t xs := by
  unfold total
  apply List.sum_le_sum
  intro x _
  cases x with
  | hot => exact le_rfl
  | cold r =>
    simp only [value]
    cases endpoints bands r with
    | none => exact le_rfl
    | some e =>
      exact max_le_max le_rfl (sub_le_sub (add_le_add (min_le_min (keys _) (keys _)) (le_refl w)) time)

theorem reverse (key : A → ℝ) (w t : ℝ) (xs : List (Item M h m)) :
    total bands c key w t xs.reverse=total bands c key w t xs := by simp [total,List.map_reverse,List.sum_reverse]

theorem spent (key : A → ℝ) (w t : ℝ) (i j : Fin (m+1))
    (early : t≤key (c.anchor.get i)) (late : t≤key (c.anchor.get j)) (width : 0≤w) :
    w+unit c key w (t+w) i j=unit c key w t i j := by
  have start := le_min early late
  unfold unit
  rw [max_eq_right (by linarith : 0≤min (key (c.anchor.get i)) (key (c.anchor.get j))+w-(t+w)),
    max_eq_right (by linarith : 0≤min (key (c.anchor.get i)) (key (c.anchor.get j))+w-t)]
  ring

def atCap (f : Frame w) (s : State A T full h) (a : A) := min (s.store.machine.key a) f.cap

theorem capped_debit (owns : Fin (m+1) → A → Prop) (named : ∀i,owns i (c.anchor.get i))
    (f : Frame w) (inhabited : f.slice.lower≤f.slice.rightCut.endpoint)
    (ok : NativeCappedSpatial.MemoOK A M m) (xs : List (Piece M m)) (s : Acc A T full h m M)
    (valid : NativeCappedSavedRoster.Valid owns ok xs s)
    (front : NativeCappedBandFrontier.Frontier owns f (m+1) s.state) :
    ((NativeCappedProbeCounts.cold (xs.map (raw bands))):ℝ)*w+
      total bands c (atCap f s.state) w (f.nominal+w) (xs.map (raw bands))=
      total bands c (atCap f s.state) w f.nominal (xs.map (raw bands)) := by
  have live := NativeCappedSavedRoster.one valid
  clear valid
  induction xs with
  | nil => simp [NativeCappedProbeCounts.cold,total]
  | cons p xs ih =>
    have tail := ih (fun item hit => live item (List.mem_cons_of_mem _ hit))
    cases p with
    | hot i mem => simpa only [List.map_cons,raw,NativeCappedProbeCounts.cold,total,value,List.sum_cons,zero_add] using tail
    | cold i j ord =>
      have pending := live (.cold i j ord) List.mem_cons_self
      have above (x : Fin (m+1)) (inside : NativeCappedEffects.Band i j x) : f.nominal≤atCap f s.state (c.anchor.get x) := by
        have floor := front x _ (named x) ((pending x inside).2 _ (named x))
        have start : f.nominal≤f.slice.lower := by
          rw [show f.slice=NativeLocalCursor.cell f.active f.nominal f.lo f.hi from rfl,NativeCappedContacts.lower];exact le_max_left ..
        apply le_min (start.trans (inhabited.trans (by simpa only [NativeCappedBandFrontier.boundary,ite_eq_left x.isLt] using floor)))
        apply (start.trans inhabited).trans
        rw [show f.slice=NativeLocalCursor.cell f.active f.nominal f.lo f.hi from rfl,NativeCappedContacts.upper]
        exact (min_le_right ..).trans (min_le_right ..)
      have unit_ := spent c (atCap f s.state) w f.nominal i j (above i ⟨le_rfl,ord⟩) (above j ⟨ord,le_rfl⟩) f.positive.le
      simp only [List.map_cons,raw,NativeCappedProbeCounts.cold,Nat.cast_add,Nat.cast_one,add_mul,one_mul,total,List.sum_cons,span] at tail ⊢
      linarith

theorem cheaper (key other : A → ℝ) (w t : ℝ) (i j : Fin (m+1)) (drops : ∀a,key a≤other a) :
    unit c key w t i j≤unit c other w t i j :=
  max_le_max le_rfl (sub_le_sub_right (add_le_add (min_le_min (drops _) (drops _)) (le_refl w)) t)

theorem debited (owns : Fin (m+1) → A → Prop) (named : ∀i,owns i (c.anchor.get i))
    (f : Frame w) (inhabited : f.slice.lower≤f.slice.rightCut.endpoint)
    (ok : NativeCappedSpatial.MemoOK A M m) (xs : List (Piece M m)) (s : Acc A T full h m M)
    (valid : NativeCappedSavedRoster.Valid owns ok xs s)
    (front : NativeCappedBandFrontier.Frontier owns f (m+1) s.state) :
    ((NativeCappedProbeCounts.cold (xs.map (raw bands))):ℝ)*w+
      total bands c s.state.store.machine.key w (f.nominal+w) (xs.map (raw bands))=
      total bands c s.state.store.machine.key w f.nominal (xs.map (raw bands)) := by
  have live := NativeCappedSavedRoster.one valid
  clear valid
  induction xs with
  | nil => simp [NativeCappedProbeCounts.cold,total]
  | cons p xs ih =>
    have tail := ih (fun item hit => live item (List.mem_cons_of_mem _ hit))
    cases p with
    | hot i mem => simpa only [List.map_cons,raw,NativeCappedProbeCounts.cold,total,value,List.sum_cons,zero_add] using tail
    | cold i j ord =>
      let key := s.state.store.machine.key
      have pending := live (.cold i j ord) List.mem_cons_self
      have above (x : Fin (m+1)) (inside : NativeCappedEffects.Band i j x) : f.nominal≤key (c.anchor.get x) := by
        have floor := front x _ (named x) ((pending x inside).2 _ (named x))
        have start : f.nominal≤f.slice.lower := by rw [show f.slice=NativeLocalCursor.cell f.active f.nominal f.lo f.hi from rfl,NativeCappedContacts.lower];exact le_max_left ..
        exact start.trans (inhabited.trans (by simpa only [NativeCappedBandFrontier.boundary,ite_eq_left x.isLt] using floor))
      have unit_ := spent c key w f.nominal i j (above i ⟨le_rfl,ord⟩) (above j ⟨ord,le_rfl⟩) f.positive.le
      simp only [List.map_cons,raw,NativeCappedProbeCounts.cold,Nat.cast_add,Nat.cast_one,add_mul,one_mul,total,List.sum_cons,span] at tail ⊢
      change w+unit c s.state.store.machine.key w (f.nominal+w) i j=unit c s.state.store.machine.key w f.nominal i j at unit_
      linarith

end UndirectedSSSP.NativeCappedWaitingPotential
