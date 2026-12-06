import NativeWarmCorrection
import NativeWarmFrames
import Mathlib.Order.Prod.Lex.Basic

/-! Section 9 warm-master keys. The same lexicographic key type represents tentative
bounds, exact projected positions and the permanent-cap sentinel. A corrected key
uses two comparisons with saved boundaries; the clipping calculation is proved for
the actual native cell, including an inherited lower endpoint or a closed cap. -/

noncomputable section

namespace UndirectedSSSP.NativeWarmKeys

open NativeCuts (Cut Slice)
open NativeSchedule (lowerCut clipped meet)
open NativeWarmProjection (Position Region Ordered)
open NativeWarmCorrection (locate)
open NativeAlignment (OnGrid)

local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock

abbrev Side := Nat ×ₗ Int
abbrev Fields := ℝ ×ₗ (Nat ×ₗ Side)
abbrev Key := WithTop Fields

def side : Region → Side
  | .right d => toLex (0,-(d:Int))
  | .left d => toLex (1,(d:Int))
  | .central => toLex (2,0)

def kind (closed : Bool) : Nat := if closed then 2 else 1

def exactKey (p : Position) : Key :=
  ↑(toLex (p.cut.endpoint,toLex (kind p.cut.closed,side p.region)) : Fields)

def tentativeKey (scalar : ℝ) : Key :=
  ↑(toLex (scalar,toLex (0,toLex (0,0))) : Fields)

theorem side_le (a b : Region) : side a ≤ side b ↔ a.TieLE b := by
  cases a <;> cases b <;> simp [side,Region.TieLE,Prod.Lex.toLex_le_toLex]

theorem cut_le (a b : Cut ℝ) :
    a.Included b ↔ a.endpoint < b.endpoint ∨ a.endpoint = b.endpoint ∧ kind a.closed ≤ kind b.closed := by
  constructor
  · intro h
    obtain before | same := lt_or_eq_of_le (ProxyCalendar.endpoint_mono h)
    · exact .inl before
    · refine .inr ⟨same,?_⟩
      cases ac : a.closed <;> cases bc : b.closed <;> simp [kind]
      exact ((show ¬ b.endpoint ≤ a.endpoint by
          simpa [Cut.Admits,bc] using h (v:=a.endpoint) (by simp [Cut.Admits,ac])) same.ge).elim
  · rintro (before | ⟨same,tags⟩) z hz
    · cases ac : a.closed <;> cases bc : b.closed <;> simp [Cut.Admits,ac,bc] at hz ⊢ <;> linarith
    · cases ac : a.closed <;> cases bc : b.closed <;> simp [Cut.Admits,ac,bc,kind,same] at tags hz ⊢ <;> linarith

/-- Comparison of actual heap keys reproduces the tagged chronological order,
including reverse depth on right exits and open central callbacks. -/
theorem exact_le (p q : Position) : exactKey p ≤ exactKey q ↔ Ordered p q := by
  obtain ⟨⟨u,openU⟩,a⟩ := p
  obtain ⟨⟨v,openV⟩,b⟩ := q
  cases openU <;> cases openV <;>
    simp [exactKey,Ordered,cut_le,kind,Prod.Lex.toLex_le_toLex,side_le] <;> grind

theorem tentative_le (value : ℝ) (p : Position) :
    tentativeKey value ≤ exactKey p ↔ value ≤ p.cut.endpoint := by
  conv_rhs => rw [le_iff_lt_or_eq]
  cases h : p.cut.closed <;>
    simp [tentativeKey,exactKey,kind,h,Prod.Lex.toLex_le_toLex]

theorem exact_lt_top (p : Position) : exactKey p < ⊤ := WithTop.coe_lt_top _

private theorem cut_ext {a b : Cut ℝ} (h : ∀ z, a.Admits z ↔ b.Admits z) : a = b := by
  have low := ProxyCalendar.endpoint_mono (show a.Included b from fun {z} hz => (h z).mp hz)
  have high := ProxyCalendar.endpoint_mono (show b.Included a from fun {z} hz => (h z).mpr hz)
  obtain ⟨u,ac⟩ := a
  obtain ⟨v,bc⟩ := b
  change u ≤ v at low
  change v ≤ u at high
  obtain rfl := le_antisymm low high
  cases ac <;> cases bc <;> first | rfl | exfalso; simpa [Cut.Admits] using h u

/-- An ordinary aligned boundary cannot lie strictly inside a nominal cell. -/
theorem no_interior {origin w t : ℝ} (positive : 0 < w) (i : Nat) (on : OnGrid origin w t) :
    t ≤ origin+(i:ℝ)*w ∨ origin+(i:ℝ)*w+w ≤ t := by
  obtain ⟨j,rfl⟩ := on
  rcases le_or_gt j i with before | after
  · have count : (j:ℝ) ≤ i := by exact_mod_cast before
    exact .inl (by linarith [mul_le_mul_of_nonneg_right count positive.le])
  · have steps : (i:ℝ)+1 ≤ j := by exact_mod_cast after
    have diff := mul_le_mul_of_nonneg_right steps positive.le
    exact .inr (by linarith)

/-- The saved first usable lower endpoint and permanent cap determine either
face of the inhabited native cell. All intervening inherited cuts either retain
the original exception or are ordinary aligned grid boundaries. -/
theorem clipped_faces {origin w a parentLo v : ℝ} {parentHi cap : Cut ℝ} (i : Nat)
    (positive : 0 < w) (live : (clipped origin w i parentLo parentHi cap).Contains v)
    (first : a ≤ parentLo) (left : parentLo = a ∨ OnGrid origin w parentLo)
    (right : cap.Included parentHi ∨ parentHi.closed = false ∧ OnGrid origin w parentHi.endpoint) :
    let cell := clipped origin w i parentLo parentHi cap
    cell.lower = max cell.nominal a ∧ cell.rightCut = meet (lowerCut (cell.nominal+w)) cap := by
  let start := origin+(i:ℝ)*w
  have range := (NativeSchedule.clipped_contains ..).mp live
  change max start parentLo = max start a ∧
    meet (lowerCut (start+w)) (meet parentHi cap) = meet (lowerCut (start+w)) cap
  constructor
  · rcases left with same | on
    · rw [same]
    · have bound : parentLo ≤ start := (no_interior positive i on).resolve_right (by linarith [range.1.2,range.2.1.1])
      rw [max_eq_left bound,max_eq_left (first.trans bound)]
  · apply cut_ext
    intro z
    simp only [NativeSchedule.meet_iff]
    constructor
    · exact fun ⟨edge,_,cut⟩ => ⟨edge,cut⟩
    · rintro ⟨edge,cut⟩
      refine ⟨edge,?_,cut⟩
      rcases right with ub | ⟨tag,on⟩
      · exact ub cut
      · have observed : v < parentHi.endpoint := by simpa [Cut.Admits,tag] using range.2.1.2
        have boundary : start+w ≤ parentHi.endpoint :=
          (no_interior positive i on).resolve_left (not_le_of_gt (range.1.1.trans_lt observed))
        have strict : z < start+w := lt_of_not_ge edge
        simpa [Cut.Admits,tag] using strict.trans_le boundary

/-- The actual replacement key for a failed tentative winner. Positive infinity
represents a minimum outside the permanent cutoff. The group identity consists
of its static side and depth. -/
def corrected (isLeft : Bool) (depth : Nat) (a width cap nominal value : ℝ) : Key :=
  if cap < value then ⊤ else
    let lower := locate nominal width value
    if isLeft then exactKey ⟨lowerCut (max lower a),.left depth⟩
    else exactKey ⟨meet (lowerCut (lower+width)) ⟨cap,true⟩,.right depth⟩

private theorem same_cell {origin w x value : ℝ} (positive : 0 < w) (i : Nat) (on : OnGrid origin w x)
    (contains : x ≤ value ∧ value < x+w)
    (inside : origin+(i:ℝ)*w ≤ value ∧ value < origin+(i:ℝ)*w+w) : x = origin+(i:ℝ)*w := by
  obtain ⟨j,rfl⟩ := on
  have left : j ≤ i := by
    by_contra! strict
    have steps : (i:ℝ)+1 ≤ j := by exact_mod_cast strict
    linarith [mul_le_mul_of_nonneg_right steps positive.le,contains.1,inside.2]
  have right : i ≤ j := by
    by_contra! strict
    have steps : (j:ℝ)+1 ≤ i := by exact_mod_cast strict
    linarith [mul_le_mul_of_nonneg_right steps positive.le,inside.1,contains.2]
  rw [le_antisymm left right]

theorem located_grid {origin w nominal x : ℝ} (base : OnGrid origin w nominal)
    (one : x=nominal ∨ x=nominal+w ∨ x=nominal+w+w) : OnGrid origin w x := by
  obtain ⟨j,h⟩ := base
  rcases one with rfl | rfl | rfl
  · exact ⟨j,h⟩
  · exact ⟨j+1,by rw [h]; push_cast; ring⟩
  · exact ⟨j+2,by rw [h]; push_cast; ring⟩

/-- The constant-comparison replacement agrees with the actual native face of
the region's cell containing the candidate. The comparison admits singleton
cells ending at the permanent cap. -/
theorem corrected_exact {origin w a nominal parentLo cap value : ℝ} {parentHi : Cut ℝ} (i : Nat)
    (isLeft : Bool) (depth : Nat) (positive : 0 < w)
    (live : (clipped origin w i parentLo parentHi ⟨cap,true⟩).Contains value)
    (first : a ≤ parentLo) (left : parentLo=a ∨ OnGrid origin w parentLo)
    (right : (⟨cap,true⟩ : Cut ℝ).Included parentHi ∨ parentHi.closed=false ∧ OnGrid origin w parentHi.endpoint)
    (base : OnGrid origin w nominal)
    (found : let k := locate nominal w value
      k ≤ value ∧ value < k+w ∧ (k=nominal ∨ k=nominal+w ∨ k=nominal+w+w)) :
    let cell := clipped origin w i parentLo parentHi ⟨cap,true⟩
    corrected isLeft depth a w cap nominal value =
      exactKey (if isLeft then ⟨lowerCut cell.lower,.left depth⟩ else ⟨cell.rightCut,.right depth⟩) := by
  have member := (NativeSchedule.clipped_contains ..).mp live
  have bounded : value ≤ cap := member.2.2
  have coordinate := same_cell positive i (located_grid base found.2.2) ⟨found.1,found.2.1⟩ member.1
  obtain ⟨low,high⟩ := clipped_faces i positive live first left right
  cases isLeft with
  | false =>
    dsimp only
    rw [corrected,ite_eq_right (not_lt.mpr bounded)]
    simp only [Bool.false_eq_true,↓reduceIte,coordinate,high]
    rfl
  | true =>
    dsimp only
    rw [corrected,ite_eq_right (not_lt.mpr bounded)]
    simp only [↓reduceIte,coordinate,low]
    rfl

private theorem locate_mono (nominal width : ℝ) (positive : 0 < width) {u v : ℝ} (lower : u ≤ v) :
    locate nominal width u ≤ locate nominal width v := by
  unfold locate
  split <;> split <;> repeat' split
  all_goals linarith

private theorem same_region {a b : Cut ℝ} (region : Region) (included : a.Included b) :
    exactKey ⟨a,region⟩ ≤ exactKey ⟨b,region⟩ := by
  apply (exact_le ..).mpr
  exact ⟨included,fun _ => (side_le region region).mp le_rfl⟩

/-- Between positive transfers, an ordinary decreased minimum never increases the
stored corrected heap key, even when it crosses from infinity back to the grid. -/
theorem corrected_mono (isLeft : Bool) (depth : Nat) (a width cap nominal : ℝ)
    (positive : 0 < width) {u v : ℝ} (down : u ≤ v) :
    corrected isLeft depth a width cap nominal u ≤ corrected isLeft depth a width cap nominal v := by
  by_cases far : cap < v
  · simp [corrected,far]
  have near := not_lt.mpr (down.trans (le_of_not_gt far))
  have lower := locate_mono nominal width positive down
  cases isLeft with
  | true =>
    simp only [corrected,near,far,↓reduceIte]
    exact same_region _ (NativeSchedule.open_le (max_le_max_right _ lower))
  | false =>
    simp only [corrected,near,far,↓reduceIte,Bool.false_eq_true]
    apply same_region
    intro z prior
    obtain ⟨left,right⟩ := (NativeSchedule.meet_iff ..).mp prior
    exact (NativeSchedule.meet_iff ..).mpr
      ⟨NativeSchedule.open_le (by linarith : locate nominal width u+width ≤ locate nominal width v+width) left,right⟩

/-- A genuine on-stack dispatch will pass the physical master's threshold when
the group still carries its tentative proxy. -/
theorem on_stack_visible {r : NativeWarmCorrection.Record} {key : ℝ} {p : Position}
    (located : NativeWarmCorrection.Located r key p.cut) {v : ℝ} (qualifies : r.dispatch.Admits v) :
    tentativeKey (NativeWarmCorrection.tentative r.leftGroup r.cell.width v) ≤ exactKey p :=
  (tentative_le ..).mpr (NativeWarmCorrection.no_hidden located v qualifies)

end UndirectedSSSP.NativeWarmKeys
