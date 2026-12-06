import NativeBranchRankScan


/-! Numerical releases and deadlines of the fine bare calendars.
The lower entry is thirty-two times the cell width, so testing an edge
only requires additions and comparisons on the stored real numbers.
The upper entry is the strict doubling successor of the actual tree
length. Inactive and zero-radius sites use the zero singleton. -/
noncomputable section
namespace UndirectedSSSP.NativeBranchWindows

open scoped NNReal BigOperators
open LocalArms (Uses)
variable {nv ne branchBound : Nat} (G : NativeBranchCalendarGeometry.Geometry nv ne branchBound)
set_option quotPrecheck false
local notation "Q" => nv
local notation "bare" => G.edges
local notation "rad" => NativeBranchCalendarGeometry.radius G
local notation "len" => NativeBranchCalendarGeometry.length G
local notation "comp" => NativeBranchComponents.comparisonAt G
local notation "parts" => NativeBranchComponents.comparison G
local notation "tables" => NativeBranchTables.bank G
local notation "base" => NativeBranchTables.base G
local notation "ri" => NativeBranchRanks.rIndex G
local notation "li" => NativeBranchRanks.lIndex G
local notation "seen" => NativeBranchRankScan.levels G
local notation "data" => G.data

structure Window where
  lowRank : Nat
  endRank : Nat
  low : ℝ≥0
  stop : ℝ≥0
deriving DecidableEq

def upperQueries :=
  let levels := seen
  let search := NativeBranchRanks.query G true
  Vector.ofFn (fun x : Fin Q => search x (levels.get x))

def windows : Vector Window Q :=
  let prices := data
  let levels := seen
  let upper := upperQueries G
  let cells := tables
  let blocks := (parts).2.owner
  Vector.ofFn (fun x : Fin Q =>
    if (prices.get x).radius=0 then ⟨0,0,0,0⟩ else
      let l := levels.get x
      let h := (upper.get x).1+1
      let grid := cells.get (blocks.get x)
      ⟨l,h,grid[l]?.getD 0,grid[h]?.getD 0⟩)
local notation "win" => (windows G).get

theorem empty {x : Fin Q} (z : rad x=0) : win x=⟨0,0,0,0⟩ := by
  have evaluation := Vector.getElem_ofFn (f:=fun x : Fin Q =>
    if ((data).get x).radius=0 then (⟨0,0,0,0⟩ : Window) else
      let l := (seen).get x
      let h := ((upperQueries G).get x).1+1
      let grid := (tables).get (comp x)
      ⟨l,h,grid[l]?.getD 0,grid[h]?.getD 0⟩) x.isLt
  change win x=_ at evaluation
  exact evaluation.trans (ite_eq_left z)

theorem numbered {x : Fin Q} (pos : 0<rad x) :
    win x=⟨ri x,li x+1,base (comp x)*2^(ri x),base (comp x)*2^(li x+1)⟩ := by
  have upper : (upperQueries G).get x=NativeBranchRanks.query G true x ((seen).get x) := Vector.getElem_ofFn x.isLt
  have body : win x=if ((data).get x).radius=0 then ⟨0,0,0,0⟩ else
      let l := (seen).get x
      let h := ((upperQueries G).get x).1+1
      let grid := (tables).get (comp x)
      ⟨l,h,grid[l]?.getD 0,grid[h]?.getD 0⟩ := Vector.getElem_ofFn x.isLt
  have limitHi := NativeBranchRanks.indices G x pos
  rw [NativeBranchRanks.table_size] at limitHi
  rw [body,ite_eq_right (show ((data).get x).radius≠0 from pos.ne')]
  dsimp only
  rw [upper,NativeBranchRankScan.level,NativeBranchRanks.upper G pos,
    NativeBranchTables.get G _ _ limitHi,
    NativeBranchTables.get G _ _ ((NativeBranchRanks.length_places G x pos).1.trans ((Nat.le_succ _).trans limitHi))]

theorem brackets {x : Fin Q} (pos : 0<rad x) :
    (win x).low≤rad x ∧ rad x<2*(win x).low ∧ len x<(win x).stop ∧ (win x).stop≤2*len x := by
  rw [numbered G pos]
  obtain ⟨l,r⟩ := NativeBranchRanks.radius_brackets G x pos
  obtain ⟨a,b⟩ := NativeBranchRanks.length_brackets G x pos
  refine ⟨l,?_,b,?_⟩
  · change rad x<2*(base (comp x)*2^(ri x))
    rw [pow_succ] at r
    convert r using 1; ring
  · change base (comp x)*2^(li x+1)≤2*len x
    rw [pow_succ]
    convert mul_le_mul_of_nonneg_left a (by norm_num : (0:ℝ≥0)≤2) using 1; ring

theorem low_le (x : Fin Q) : (win x).low≤rad x := by
  by_cases z : rad x=0
  · rw [empty G z,z]
  · exact (brackets G (lt_of_le_of_ne zero_le (Ne.symm z))).1

theorem equal_units {x y : Fin Q} (component : comp x=comp y) (radii : rad x=rad y) :
    (win x).low=(win y).low ∧ (win x).lowRank=(win y).lowRank := by
  by_cases zero : rad x=0
  · rw [empty G zero,empty G (radii ▸ zero)]
    exact ⟨rfl,rfl⟩
  · have px : 0<rad x := lt_of_le_of_ne zero_le (Ne.symm zero)
    rw [numbered G px,numbered G (radii ▸ px)]
    have rr : ri x=ri y := by unfold NativeBranchRanks.rIndex; rw [component,radii]
    rw [component,rr]
    exact ⟨rfl,rfl⟩

theorem barriers {x y : Fin Q} {i} (edge : Uses bare x i y) (cross : comp x≠comp y) :
    ((win x).stop<(win y).low ∧ len x<((bare).get i).weight) ∨
      ((win y).stop<(win x).low ∧ len y<((bare).get i).weight) := by
  have jump {a b : Fin Q} (gap : 16*len a<rad b) (pays : rad b≤((bare).get i).weight) :
      (win a).stop<(win b).low ∧ len a<((bare).get i).weight := by
    have pos : 0<rad b := zero_le.trans_lt gap
    have floor := (brackets G pos).2.1
    have hi : (win a).stop≤2*len a := by
      by_cases z : rad a=0
      · rw [empty G z]; exact zero_le
      · exact (brackets G (lt_of_le_of_ne zero_le (Ne.symm z))).2.2.2
    have less : 2*len a<(win b).low := by
      have four : 2*(2*len a)≤16*len a := by
        rw [←mul_assoc]
        exact mul_le_mul_of_nonneg_right (by norm_num : (2:ℝ≥0)*2≤16) zero_le
      exact (mul_lt_mul_iff_right₀ (by norm_num : (0:ℝ≥0)<2)).mp ((four.trans_lt gap).trans floor)
    exact ⟨hi.trans_lt less,((le_mul_of_one_le_left' (by norm_num : (1:ℝ≥0)≤16)).trans_lt gap).trans_le pays⟩
  exact (NativeBranchComponents.disjoint G edge cross).elim (fun h => .inl (jump h.1 h.2)) (fun h => .inr (jump h.1 h.2))

theorem comparisons : (NativeBranchRankScan.run G).comparisons+
    (∑ x : Fin Q,((upperQueries G).get x).2)≤2*Q*(NativeBranchRanks.fee branchBound) := by
  have one (x : Fin Q) : ((upperQueries G).get x).2≤NativeBranchRanks.fee branchBound := by
    have eval : (upperQueries G).get x=NativeBranchRanks.query G true x ((seen).get x) := Vector.getElem_ofFn x.isLt
    rw [eval]
    exact (NativeBranchRanks.fee_at G true x _).trans le_rfl
  have all := Finset.sum_le_sum (s:=Finset.univ) (fun x _ => one x)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] at all
  have scan := (NativeBranchRankScan.work G).2.2
  calc _ ≤ Q*(NativeBranchRanks.fee branchBound)+Q*(NativeBranchRanks.fee branchBound) := Nat.add_le_add scan all
       _ = _ := by ring

end UndirectedSSSP.NativeBranchWindows
