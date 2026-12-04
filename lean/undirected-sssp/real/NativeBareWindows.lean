import NativeBareRankScan

/-! Numerical releases and deadlines of the fine bare calendars.
The lower entry is thirty-two times the cell width, so testing an edge
only requires additions and comparisons on the stored real numbers.
The upper entry is the strict doubling successor of the actual tree
length. Inactive and zero-radius sites use the zero singleton. -/
noncomputable section
namespace UndirectedSSSP.NativeBareWindows

open scoped NNReal BigOperators
open LocalArms (Uses)
variable {n m k : Nat} {s : Fin n} {es : OriginalMarks.Original n m}
    {p : OriginalMarks.Prepared es s k} {g : HardeningPipeline.Geometry es p}
    {included : ∀ v,OriginalMarks.selected p v=true → g.stage.hard.get v=true}
variable (out : ReferencePivots.Result g included) (eta : ℝ≥0) (positive : ∀ i,0<(es i).cost) (limit : Nat) (nonzero : 0<limit)
set_option quotPrecheck false
local notation "F" => ReferenceFineScales.fine out eta positive limit nonzero
local notation "Q" => (ReferenceFinePhysical.index out eta positive limit nonzero).size
local notation "bare" => (F).bare
local notation "rad" => NativeBarePriceEdges.radius out eta positive limit nonzero
local notation "len" => NativeBarePriceEdges.length out eta positive limit nonzero
local notation "comp" => NativeBareComponents.comparisonAt out eta positive limit nonzero
local notation "parts" => NativeBareComponents.comparison out eta positive limit nonzero
local notation "tables" => NativeBareTables.bank out eta positive limit nonzero
local notation "base" => NativeBareTables.base out eta positive limit nonzero
local notation "ri" => NativeBareRanks.rIndex out eta positive limit nonzero
local notation "li" => NativeBareRanks.lIndex out eta positive limit nonzero
local notation "seen" => NativeBareRankScan.levels out eta positive limit nonzero
local notation "data" => NativeBarePriceEdges.data out eta positive limit nonzero

structure Window where
  lowRank : Nat
  endRank : Nat
  low : ℝ≥0
  stop : ℝ≥0
deriving DecidableEq

def upperQueries :=
  let levels := seen
  let search := NativeBareRanks.query out eta positive limit nonzero true
  Vector.ofFn (fun x : Fin Q => search x (levels.get x))

def windows : Vector Window Q :=
  let prices := data
  let levels := seen
  let upper := upperQueries out eta positive limit nonzero
  let cells := tables
  let blocks := (parts).2.owner
  Vector.ofFn (fun x : Fin Q =>
    if (prices.get x).radius=0 then ⟨0,0,0,0⟩ else
      let l := levels.get x
      let h := (upper.get x).1+1
      let grid := cells.get (blocks.get x)
      ⟨l,h,grid[l]?.getD 0,grid[h]?.getD 0⟩)
local notation "win" => (windows out eta positive limit nonzero).get

theorem empty {x : Fin Q} (z : rad x=0) : win x=⟨0,0,0,0⟩ := by
  have evaluation := Vector.getElem_ofFn (f:=fun x : Fin Q =>
    if ((data).get x).radius=0 then (⟨0,0,0,0⟩ : Window) else
      let l := (seen).get x
      let h := ((upperQueries out eta positive limit nonzero).get x).1+1
      let grid := (tables).get (comp x)
      ⟨l,h,grid[l]?.getD 0,grid[h]?.getD 0⟩) x.isLt
  change win x=_ at evaluation
  exact evaluation.trans (ite_eq_left z)

theorem numbered {x : Fin Q} (pos : 0<rad x) :
    win x=⟨ri x,li x+1,base (comp x)*2^(ri x),base (comp x)*2^(li x+1)⟩ := by
  have upper : (upperQueries out eta positive limit nonzero).get x=NativeBareRanks.query out eta positive limit nonzero true x ((seen).get x) := Vector.getElem_ofFn x.isLt
  have body : win x=if ((data).get x).radius=0 then ⟨0,0,0,0⟩ else
      let l := (seen).get x
      let h := ((upperQueries out eta positive limit nonzero).get x).1+1
      let grid := (tables).get (comp x)
      ⟨l,h,grid[l]?.getD 0,grid[h]?.getD 0⟩ := Vector.getElem_ofFn x.isLt
  have limitHi := NativeBareRanks.indices out eta positive limit nonzero x pos
  rw [NativeBareRanks.table_size] at limitHi
  rw [body,ite_eq_right (show ((data).get x).radius≠0 from pos.ne')]
  dsimp only
  rw [upper,NativeBareRankScan.level,NativeBareRanks.upper out eta positive limit nonzero pos,
    NativeBareTables.get _ _ _ _ _ _ _ limitHi,
    NativeBareTables.get _ _ _ _ _ _ _ ((NativeBareRanks.length_places out eta positive limit nonzero x pos).1.trans ((Nat.le_succ _).trans limitHi))]

theorem brackets {x : Fin Q} (pos : 0<rad x) :
    (win x).low≤rad x ∧ rad x<2*(win x).low ∧ len x<(win x).stop ∧ (win x).stop≤2*len x := by
  rw [numbered out eta positive limit nonzero pos]
  obtain ⟨l,r⟩ := NativeBareRanks.radius_brackets out eta positive limit nonzero x pos
  obtain ⟨a,b⟩ := NativeBareRanks.length_brackets out eta positive limit nonzero x pos
  refine ⟨l,?_,b,?_⟩
  · change rad x<2*(base (comp x)*2^(ri x))
    rw [pow_succ] at r
    convert r using 1; ring
  · change base (comp x)*2^(li x+1)≤2*len x
    rw [pow_succ]
    convert mul_le_mul_of_nonneg_left a (by norm_num : (0:ℝ≥0)≤2) using 1; ring

theorem low_le (x : Fin Q) : (win x).low≤rad x := by
  by_cases z : rad x=0
  · rw [empty out eta positive limit nonzero z,z]
  · exact (brackets out eta positive limit nonzero (lt_of_le_of_ne zero_le (Ne.symm z))).1

theorem equal_units {x y : Fin Q} (component : comp x=comp y) (radii : rad x=rad y) :
    (win x).low=(win y).low ∧ (win x).lowRank=(win y).lowRank := by
  by_cases zero : rad x=0
  · rw [empty out eta positive limit nonzero zero,empty out eta positive limit nonzero (radii ▸ zero)]
    exact ⟨rfl,rfl⟩
  · have px : 0<rad x := lt_of_le_of_ne zero_le (Ne.symm zero)
    rw [numbered out eta positive limit nonzero px,numbered out eta positive limit nonzero (radii ▸ px)]
    have rr : ri x=ri y := by unfold NativeBareRanks.rIndex; rw [component,radii]
    rw [component,rr]
    exact ⟨rfl,rfl⟩

theorem barriers {x y : Fin Q} {i} (edge : Uses bare x i y) (cross : comp x≠comp y) :
    ((win x).stop<(win y).low ∧ len x<((bare).get i).weight) ∨
      ((win y).stop<(win x).low ∧ len y<((bare).get i).weight) := by
  have jump {a b : Fin Q} (gap : 16*len a<rad b) (pays : rad b≤((bare).get i).weight) :
      (win a).stop<(win b).low ∧ len a<((bare).get i).weight := by
    have pos : 0<rad b := zero_le.trans_lt gap
    have floor := (brackets out eta positive limit nonzero pos).2.1
    have hi : (win a).stop≤2*len a := by
      by_cases z : rad a=0
      · rw [empty out eta positive limit nonzero z]; exact zero_le
      · exact (brackets out eta positive limit nonzero (lt_of_le_of_ne zero_le (Ne.symm z))).2.2.2
    have less : 2*len a<(win b).low := by
      have four : 2*(2*len a)≤16*len a := by
        rw [←mul_assoc]
        exact mul_le_mul_of_nonneg_right (by norm_num : (2:ℝ≥0)*2≤16) zero_le
      exact (mul_lt_mul_iff_right₀ (by norm_num : (0:ℝ≥0)<2)).mp ((four.trans_lt gap).trans floor)
    exact ⟨hi.trans_lt less,((le_mul_of_one_le_left' (by norm_num : (1:ℝ≥0)≤16)).trans_lt gap).trans_le pays⟩
  exact (NativeBareComponents.disjoint out eta positive limit nonzero edge cross).elim (fun h => .inl (jump h.1 h.2)) (fun h => .inr (jump h.1 h.2))

theorem comparisons : (NativeBareRankScan.run out eta positive limit nonzero).comparisons+
    (∑ x : Fin Q,((upperQueries out eta positive limit nonzero).get x).2)≤2*Q*(Accounting.T n+8) := by
  have one (x : Fin Q) : ((upperQueries out eta positive limit nonzero).get x).2≤Accounting.T n+8 := by
    have eval : (upperQueries out eta positive limit nonzero).get x=NativeBareRanks.query out eta positive limit nonzero true x ((seen).get x) := Vector.getElem_ofFn x.isLt
    rw [eval]
    exact (NativeBareRanks.fee_at out eta positive limit nonzero true x _).trans (NativeBareRanks.fee_bound n)
  have all := Finset.sum_le_sum (s:=Finset.univ) (fun x _ => one x)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] at all
  have scan := (NativeBareRankScan.work out eta positive limit nonzero).2.2
  calc _ ≤ Q*(Accounting.T n+8)+Q*(Accounting.T n+8) := Nat.add_le_add scan all
       _ = _ := by ring

end UndirectedSSSP.NativeBareWindows
