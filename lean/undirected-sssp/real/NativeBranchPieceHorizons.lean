import NativeBranchGapBills

/-! Every actual piece-width calendar stops at its own horizon. Recharging
tree ancestors within the root-isolated pieces bounds the number of dispatch
references across all such calendars, even when another piece in the same
comparison component has a much later final event. -/
noncomputable section
namespace UndirectedSSSP.NativeBranchPieceHorizons
open scoped NNReal
open NativeSmallBranchInput (Input)
open NativeBranchPieces (piece Piece)
open NativeBranchGapBills (Key name base)
open NativeBranchPayments (count)
set_option quotPrecheck false
variable {n m h : Nat} (P : Input n m h)
local notation "G" => NativeBranchCalendarGeometry.ofInput P
local notation "rad" => NativeSmallBranchMetrics.radius P
local notation "len" => NativeSmallBranchMetrics.length P
local notation "win" => (NativeBranchWindows.windows G).get
local notation "comp" => NativeBranchComponents.comparisonAt G
local notation "dep" => fun x => ((G).data.get x).item.record.depth
local notation "bare" => P.edges

theorem source_zero : len P.source=0 := by
  have best : OriginalOutput.IsDistance (OriginalSSSP.Graph P.edges) P.source P.source 0 := ⟨.nil,fun _ _ => zero_le⟩
  have rz := le_antisymm (NativeSmallBranchMetrics.brackets P best).1 zero_le
  have bound := (NativeSmallBranchMetrics.span P P.source).2
  rw [rz,mul_zero] at bound
  exact le_antisymm bound zero_le

theorem certificate (x : Fin n) (l : ℝ≥0) (covers : rad x≤2*l) :
    ∃ys : Finset (Fin n), len x≤l+∑y∈ys,rad y ∧
      ∀y∈ys,piece P y=piece P x ∧ rad y≤2*l ∧ dep y≤dep x := by
  generalize depthEq : dep x=fuel
  induction fuel using Nat.strong_induction_on generalizing x with
  | ind fuel ih =>
    by_cases z : len x=0
    · exact ⟨∅,z ▸ zero_le,by simp⟩
    · obtain ⟨u,i,kept,edge,count,total,scale⟩ := (G).parent x z
      change len x=len u+_ at total
      change rad x=max (rad u) _ at scale
      have parentDepth : dep u+1=dep x := count
      have weight : ((bare).get i).weight≤rad x := by rw [scale]; exact le_max_right _ _
      by_cases same : piece P u=piece P x
      · have low : rad u≤2*l := (le_max_left _ _).trans (scale ▸ covers)
        obtain ⟨ys,price,location⟩ := ih (dep u) (by omega) u low rfl
        have fresh : x∉ys := fun h => by have d := (location x h).2.2; omega
        refine ⟨insert x ys,?_,?_⟩
        · rw [Finset.sum_insert fresh,total]
          exact (add_le_add price weight).trans_eq (by ac_rfl)
        · intro y hy
          rcases Finset.mem_insert.mp hy with rfl|old
          · exact ⟨rfl,covers,depthEq.le⟩
          · have loc := location y old
            exact ⟨loc.1.trans same,loc.2.1,loc.2.2.trans (by omega)⟩
      · have left : len u≤len x := total ▸ le_add_of_nonneg_right zero_le
        have xnz : x≠P.source := fun eq => z (eq ▸ source_zero P)
        have drops : len u=0 ∨ 16*len u<rad x := by
          by_cases root : u=P.source
          · exact .inl (root ▸ source_zero P)
          · right
            by_contra no
            have near : NativeBranchComponents.Comparison G u x := by
              refine ⟨?_,le_of_not_gt no⟩
              exact (((G).span u).1.trans left).trans (le_mul_of_one_le_left' (by norm_num))
            apply same
            apply (NativeBareComponents.connected P.edges (NativeBranchPieces.flags P) u x).mpr
            exact .cons ⟨i,edge,(NativeBranchPieces.flag P edge).mpr ⟨kept,near,root,xnz⟩⟩ (.nil _)
        have small : len u≤l := by
          rcases drops with zero|drops
          · rw [zero];exact zero_le
          have two : 2*len u≤16*len u := mul_le_mul_of_nonneg_right (by norm_num : (2:ℝ≥0)≤16) zero_le
          exact (mul_le_mul_iff_right₀ (by norm_num : (0:ℝ≥0)<2)).mp ((two.trans drops.le).trans covers)
        refine ⟨{x},?_,?_⟩
        · rw [Finset.sum_singleton,total]
          exact add_le_add small weight
        · intro y mem
          obtain rfl := Finset.mem_singleton.mp mem
          exact ⟨rfl,covers,depthEq.le⟩

set_option maxHeartbeats 2000000 in
/-- Distinct occupied component/rank pairs each choose one real horizon
witness. The result counts every cell in their padded numeric calendars. -/
theorem calendar_slots (bs : Finset (Key P)) (pick : Key P → Fin n)
    (real : ∀b∈bs,name P (pick b)=b ∧ 0<rad (pick b)) :
    (∑b∈bs,count G (pick b))≤65*bs.card+256*n := by
  classical
  let width (b : Key P) := NativeBranchGapBills.width P b
  have prop (b) (h : b∈bs) :
      (win (pick b)).low=width b ∧ 0<base P b.1 ∧ rad (pick b)≤2*width b := by
    obtain ⟨key,pp⟩ := real b h
    have atPiece : piece P (pick b)=b.1 := congrArg Prod.fst key
    have cc : comp (pick b)=comp (NativeBranchPieces.root P b.1) := NativeBranchPieces.compared P
      (atPiece.trans ((NativeRadialSCC.valid _).root b.1).symm)
    have named := NativeBranchWindows.numbered G pp
    have rr : (win (pick b)).lowRank=b.2 := congrArg Prod.snd key
    rw [named] at rr
    have low : (win (pick b)).low=width b := by
      rw [named]
      change NativeBranchTables.base G (comp (pick b))*2^(NativeBranchRanks.rIndex G (pick b))=_
      rw [cc,show NativeBranchRanks.rIndex G (pick b)=b.2 from rr]
      rfl
    exact ⟨low,by unfold base; rw [←cc]; exact NativeBranchTables.positive_base G _ pp,
      low ▸ (NativeBranchWindows.brackets G pp).2.1.le⟩
  let paid (b : Key P) := if h : b∈bs then (certificate P (pick b) (width b) (prop b h).2.2).choose else ∅
  have witness (b) (h : b∈bs) : len (pick b)≤width b+∑ y∈paid b,rad y ∧
      ∀y∈paid b,piece P y=b.1 ∧ rad y≤2*width b := by
    simp only [paid,dite_eq_left h]
    have collect := (certificate P (pick b) (width b) (prop b h).2.2).choose_spec
    exact ⟨collect.1,fun y hy => ⟨(collect.2 y hy).1.trans (congrArg Prod.fst (real b h).1),(collect.2 y hy).2.1⟩⟩
  let charge (b : Key P) (y : Fin n) : ℝ≥0 := if y∈paid b then rad y/width b else 0
  have local_sum (b) : (∑y,charge b y)=∑y∈paid b,rad y/width b := by simp [charge]
  have each (b) (h : b∈bs) : (count G (pick b):ℝ≥0)≤65+64*(∑y,charge b y) := by
    have posBase := (prop b h).2.1
    have wp : 0<width b := mul_pos posBase (pow_pos (by norm_num) _)
    have cost := NativeBranchPayments.count_price G (pick b) (real b h).2
    rw [(prop b h).1] at cost
    have q := div_le_div_of_nonneg_right (witness b h).1 wp.le
    rw [add_div,div_self wp.ne'] at q
    calc _ ≤ 1+64*(len (pick b)/width b) := cost
         _ ≤ 1+64*(1+(∑y∈paid b,rad y)/width b) := add_le_add le_rfl (mul_le_mul_of_nonneg_left q (by norm_num))
         _ = 65+64*(∑ y,charge b y) := by rw [local_sum]; simp only [div_eq_mul_inv,←Finset.sum_mul]; ring
  have tail (y : Fin n) : (∑b∈bs,charge b y)≤4 := by
    apply BoxVolume.tail_budget bs paid (piece P) (base P) rad _ y
    intro b h v inBox
    have loc := (witness b h).2 v inBox
    exact ⟨loc.1.symm,(prop b h).2.1,loc.2⟩
  have cap : (∑b∈bs, ∑ y,charge b y)≤4*(n:ℝ≥0) := by
    rw [Finset.sum_comm]
    calc _ ≤ ∑_y : Fin n,(4:ℝ≥0) := Finset.sum_le_sum (fun y _ => tail y)
         _ = _ := by simp [nsmul_eq_mul,mul_comm]
  have total := Finset.sum_le_sum (s:=bs) (fun b h => each b h)
  rw [Finset.sum_add_distrib,Finset.sum_const,←Finset.mul_sum] at total
  have bound : (∑b∈bs,(count G (pick b):ℝ≥0))≤65*bs.card+256*n := by
    calc _ ≤ (bs.card:ℝ≥0)*65+64*(∑b∈bs,∑y,charge b y) := by simpa only [nsmul_eq_mul] using total
         _ ≤ (bs.card:ℝ≥0)*65+64*(4*(n:ℝ≥0)) := add_le_add le_rfl (mul_le_mul_of_nonneg_left cap (by norm_num))
         _ = _ := by ring
  exact_mod_cast bound


end UndirectedSSSP.NativeBranchPieceHorizons
