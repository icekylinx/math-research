import NativeAssignedPacketSeams

/-! The inverse units of all real callbacks crossing one positive
subtree boundary sum to at most two copies of that subtree's inverse
unit. Each summand uses the actual first divergent node of its endpoints. -/
noncomputable section
namespace UndirectedSSSP.NativeAssignedWeightedSeams
open NativeCappedForest (ClockTree)
open NativeVirtualRosters (lca)
open AffordablePlacement (Container)
open MarkTree (Site)
open NativeAdjacentBoundaries (edges)
open NativeAssignedAnchorShortcuts (dated)
open NativeAssignedPacketSeams (bit dated_crossings)
variable {A : Type}

theorem separates {t : ClockTree} (c : Container t) (shape : BarrierOrder.HeightOrdered t)
    (x y : Site t) (diff : bit c x≠bit c y) : c.height≤(lca x y).height := by
  induction c with
  | here => exact (diff ((decide_eq_true trivial).trans (decide_eq_true trivial).symm)).elim
  | @left l w r c ih =>
    cases x with
    | left x => cases y with
      | left y => exact ih shape.2.2.1 x y diff
      | right y => exact (c.height_le shape.2.2.1).trans shape.1
    | right x => cases y with
      | left y => exact (c.height_le shape.2.2.1).trans shape.1
      | right y => exact (diff ((decide_eq_false (fun h=>h)).trans (decide_eq_false (fun h=>h)).symm)).elim
  | @right l w r c ih =>
    cases x with
    | left x => cases y with
      | left y => exact (diff ((decide_eq_false (fun h=>h)).trans (decide_eq_false (fun h=>h)).symm)).elim
      | right y => exact (c.height_le shape.2.2.2).trans shape.2.1
    | right x => cases y with
      | left y => exact (c.height_le shape.2.2.2).trans shape.2.1
      | right y => exact ih shape.2.2.2 x y diff

def crossing {t : ClockTree} (c : Container t) (e : ℝ×(Site t×A)×(Site t×A)) :=
  bit c e.2.1.1 != bit c e.2.2.1

theorem floor {t : ClockTree} (shape : BarrierOrder.HeightOrdered t) (c : Container t)
    (label : Site t→Option A) (e : ℝ×(Site t×A)×(Site t×A))
    (held : e∈edges t (dated label)) (across : crossing c e=true) : c.height≤e.1 := by
  obtain ⟨x,y,left,right,unit⟩ := NativeAssignedAnchorShortcuts.edge_sites t (dated label) e held
  obtain ⟨_,_,eqX⟩ := Option.map_eq_some_iff.mp left
  obtain ⟨_,_,eqY⟩ := Option.map_eq_some_iff.mp right
  have first : x=e.2.1.1 := congrArg Prod.fst eqX
  have last : y=e.2.2.1 := congrArg Prod.fst eqY
  rw [unit,first,last]
  apply separates c shape
  intro eq
  simp [crossing,eq] at across

def load {t : ClockTree} (c : Container t) (label : Site t→Option A) : ℝ :=
  (((edges t (dated label)).filter (crossing c)).map (fun e=>e.1⁻¹)).sum

theorem paid {t : ClockTree} (c : Container t) (shape : BarrierOrder.HeightOrdered t)
    (positive : 0<c.height) (label : Site t→Option A) :
    load c label≤2*c.height⁻¹ := by
  let tape := edges t (dated label)
  let entries := tape.filter (crossing c)
  have one (e) (atE : e∈entries) : e.1⁻¹≤c.height⁻¹ := by
    obtain ⟨held,across⟩ := List.mem_filter.mp atE
    simpa only [one_div] using one_div_le_one_div_of_le positive (floor shape c label e held across)
  have combined (xs : List (ℝ×(Site t×A)×(Site t×A))) (ok : xs⊆entries) :
      (xs.map (fun e=>e.1⁻¹)).sum≤(xs.length:ℝ)*c.height⁻¹ := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      have first := one x (ok List.mem_cons_self)
      have tail := ih (fun a h=>ok (List.mem_cons_of_mem _ h))
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
      linarith only [first,tail]
  have count : entries.length≤2 := by
    change (tape.filter (crossing c)).length≤2
    simpa only [tape,crossing,List.countP_eq_length_filter] using dated_crossings c label
  exact (combined entries (fun _ h=>h)).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast count) (inv_nonneg.mpr positive.le))

end UndirectedSSSP.NativeAssignedWeightedSeams
