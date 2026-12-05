import LocalCopies
import SSSP.RawRetirement

/-! Recover the original answer by minimizing the actual stored direct
prices of all four local copies. Missing prices contribute no candidate. -/
noncomputable section
namespace UndirectedSSSP.NativeOrdinaryCopyMinimum
open scoped NNReal
open LocalCopies (Phase)
open RawRetirement (Covers)
def ports : List (Phase × Bool) := [(.inward,false),(.inward,true),(.outward,false),(.outward,true)]

def result (stored : Phase→Bool→Option ℝ≥0) := (ports.filterMap (fun p => stored p.1 p.2)).min?

theorem selected {stored : Phase→Bool→Option ℝ≥0} {w : ℝ≥0} (found : result stored=some w) :
    ∃phase bit,stored phase bit=some w := by
  obtain ⟨p,_,read⟩ := List.mem_filterMap.mp (List.min?_mem found)
  exact ⟨p.1,p.2,read⟩

theorem bounded (stored : Phase→Bool→Option ℝ≥0) (phase : Phase) (bit : Bool) (cap : ℝ≥0) (price : Covers (stored phase bit) cap) :
    Covers (result stored) cap := by
  obtain ⟨w,read,le⟩ := price
  let xs := ports.filterMap fun p => stored p.1 p.2
  have present : (phase,bit)∈ports := by cases phase <;> cases bit <;> decide
  have member : w∈xs := List.mem_filterMap.mpr ⟨_,present,read⟩
  cases got : xs.min? with
  | none => have impossible : w∈[] := (List.min?_eq_none_iff.mp got) ▸ member;cases impossible
  | some z => exact ⟨z,got,((List.min?_eq_some_iff.mp got).2 w member).trans le⟩
end UndirectedSSSP.NativeOrdinaryCopyMinimum
