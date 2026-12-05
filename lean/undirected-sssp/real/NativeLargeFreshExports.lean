import NativeLargeExteriorReceipts
import NativeOrdinaryArchiveReceipts
import NativeBucketQueries

/-! Traverse only freshly retired handles. The actual rows produced by their archived direct readings are paid once per physical handle. -/
noncomputable section
namespace UndirectedSSSP.NativeLargeFreshExports
open scoped NNReal BigOperators
open OriginalOutput (Graph OriginalWalk)
open NativePhysicalCalendar (Sample)
variable {A V E Z : Type} {g : MarkTree.Tree ℝ} {G : Graph V ℝ≥0 E} {source : V} {point : A→V}
local notation "S" => Sample A A g
local notation "feasible" => PhysicalBusiness.Feasible G source point

def weight (cost : A→Nat) (xs : List S) := (xs.map (fun e => cost e.handle)).sum

variable (write : (a : A) → (d : ℝ≥0) → OriginalWalk G source (point a) d → List Z)

def emitOne (e : S) (valid : feasible e.before.direct) : List Z :=
  match found : e.before.direct e.handle with
  | none => []
  | some p => write e.handle p (valid e.handle p found)

def emit : (xs : List S) → (∀e∈xs,feasible e.before.direct) → List Z
  | [],_ => []
  | e::xs,valid => emitOne write e (valid e List.mem_cons_self)++
      emit xs (fun a h => valid a (List.mem_cons_of_mem _ h))

theorem read {xs : List S} (valid : ∀e∈xs,feasible e.before.direct) (e : S) (present : e∈xs) (p : ℝ≥0)
    (direct : e.before.direct e.handle=some p) (z : Z) (issued : z∈write e.handle p (valid e present e.handle p direct)) :
    z∈emit write xs valid := by
  induction xs with
  | nil => cases present
  | cons a xs ih =>
    rcases List.mem_cons.mp present with same|mem
    · subst a
      apply List.mem_append_left
      unfold emitOne
      split
      next missing => exact False.elim (Option.noConfusion (missing.symm.trans direct))
      next q found =>
        have samePrice : q=p := Option.some.inj (found.symm.trans direct)
        subst q
        exact issued
    · apply List.mem_append_right
      exact ih (fun x h => valid x (List.mem_cons_of_mem _ h)) mem issued

theorem charged (cost : A→Nat) (bound : ∀a p path,(write a p path).length≤cost a)
    (xs : List S) (valid : ∀e∈xs,feasible e.before.direct) :
    (emit write xs valid).length≤weight cost xs := by
  induction xs with
  | nil => exact le_rfl
  | cons e xs ih =>
    have head : (emitOne write e (valid _ List.mem_cons_self)).length≤cost e.handle := by
      unfold emitOne
      split
      · exact Nat.zero_le _
      · exact bound _ _ _
    rw [emit,List.length_append]
    exact Nat.add_le_add head (ih _)

theorem append {cost : A→Nat} (xs ys : List S) : weight cost (xs++ys)=weight cost xs+weight cost ys := by
  simp [weight]

theorem stock {k : Nat} {R : Type} (addr : R→Fin k) (rs : List R)
    (xs : List (Sample (Fin k) (Fin k) g)) (unique : (xs.map Sample.handle).Nodup) :
    weight (fun a => ((BusinessIndex.bucketed (fun z => some (addr z)) rs).get a).length) xs≤rs.length := by
  let price := fun a => ((BusinessIndex.bucketed (fun z => some (addr z)) rs).get a).length
  have total := NativeBucketQueries.bucket_volume addr rs
  change (∑i : Fin k,price i)=rs.length at total
  rw [←total]
  change (xs.map (price ∘ Sample.handle)).sum≤_
  rw [←List.map_map,←List.sum_toFinset _ unique]
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

end UndirectedSSSP.NativeLargeFreshExports
