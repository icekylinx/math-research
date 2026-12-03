import NativeRoleWords
import OrderedCuts
import SSSP.Addresses

/-! One old clock copy per selected logical role. The same base must
serve all selected incoming and outgoing operations at a join. -/

noncomputable section

namespace UndirectedSSSP.NativeRoleAddresses

open scoped NNReal
open NativeRoles (Address)
open OrderedCuts (Location PairLe original contracted Hierarchy)
open Addresses (Row Word Lift)
open Hardening (Length)
open OriginalOutput (OriginalWalk IsDistance)
open NativeSelectedPaths (graph)

variable {n m k : Nat} {s : Fin n} {es : OriginalMarks.Original n m}
variable {p : OriginalMarks.Prepared es s k} {g : HardeningPipeline.Geometry es p}
variable {dist : Fin n → ℝ≥0} {ε : ℝ} {factor : ℝ≥0}
variable {V : Type*} (address : V → Address n)

structure Selected where
  tail : V
  head : V
  travel : ℝ≥0
  support : ℝ≥0
  threshold : ℝ
  physical : NativeRoleWords.Row g dist ε factor (address tail) (address head) travel support

variable {trees : Nat → MarkTree.Tree ℝ}
variable (copy : V → Nat → Location trees)
variable (sorted : ∀ v i j, i≤j → PairLe (original (copy v i)) (original (copy v j)))

def Selected.order (e : Selected (g := g) (dist := dist) (ε := ε) (factor := factor) address) : Row V :=
  OrderedCuts.forestRow e.threshold e.tail e.head (copy e.tail) (copy e.head) (sorted e.tail) (sorted e.head)

def Rows (selected : List (Selected (g := g) (dist := dist) (ε := ε) (factor := factor) address)) :
    Row V → Prop := fun row => ∃ e∈selected, Selected.order address copy sorted e=row

private theorem push {x y z : Address n} {a b c d : ℝ≥0}
    (word : NativeRoleWords.Word g dist ε factor x y a b)
    (row : NativeRoleWords.Row g dist ε factor y z c d) :
    NativeRoleWords.Word g dist ε factor x z (a+c) (b+d) := by
  induction word with
  | nil =>
    simpa only [zero_add,add_zero] using (NativeRoleWords.Word.cons row
      (.nil z))
  | cons edge _ ih =>
    simpa only [add_assoc] using NativeRoleWords.Word.cons edge (ih row)

/-- Each lifted address word still names a path of actual compiled raw,
clock, or host operations, with its own total natural support. -/
theorem physical_word
    {selected : List (Selected (g := g) (dist := dist) (ε := ε) (factor := factor) address)}
    {src v : V} (word : Word (Rows address copy sorted selected) src v) :
    ∃ travel support, NativeRoleWords.Word g dist ε factor (address src) (address v) travel support := by
  induction word with
  | nil => exact ⟨0,0,.nil _⟩
  | snoc _ row source tail ih =>
    obtain ⟨e,_,rfl⟩ := source
    obtain ⟨a,b,served⟩ := ih
    change e.tail = _ at tail
    rw [← tail] at served
    exact ⟨a+e.travel,b+e.support,push served e.physical⟩

theorem within_root {x y : Location trees} (same : x.tree=y.tree)
    (shape : ∀ t, Hierarchy (trees t)) (threshold : ℝ) :
    PairLe (contracted threshold x) (contracted threshold y) ↔
      OrderedCuts.permits threshold x.site (same.symm ▸ y.site) := by
  obtain ⟨i,x⟩ := x
  obtain ⟨j,y⟩ := y
  change i=j at same
  subst j
  exact OrderedCuts.same_root shape threshold i x y

/-- Every source word has a bounded lift in the native ordered forest.
The common choice therefore works for all selected operations at once.
Source copy zero is the prescribed native source. -/
theorem common
    (selected : List (Selected (g := g) (dist := dist) (ε := ε) (factor := factor) address))
    (src : V) (cap : V → Nat) (fixed : cap src=0)
    (reachable : ∀ v, Nonempty (Word (Rows address copy sorted selected) src v))
    (lifts : ∀ {v} (word : Word (Rows address copy sorted selected) src v),
      ∃ i≤cap v, Lift 0 word i) :
    ∃ choose : V → Nat, choose src=0 ∧ (∀ v, choose v≤cap v) ∧
      ∀ e∈selected, PairLe (contracted e.threshold (copy e.tail (choose e.tail)))
        (contracted e.threshold (copy e.head (choose e.head))) := by
  obtain ⟨phi,bounded,passes⟩ := Addresses.simultaneous 0 cap reachable lifts
  have source := bounded src
  rw [fixed] at source
  exact ⟨phi,Nat.eq_zero_of_le_zero source,bounded,fun e mem =>
    passes (Selected.order address copy sorted e) ⟨e,mem,rfl⟩⟩

end UndirectedSSSP.NativeRoleAddresses
