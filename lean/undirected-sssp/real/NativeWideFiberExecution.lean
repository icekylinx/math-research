import NativeFiberExecution
import NativeFiberSelectedPaths
import NativeWideWordLifts

/-! The actual wide radial meshes and numbered local arc placements
suffice for a single simultaneous registration in the multi-root
executor. All real writer bases and boundary requests are reached by
the original shortest paths. The output interface asks only for the
observed raw writer on each actual boundary parent. -/

noncomputable section
set_option maxHeartbeats 1500000
set_option quotPrecheck false
namespace UndirectedSSSP.NativeWideFiberExecution
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (geometry)
open NativeRadialCompiler (parameters)
open NativeOldRegistration (Rows base InstalledAt)
open NativeOldFibers (Marks fiber)
open NativeFiberRelocation (extra' physical old)
open NativeCappedForest (ClockTree)
open NativeCopiedRows (Copy)
open NativeCopiedBoundary (Boundary Choice)
open NativeRoles (Address)
open MarkTree (Site)
open OrderedCuts (Location Hierarchy)
open CompleteNativeGrid (PositiveWidths)

variable {n m count : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s}
variable (q : mask.Quotient)
variable (upper : Nat → ClockTree) (inner : (r : Nat) → Site (upper r) → ClockTree)
  (cap : (r : Nat) → Site (upper r) → ℝ)
  (tags : Marks q.addresses.size (NativeCappedForest.family upper inner cap))
  (fallback : Location (NativeCappedForest.family upper inner cap)) (ε ceiling : ℝ)
  (ep : 0<ε) (cp : 0<ceiling) (widths : ∀ i : Fin count, PositiveWidths (NativeCappedForest.family upper inner cap i.val))
local notation "P" => parameters q.addresses.size
local notation "G" => geometry q P
local notation "K" => extra' G ε (P).guard tags ceiling count+1
local notation "O" => old tags count fallback
local notation "F" => physical G ε (P).guard tags ceiling count fallback
local notation "data" => NativeRoles.table G

variable (scope : Copy q.addresses.size (extra' (geometry q (parameters q.addresses.size)) ε (parameters q.addresses.size).guard tags ceiling count+1) → Nat)
  (bottom : Copy q.addresses.size (extra' (geometry q (parameters q.addresses.size)) ε (parameters q.addresses.size).guard tags ceiling count+1) → ℝ)

private theorem guard (n : Nat) : 1≤(parameters n).guard := by norm_num [parameters]

abbrev program := NativeFiberExecution.program q P tags fallback ε ceiling ep (guard q.addresses.size) cp widths scope bottom
local notation "L" => program q upper inner cap tags fallback ε ceiling ep cp widths scope bottom
local notation "Chosen" => NativeFiberSelectedPaths.active q P

abbrev Position (C : ℝ≥0) := NativeNumberedLifts.Placement upper inner cap O ε (P).guard data
  (NativeWideRows.edges q C) (NativeWideWordLifts.label q) (NativeWideRows.mesh q C) (NativeWideRows.macroRow q)

/-- Every role names an old occurrence. Its raw clones refer to the
base role's bucket and introduce no second occupancy test. -/
abbrev Names := ∀ a : Address q.addresses.size, 0<(fiber count tags (base a)).size

theorem common (C : ℝ≥0) (place : Position (count := count) q upper inner cap tags fallback ε C)
    (localShape : ∀ r x, Hierarchy (inner r x)) (names : Names q upper inner cap tags (count := count)) :
    ∃ choose : Address q.addresses.size → Fin K, choose ⟨q.source,.hard⟩=(L).sourceSlot ∧
      ∀ e, Chosen e → Nonempty (NativeFiberSelectedPaths.path q P O ε e.tail) →
        InstalledAt F (L).placement ε (P).guard data choose e := by
  apply NativeFiberExecution.common q P tags fallback ε ceiling ep (guard _) cp widths scope bottom
    (NativeCappedForest.shape upper inner cap localShape) Chosen (fun _ active => active.1)
  · intro e _
    cases e with
    | original k op => exact ⟨names op.tail,names op.head⟩
    | host wake => exact ⟨names ⟨wake.host,.hard⟩,names ⟨wake.guest,.late⟩⟩
  · intro v word
    exact NativeWideWordLifts.bounded q upper inner cap O C ε (NativeCopiedBoundary.label q) (NativeCopiedBoundary.metric q)
      Chosen (fun _ active => active) place localShape word

/-- The output checker consumes the same root/copy layout as the
protected-word registration. Every requested boundary row and its
reachable writer base are automatic. -/
theorem checked (compare : DecidableLE ℝ) (C : ℝ≥0) (place : Position (count := count) q upper inner cap tags fallback ε C)
    (localShape : ∀ r x, Hierarchy (inner r x)) (names : Names q upper inner cap tags (count := count))
    (issued : ∀ pick : Address q.addresses.size → Fin K, pick ⟨q.source,.hard⟩=(L).sourceSlot →
      (∀ e, Chosen e → Nonempty (NativeFiberSelectedPaths.path q P O ε e.tail) → InstalledAt F (L).placement ε (P).guard data pick e) →
      ∀ e : Boundary q P, ∃ w : Choice e, Nonempty (NativeCopiedBoundary.Writer L pick e w)) :
    OutputChecker.check (NativeCopiedSolve.finish compare L) s=true := by
  obtain ⟨pick,initial,registered⟩ := common q upper inner cap tags fallback ε ceiling ep cp widths scope bottom C place localShape names
  have writers := issued pick initial registered
  let donor := fun e : Boundary q P => (writers e).choose
  apply NativeCopiedBoundary.checked compare L pick donor _ (fun e => (writers e).choose_spec)
  intro e
  exact registered _ (NativeFiberSelectedPaths.boundary_selected q P e (donor e)) (NativeFiberSelectedPaths.boundary q P O ε e (donor e))

end UndirectedSSSP.NativeWideFiberExecution
