import NativeSoftBodyReplayAgenda

/-! Determinism of the recorded physical root trace. The auxiliary body,
calendar and quote implementations may differ, while each opened entry is
uniquely fixed by its original job and its incoming physical book. -/

noncomputable section
namespace UndirectedSSSP.NativeSoftBodyReplayProjection
open NativeCappedRootAgenda (Spec Trace)
open ClosedPhysicalRoot (Book)

theorem unique {A T P J E : Type} [DecidableEq T] (spec : Spec A T P J E r) (seeds : List Nat)
    (fired : ∀e,GraphForest.rootEnabled seeds (spec.before e) (spec.root (spec.declared e)).val=true)
    (one : ∀e f,spec.declared e=spec.declared f → spec.before e=spec.before f → e=f)
    {xs ys : List J} {a b z w : Book A T} {ls rs : List E}
    (left : Trace spec seeds xs a ls z) (right : Trace spec seeds ys b rs w)
    (jobs : xs=ys) (books : a=b) : ls=rs ∧ z=w := by
  induction left generalizing ys b rs w with
  | nil a =>
    cases right with
    | nil => exact ⟨rfl,books⟩
    | skip => cases jobs
    | step => cases jobs
  | skip j cold next ih =>
    cases right with
    | nil => cases jobs
    | skip k cold' tail =>
      exact ih tail (List.cons.inj jobs).2 books
    | step e tail =>
      have eq := (List.cons.inj jobs).1
      have hot := fired e
      rw [←eq,←books,cold] at hot
      contradiction
  | step e next ih =>
    cases right with
    | nil => cases jobs
    | skip k cold tail =>
      have eq := (List.cons.inj jobs).1
      have hot := fired e
      rw [eq,books,cold] at hot
      contradiction
    | step f tail =>
      obtain ⟨head,same⟩ := List.cons.inj jobs
      have eq := one e f head books
      subst f
      obtain ⟨rest,final⟩ := ih tail same rfl
      exact ⟨congrArg (e::·) rest,final⟩

end UndirectedSSSP.NativeSoftBodyReplayProjection


set_option quotPrecheck false
set_option maxHeartbeats 2800000
namespace UndirectedSSSP.NativeSoftBodyReplayProjection
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (Parameters geometry)
open NativeMemoryJobs (Forest Handle capacity)
open NativeSoftBodyGrowingPrepared (Prepared)
open NativePreparedQuotedEntries (Entry)
open NativeCopiedRows (Copy)
open ClosedPhysicalRoot (Book)
open NativeSoftBodyMemory (owner)
variable {n m : Nat} {source : Fin n} {es : InputEdges n m ℝ≥0} {mask : SourceMask es source}
variable (q : mask.Quotient) (p : Parameters) (D : Forest q.addresses.size) (cfg : NativePreparedQuotedLayout.Configuration q p D)
variable (routing : NativePreparedQuotedRouting.Family q p D cfg)
local notation "G" => OriginalRows.graph (HardeningPipeline.edges q.numerical)
local notation "T" => NativeRoles.table (geometry q p)
local notation "H" => Handle q D
local notation "L" => NativePreparedQuotedLayout.raw q p D cfg
local notation "R" => NativeCopiedReceipts.compiled (L)
local notation "J" => NativeCopiedForest.Job q.addresses.size (2*capacity q D) D.count
local notation "E" => Entry q p D cfg routing
local notation "Pr" => Prepared q p D cfg routing
local notation "roots" => NativeCopiedForest.rootTable (L).source (L).placement
local notation "extent" => 8*q.addresses.size*(2*capacity q D)
local notation "addr" => NativeCopiedForest.addressing (L).source
local notation "own" => fun i => owner (T) ((addr).decode i)
local notation "degree" => fun t => ((R).internal t).length
local notation "bodies" => NativePreparedQuotedLayout.bank q p D cfg

theorem entry (e f : E) (jobs : e.job=f.job) (books : e.before=f.before) : e=f := by
  cases e with
  | mk j in_ before left ran enabled sound arrive =>
    cases f with
    | mk k seen prior right ran' enabled' sound' arrive' =>
      change j=k at jobs
      change before=prior at books
      subst k
      subst prior
      have eq := ran.trans ran'.symm
      subst right
      rfl

theorem converted {jobs : List J} {start final : Book H H} {opened : List E}
    (trace : NativeCappedRootAgenda.Trace (NativeSoftBodyGrowingAgenda.spec q p D cfg routing) (L).seeds jobs start opened final) :
    NativeCappedRootAgenda.Trace (NativePreparedQuotedAgenda.spec q p D cfg routing) (L).seeds jobs start opened final := by
  induction trace with
  | nil => exact .nil _
  | skip j cold step ih => exact .skip j cold ih
  | step e step ih => exact .step e ih

theorem same (compare : DecidableLE ℝ) :
    let out := NativeSoftBodyReplayAgenda.run q p D cfg routing compare
    let reference := NativePreparedQuotedAgenda.run q p D cfg routing compare
    out.opened=reference.opened ∧ out.book=reference.book := by
  let out := NativeSoftBodyReplayAgenda.run q p D cfg routing compare
  let ref := NativePreparedQuotedAgenda.run q p D cfg routing compare
  apply unique (NativePreparedQuotedAgenda.spec q p D cfg routing) (L).seeds _ _ (converted q p D cfg routing out.trace) reference.trace rfl rfl
  · intro e
    change GraphForest.rootEnabled (L).seeds e.before e.job.root.val=true
    simpa only [e.job.named] using e.active
  · exact entry q p D cfg routing

end UndirectedSSSP.NativeSoftBodyReplayProjection
