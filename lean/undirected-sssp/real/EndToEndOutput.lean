import ExecutableFrontend
import TightTreeRecovery

/-! Restore the labels from a dense, source-only quotient and recover the
parent edges in the original input. The dense solver supplies attained distances. -/

namespace UndirectedSSSP.EndToEndOutput

open ExecutableFrontend (Dense InputEdges SourceMask fixedPoints)
open Hardening (Length)
open OriginalOutput

variable {n m : Nat} {D : Type*} [Length D] [DecidableEq D]
variable {edges : InputEdges n m D} {s : Fin n}

abbrev CompactVertex (mask : SourceMask edges s) := Fin (fixedPoints mask.projection).length

/-- The compact graph consists entirely of vertices reachable from its source. -/
def CompactLabels (mask : SourceMask edges s)
    (labels : Vector (Option D) (fixedPoints mask.projection).length) : Prop :=
  ∀ v, ∃ d, labels.get v = some d ∧ IsDistance mask.compact (mask.addresses.owner s) v d

/-- Each original vertex needs one bitmap read and, when active, one indexed
read from the compact labels. Reuse the address map from quotient construction. -/
def liftWith (mask : SourceMask edges s) (addresses : Dense mask.projection)
    (labels : Vector (Option D) (fixedPoints mask.projection).length) : Vector (Option D) n :=
  Vector.ofFn fun v => if mask.active v then labels.get (addresses.owner v) else none

def lift (mask : SourceMask edges s)
    (labels : Vector (Option D) (fixedPoints mask.projection).length) : Vector (Option D) n :=
  liftWith mask mask.addresses labels

theorem lift_get (mask : SourceMask edges s)
    (labels : Vector (Option D) (fixedPoints mask.projection).length) (v : Fin n) :
    (lift mask labels).get v = if mask.active v then labels.get (mask.addresses.owner v) else none :=
  Vector.getElem_ofFn v.isLt

theorem lift_correct (mask : SourceMask edges s)
    {labels : Vector (Option D) (fixedPoints mask.projection).length}
    (correct : CompactLabels mask labels)
    (antisymm : ∀ {a b : D}, a ≤ b → b ≤ a → a = b) :
    TightTreeRecovery.LabelsCorrect edges s (lift mask labels) := by
  constructor
  · intro v d got
    rw [lift_get] at got
    split at got
    · rename_i active
      obtain ⟨a,ha,distance⟩ := correct (mask.addresses.owner v)
      rw [ha] at got
      exact (mask.exact v active d antisymm).1 (Option.some.inj got ▸ distance)
    · simp at got
  · intro v d walk
    have active : mask.active v := (mask.correct v).2 ⟨d,walk⟩
    obtain ⟨a,ha,_⟩ := correct (mask.addresses.owner v)
    exact ⟨a,by rw [lift_get,ite_eq_left active,ha]⟩

/-- Finish using the dense address map retained by the quotient constructor. -/
def finishWith (mask : SourceMask edges s) (addresses : Dense mask.projection)
    (labels : Vector (Option D) (fixedPoints mask.projection).length) : OutputChecker.Arrays n m D :=
  TightTreeRecovery.finish edges s (liftWith mask addresses labels)

/-- Finish the computation on the original edge vector and edge IDs. -/
def finish (mask : SourceMask edges s)
    (labels : Vector (Option D) (fixedPoints mask.projection).length) : OutputChecker.Arrays n m D :=
  finishWith mask mask.addresses labels

theorem finish_checked [DecidableRel (fun (a b : D) => a ≤ b)]
    (mask : SourceMask edges s) {labels : Vector (Option D) (fixedPoints mask.projection).length}
    (correct : CompactLabels mask labels)
    (antisymm : ∀ {a b : D}, a ≤ b → b ≤ a → a = b) :
    OutputChecker.check (finish mask labels) s = true :=
  TightTreeRecovery.finish_checked (lift_correct mask correct antisymm) antisymm

theorem finishWith_checked [DecidableRel (fun (a b : D) => a ≤ b)]
    (mask : SourceMask edges s) (addresses : Dense mask.projection)
    (addressEq : addresses = mask.addresses)
    {labels : Vector (Option D) (fixedPoints mask.projection).length}
    (correct : CompactLabels mask labels)
    (antisymm : ∀ {a b : D}, a ≤ b → b ≤ a → a = b) :
    OutputChecker.check (finishWith mask addresses labels) s = true := by
  subst addresses
  exact finish_checked mask correct antisymm

/-- Given exact labels returned by the solver, this starts from the actual
source bitmap of the original input and ends with a checked original-edge tree. -/
theorem input_checked [DecidableRel (fun (a b : D) => a ≤ b)]
    (edges : InputEdges n m D) (s : Fin n)
    {labels : Vector (Option D) (fixedPoints (ExecutableFrontend.sourceMask edges s).projection).length}
    (correct : CompactLabels (ExecutableFrontend.sourceMask edges s) labels)
    (antisymm : ∀ {a b : D}, a ≤ b → b ≤ a → a = b) :
    OutputChecker.check (finish (ExecutableFrontend.sourceMask edges s) labels) s = true :=
  finish_checked _ correct antisymm

/-- Recover the compact label contract from any certified compact solver output. -/
theorem compactLabels_of_valid (mask : SourceMask edges s)
    {labels : Vector (Option D) (fixedPoints mask.projection).length}
    {o : Output (CompactVertex mask) D (Fin m)}
    (labels_eq : o.label = labels.get) (valid : Valid mask.compact (mask.addresses.owner s) o) :
    CompactLabels mask labels := by
  intro v
  obtain ⟨d,walk⟩ := mask.compact_connected v
  obtain ⟨a,ha,_⟩ := valid.bound_every_walk walk
  exact ⟨a,by simpa only [labels_eq] using ha,valid.exact ha⟩

/-- The numerical solver can index a packed edge table while the lift uses the
same distances on the quotient with original edge IDs. -/
theorem compactLabels_of_packed (mask : SourceMask edges s)
    (packed : ExecutableFrontend.Packed mask.compact)
    {labels : Vector (Option D) (fixedPoints mask.projection).length}
    (exactLabels : ∀ v, ∃ d, labels.get v = some d ∧
      IsDistance packed.graph (mask.addresses.owner s) v d) :
    CompactLabels mask labels := by
  intro v
  obtain ⟨d,atV,distance⟩ := exactLabels v
  exact ⟨d,atV,(packed.distance_exact _ _ _).1 distance⟩

/-- When every compact vertex equals the compact source, the initial label zero
is already complete. This branch needs no positive-edge solver. -/
def singletonLabelsWith (mask : SourceMask edges s) (addresses : Dense mask.projection) :
    Vector (Option D) (fixedPoints mask.projection).length :=
  (Vector.replicate addresses.size (some 0)).cast addresses.size_eq

def singletonLabels (mask : SourceMask edges s) :
    Vector (Option D) (fixedPoints mask.projection).length :=
  singletonLabelsWith mask mask.addresses

/-- Share the representative table between initialization and lifting. -/
def finishSingleton (mask : SourceMask edges s) : OutputChecker.Arrays n m D :=
  let addresses := mask.addresses
  finishWith mask addresses (singletonLabelsWith mask addresses)

theorem singletonLabels_correct (mask : SourceMask edges s)
    (singleton : (fixedPoints mask.projection).length = 1) :
    CompactLabels mask (singletonLabels mask) := by
  intro v
  have source : v = mask.addresses.owner s := by
    apply Fin.ext
    have vLt := v.isLt
    have sLt := (mask.addresses.owner s).isLt
    omega
  subst v
  exact ⟨0,by simp [singletonLabels,singletonLabelsWith,Vector.get],.nil,fun w _ => Length.nonneg w⟩

theorem singleton_checked [DecidableRel (fun (a b : D) => a ≤ b)]
    (mask : SourceMask edges s) (singleton : (fixedPoints mask.projection).length = 1)
    (antisymm : ∀ {a b : D}, a ≤ b → b ≤ a → a = b) :
    OutputChecker.check (finishSingleton mask) s = true :=
  finish_checked mask (singletonLabels_correct mask singleton) antisymm

omit [DecidableEq D] in
private theorem walk_zero (mask : SourceMask edges s)
    (all_zero : ∀ {id x y w}, Incident (ExecutableFrontend.inputGraph edges) id x w y →
      mask.active x → w = 0) {v d}
    (walk : OriginalWalk (ExecutableFrontend.inputGraph edges) s v d) : d = 0 := by
  induction walk with
  | nil => rfl
  | snoc prev e _ ih =>
    rw [ih,all_zero e ((mask.correct _).2 ⟨_,prev⟩),Length.add_zero]

/-- A source component with only zero-weight edges contracts to one vertex,
even if other components contain positive edges. -/
theorem singleton_of_zero_component (mask : SourceMask edges s)
    (bothZero : ∀ a b : D, a+b=0 → a=0 ∧ b=0)
    (all_zero : ∀ {id x y w}, Incident (ExecutableFrontend.inputGraph edges) id x w y →
      mask.active x → w = 0) : (fixedPoints mask.projection).length = 1 := by
  have eqSource (v : CompactVertex mask) : v = mask.addresses.owner s := by
    have on := mask.back_active v
    obtain ⟨d,walk⟩ := (mask.correct (mask.addresses.back v)).1 on
    have zero := walk_zero mask all_zero walk
    have eq := (ExecutableFrontend.zeroRepresentative_iff bothZero edges s _).2 (zero ▸ walk)
    rw [← mask.addresses.right v, mask.addresses.owner_iff]
    simp only [SourceMask.projection,ite_eq_left on,ite_eq_left mask.source_active]
    exact eq.symm
  have pos := (mask.addresses.owner s).isLt
  by_contra unequal
  have large : 1 < (fixedPoints mask.projection).length := by omega
  have different : (⟨1,large⟩ : CompactVertex mask) ≠ ⟨0,by omega⟩ := by
    intro eq
    have values := congrArg Fin.val eq
    contradiction
  exact different ((eqSource _).trans (eqSource _).symm)

theorem zero_component_checked [DecidableRel (fun (a b : D) => a ≤ b)]
    (edges : InputEdges n m D) (s : Fin n)
    (bothZero : ∀ a b : D, a+b=0 → a=0 ∧ b=0)
    (all_zero : ∀ {id x y w}, Incident (ExecutableFrontend.inputGraph edges) id x w y →
      (ExecutableFrontend.sourceMask edges s).active x → w = 0)
    (antisymm : ∀ {a b : D}, a ≤ b → b ≤ a → a = b) :
    let mask := ExecutableFrontend.sourceMask edges s
    OutputChecker.check (finishSingleton mask) s = true :=
  singleton_checked _ (singleton_of_zero_component _ bothZero all_zero) antisymm

/-- The lift visits every original address once. Together with original-edge
discovery this charges at most `6*m+4*n+1`, given the native rows, dense maps,
and compact labels. The charge includes the two output vector passes. -/
theorem finishWith_charge (mask : SourceMask edges s) (addresses : Dense mask.projection)
    (labels : Vector (Option D) (fixedPoints mask.projection).length) :
    let rows := (OriginalRows.build edges).get
    let r := TightTreeRecovery.treeRun edges rows s (liftWith mask addresses labels)
    n + (r.pops + TightTreeRecovery.nativeTests rows r + r.scans + r.records.length + 2*n)
      ≤ 6*m+4*n+1 := by
  intro rows r
  have bound := TightTreeRecovery.finish_recovery_charge edges s (liftWith mask addresses labels)
  change r.pops + TightTreeRecovery.nativeTests rows r + r.scans + r.records.length + 2*n
    ≤ 6*m+3*n+1 at bound
  omega

theorem finish_charge (mask : SourceMask edges s)
    (labels : Vector (Option D) (fixedPoints mask.projection).length) :
    let rows := (OriginalRows.build edges).get
    let r := TightTreeRecovery.treeRun edges rows s (lift mask labels)
    n + (r.pops + TightTreeRecovery.nativeTests rows r + r.scans + r.records.length + 2*n)
      ≤ 6*m+4*n+1 :=
  finishWith_charge mask mask.addresses labels

end UndirectedSSSP.EndToEndOutput
