import NativePlanningWords

/-! The local recursion receives the numbered positive quotient of the
actual short-center graph. Its distortion and every surviving occurrence
follow from the selected original edge or host hook. -/
noncomputable section
namespace UndirectedSSSP.NativeCenterProtection
open scoped NNReal
open NativeLocalCenters (number center stub Occurrence Defining distortion)
open NativeCenterWords (rowId)
open NativeRoles (Address)
open NativeAtomPorts (Atom)
open NativeSelectedPaths (graph)
open OriginalOutput (IsDistance)
open LocalWords (Protected)
open LocalArms (Uses)
variable {n m k q : Nat} {s : Fin n} {es : OriginalMarks.Original n m}
  {base : OriginalMarks.Prepared es s k} {g : HardeningPipeline.Geometry es base}
  {ports : Fin q → Address n} {K factor : ℝ≥0}

theorem support_pos (ε : ℝ) (dist : Fin n → ℝ≥0) (pos : ∀ i,0<(es i).cost)
    {e : NativeDemandWords.Request es} (sel : NativeDemandWords.Selected g dist factor e) :
    0<NativeDemandWords.support g ε factor e := by
  cases e with
  | original _ op =>
    have w : 0<NativeRoleWords.weight es op := by
      simpa [NativeRoleWords.weight,HardeningPipeline.edges_get] using pos op.id
    rw [NativeDemandWords.support,NativeDelays.operation,NativeDelays.row_support]
    exact lt_of_lt_of_le w ((le_add_of_nonneg_left zero_le).trans (le_add_of_nonneg_right zero_le))
  | host hook =>
    change 0<((NativeRoles.table g).get hook.guest).radius+((NativeRoles.table g).get hook.guest).radius
    rw [NativeRoles.table_read]
    exact sel.2.1.trans_le (le_add_of_nonneg_right zero_le)

variable (p : OriginalMarks.Prepared es s k) (pos : ∀ i,0<(es i).cost) (hk : 0<k)
  (d : Nat) (hd : 0<d) (G A M : ℝ≥0) (H : ℝ) (scale : ℝ≥0 → ℝ≥0)
set_option quotPrecheck false
variable (one : 1≤K) (ε cap : ℝ≥0) (a : Atom (HardeningPipeline.geometry p pos hk d hd G A M scale) ports K factor)
local notation "S" => a.shortRows ε cap
local notation "P" => a.plan one ε cap
local notation "E" => NativeLocalCenters.edges (ε/5) P
local notation "Q" => NativeCenterMask.mask one ε cap a
variable (dist : Fin n → ℝ≥0) (large : 1≤H) (ratio : ∀ w,(scale w:ℝ)=(w:ℝ)/(2*H))
  (params : (NativeGrouping.hardeningInput (HardeningPipeline.edges es) ((HardeningPipeline.geometry p pos hk d hd G A M scale)).stage.old.label k d hd G A M H).Constants)
  (metric : ∀x, IsDistance (graph es) s x (dist x))
variable (v : Nat → Fin q) (ord : Nat → Fin (a.shortRows ε cap).length) (N : Nat)
  (occurs : ∀ i<N,(a.shortRows ε cap)[ord i].fromPort=v i ∧ (a.shortRows ε cap)[ord i].toPort=v (i+1) ∧ NativeDemandWords.Selected (HardeningPipeline.geometry p pos hk d hd G A M scale) dist factor (a.shortRows ε cap)[ord i].demand)
include p pos hk d hd G A M H scale one ε cap a dist large ratio params metric v ord N occurs
local notation "X" => (fun i => number (center (v i)))
local notation "I" => (fun i => rowId one (ε:ℝ) (S) a.stubs (ord i))

theorem original :
    (∀i<N,Uses (E) (X i) (I i) (X (i+1))) ∧ Protected (E) X I N (distortion d K) := by
  unfold Atom.plan
  constructor
  · intro i within
    obtain ⟨tail,head,_⟩ := occurs i within
    simpa only [tail,head] using NativeCenterWords.numbered_incidence one (ε:ℝ) (ε/5) (S) a.stubs (ord i)
  · intro start len within c path
    obtain ⟨_,_,⟨trace⟩,total⟩ := NativeCenterWords.segment one (ε:ℝ) factor (ε/5) (S) a.stubs dist v ord N occurs start len within
    rw [total]
    exact NativeLocalCenters.quasigeodesic p pos hk d hd G A M H scale large ratio params dist metric (ε:ℝ) factor (ε/5) (P) trace path

theorem actual (rate : 0<ε) (nonnil : 0<N) :
    ∃ present : ∀i<N,((NativePositivePlanning.inverse (Q)).get (I i)).isSome,
      let key := NativePlanningWords.reread (Q) I N nonnil present
      (∀i<N,(Q).pack.originalId (key i)=I i ∧ Uses (NativePositivePlanning.edges (Q))
        (NativePositivePlanning.site (Q) (X i)) (key i) (NativePositivePlanning.site (Q) (X (i+1)))) ∧
      Protected (NativePositivePlanning.edges (Q)) (NativePositivePlanning.site (Q) ∘ X) key N (distortion d K) := by
  obtain ⟨rows,bound⟩ := original p pos hk d hd G A M H scale one ε cap a dist large ratio params metric v ord N occurs
  have on : (Q).active (X 0) := by
    change (NativeCenterMask.bitmap ε cap a).get (number (center (v 0)))=true
    rw [NativeCenterMask.bit]
    apply (NativeCenterWords.activeMask_exact (S) (v 0)).mpr
    exact ⟨(S)[ord 0],List.get_mem _ _,.inl (occurs 0 nonnil).1.symm⟩
  apply NativePlanningWords.projected (Q) X I N on nonnil rows _ bound
  intro i hi
  change 0<((NativeLocalCenters.edges (ε/5) (NativeCenterWords.plan one (ε:ℝ) (S) a.stubs)).get (I i)).weight
  rw [NativeCenterWords.get_row]
  exact mul_pos (div_pos rate (by norm_num)) (support_pos (ε:ℝ) dist pos (occurs i hi).2.2)

end UndirectedSSSP.NativeCenterProtection
