import NativePreplacementClocks
import NativeGraftNormalizedSource
import NativeMemoryInstalledRoutes

/-! All source-owned normalized hosts share the original physical copy
preorder and route cache. Summing a fixed number of front/rear streams
at every such host charges each owned source reserve once. -/
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 2400000
namespace UndirectedSSSP.NativePlateauPlacement
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeGraftedClocks (Forest)
open NativeGraftedNames (Directory)
open NativeMemoryGraft (Fees)
open NativeGraftInnerSources (Shape)
open NativeCertificateRestrictions (Node)
open NativePreplacementClocks (Host hosts ratio weight)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s} {q : mask.Quotient}
  {limit : Nat} {ε : ℝ≥0}
local notation "bank" => NativeGraftPhysicalRouter.canonical q limit ε
variable {f : Forest (NativeGraftPhysicalRouter.canonical q limit ε)} {d : Directory _ f} {fees : Fees q ε}
  (out : NativeMemoryGraft.Output f d fees) (eps : 0<ε)
local notation "D" => out.forest eps
local notation "H" => NativeMemoryJobs.Handle q D
local notation "state" => NativeGraftCombinedRoster.state bank
local notation "roots" => NativeMergeHierarchy.forest state
variable (C : Nat) (cp : 0<C) (k : Nat)
  (keep : (t : Shape q)→Host t→Fin k→NativeMemoryJobs.Handle q (out.forest eps)→Bool)

/-- These are fees of the installed original-edge paths on the selected
physical copies. Every group may select a different subsequence. -/
def charge (t : Shape q) (h : Host t) : ℝ :=
  ((List.finRange k).map fun j => NativeMemoryInstalledRoutes.bill (q:=q) (limit:=limit) (ε:=ε) (f:=f) (d:=d) (fees:=fees) out eps
    (NativeMemoryCertificateGroups.group (q:=q) (b:=NativeGraftPhysicalRouter.canonical q limit ε) (f:=f) (d:=d) (fees:=fees) out eps t h.source (keep t h j))/h.level.now.tape.unit).sum

def atRoot (t : Shape q) : ℝ :=
  ((hosts C cp t).map (charge out eps k keep t)).sum

private theorem scaled {A : Type} (xs : List A) (read support : A→ℝ) (factor : ℝ)
    (each : ∀x∈xs,read x≤factor*support x) :
    (xs.map read).sum≤factor*(xs.map support).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,mul_add]
    exact add_le_add (each _ List.mem_cons_self) (ih fun a h => each a (List.mem_cons_of_mem _ h))

theorem one (t : Shape q) (r : Fin (NativeGraftCombinedNames.Count q)) (stored : (state).trees.get r=some t)
    (h : Host t) (selected : h∈hosts C cp t) :
    charge out eps k keep t h≤(2*(k:ℝ))*ratio h := by
  let ordered := NativeGraftSourceHierarchy.actual bank eps stored
  have pos := NativePreplacementClocks.positive C cp t ordered h selected
  have term (j : Fin k) : NativeMemoryInstalledRoutes.bill (q:=q) (limit:=limit) (ε:=ε) (f:=f) (d:=d) (fees:=fees) out eps
      (NativeMemoryCertificateGroups.group (q:=q) (b:=NativeGraftPhysicalRouter.canonical q limit ε) (f:=f) (d:=d) (fees:=fees) out eps t h.source (keep t h j))/h.level.now.tape.unit≤
        2*ratio h := by
    have price := NativeMemoryInstalledRoutes.budget out eps r t stored h.source (keep t h j)
    simpa only [ratio,weight,mul_div_assoc] using div_le_div_of_nonneg_right price pos.le
  have total (xs : List (Fin k)) : (xs.map (fun j => NativeMemoryInstalledRoutes.bill (q:=q) (limit:=limit) (ε:=ε) (f:=f) (d:=d) (fees:=fees) out eps
      (NativeMemoryCertificateGroups.group (q:=q) (b:=NativeGraftPhysicalRouter.canonical q limit ε) (f:=f) (d:=d) (fees:=fees) out eps t h.source (keep t h j))/h.level.now.tape.unit)).sum≤
      (xs.length:ℝ)*(2*ratio h) := by
    induction xs with
    | nil => simp
    | cons j js ih =>
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
      linarith only [term j,ih]
  simpa only [charge,List.length_finRange,mul_assoc,mul_left_comm,mul_comm] using total (List.finRange k)

theorem bounded (t : Shape q) (r : Fin (NativeGraftCombinedNames.Count q)) (stored : (state).trees.get r=some t) :
    atRoot out eps C cp k keep t≤(2*(k:ℝ))*NativeGraftNormalizedSource.bill C cp t := by
  have cheaper := scaled (hosts C cp t) (charge out eps k keep t) ratio (2*(k:ℝ))
    (one out eps C cp k keep t r stored)
  have free (e) (inside : e∈t.links) (height : e.height≤0) : (e.id:ℝ)=0 := by
    obtain ⟨nonneg,cost⟩ := NativeGraftCombinedMetric.priced bank eps stored inside
    rw [le_antisymm height nonneg,mul_zero] at cost
    exact le_antisymm cost e.id.coe_nonneg
  exact cheaper.trans (mul_le_mul_of_nonneg_left
    (NativePreplacementClocks.budget C cp t (NativeGraftSourceHierarchy.actual bank eps stored) free) (by positivity))

theorem aggregate : ((roots).map (atRoot out eps C cp k keep)).sum≤
    (2*(k:ℝ))*((3+4*(C:ℝ)*(1+335/(ε:ℝ)))*(129*q.addresses.size:Nat)) := by
  have all := scaled (roots) (atRoot out eps C cp k keep) (NativeGraftNormalizedSource.bill C cp) (2*(k:ℝ)) (by
    intro t seen
    obtain ⟨r,stored⟩ := (NativeMergeHierarchy.mem_forest _ _).mp seen
    exact bounded out eps C cp k keep t r stored)
  exact all.trans (mul_le_mul_of_nonneg_left (NativeGraftNormalizedSource.aggregate bank C cp eps) (by positivity))

end UndirectedSSSP.NativePlateauPlacement
