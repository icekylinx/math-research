import NativeLocalModes
import NativeLocalStateBank

/-! The inner two-log compiler on a connected, numbered planning graph
with arbitrary positive distortion. The actual owner, macro, shell and
copy arrays are built once. In its large branch all protected numbered
subwords enter through their native inlet. -/
noncomputable section
namespace UndirectedSSSP.NativeDistortedBank
open scoped NNReal
open OriginalSSSP (Edges)
open LocalArms (Uses)
open LocalCopies (Mesh native legal)
open LocalWords (Emits Protected)
open TruncatedPrim (Connected)
open Accounting (bits)
variable {n m : Nat} (es : Edges n m) (conn : Connected (OriginalLocal.tagged es)) (s : Fin n)

def input (j : Nat) : NativeNearComponents.Input n m :=
  let p := NativeLocalFastStage.physical es conn s
  ⟨es,p.radius,p.macros,NativeLocalFastStage.exponent n+j⟩

theorem exponent_pos (j : Nat) : 0<(input es conn s j).exponent :=
  Nat.add_pos_left (Nat.succ_pos _) _

abbrev grid (j : Nat) := NativeLocalStateBank.mesh (input es conn s j) (exponent_pos es conn s j)
def rows (j : Nat) := NativeLocalStateBank.bank (input es conn s j) (exponent_pos es conn s j)

theorem size (j : Nat) : (rows es conn s j).length≤8*m+4*n := NativeLocalStateBank.size ..

theorem work (j : Nat) : NativeLocalStateBank.shellWork (input es conn s j)≤8*m+10*n+4*n*(3+4*bits (bits (n+2))+j) := by
  apply (NativeLocalStateBank.shell_work _).trans
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add_right (NativeLocalFastStage.exponent_le n) j)) _

theorem numbered (C : ℝ≥0) (j : Nat) (covers : (C:ℝ)≤2^j) (large : 2^(16*(j+5))<n)
    (v : Nat → Fin n) (id : Nat → Fin m) (N : Nat) (used : ∀ i<N,Uses es (v i) (id i) (v (i+1)))
    (selected : Protected es v id N C) : Emits es (grid es conn s j) (input es conn s j).macros.get v id 0 N := by
  let f := NativeLocalArmBounds.forest es conn s
  let g := grid es conn s j
  have minimal : LocalAdmission.RootMinimal es f := by
    change LocalAdmission.RootMinimal es (NativeLocalEntrance.ownerTree es conn s)
    rw [NativeLocalEntrance.owner_exact]
    exact OwnerForest.minimal (OriginalLocal.covered es) _
  have rr : g.radius=fun x => (LocalAdmission.radii es f x:ℝ) := by
    change (fun x => ((NativeLocalFastStage.physical es conn s).radius.get x:ℝ))=_
    rw [NativeLocalFastStage.radius]
  have cap : 4*(C:ℝ)*((n-1:Nat):ℝ)≤(n:ℝ)^3 :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left covers (by norm_num)) (by positivity)).trans (NativeLocalModes.ordinary_scale large)
  have width : 8*(C:ℝ)*(LocalArms.height es f:ℝ)≤g.factor := by
    rw [NativeLocalStateBank.scale]
    change 8*(C:ℝ)*(LocalArms.height es f:ℝ)≤(2:ℝ)^(NativeLocalFastStage.exponent n+j)
    rw [pow_add]
    calc
      _ = (8*(LocalArms.height es f:ℝ))*C := by ring
      _ ≤ _ := mul_le_mul (NativeLocalFastStage.width es conn s) covers (by positivity) (by positivity)
  exact NativeFlexibleEntrance.protected_lift minimal (NativeLocalModes.nontiny large).2
    (@NativeLocalStateBank.names n m (input es conn s j) (exponent_pos es conn s j)) rr (NativeLocalFastStage.mask es conn s) C.property cap width v id N used selected

theorem actual (C : ℝ≥0) (large : 2^(16*((NativeDistortionScale.cover C).rank+5))<n)
    (v : Nat → Fin n) (id : Nat → Fin m) (N : Nat) (used : ∀ i<N,Uses es (v i) (id i) (v (i+1)))
    (protectedWord : Protected es v id N C) :
    let j := (NativeDistortionScale.cover C).rank
    Emits es (grid es conn s j) (input es conn s j).macros.get v id 0 N := by
  obtain ⟨paid,price,_⟩ := NativeDistortionScale.spec C
  exact numbered es conn s C _ (by exact_mod_cast paid.trans_eq price) large v id N used protectedWord

end UndirectedSSSP.NativeDistortedBank
