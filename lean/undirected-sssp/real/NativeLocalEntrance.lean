import NativeLocalPivots
import NativeWideForest
import NativeLocalBase

/-! A staged ordinary entrance graph from a connected numbered local
atom. The original shortest-word interface receives its pivots, owner
forest, macro tests, shell mesh and ordinary block MSF from the atom.
One such graph can serve every later choice of starting vertex. -/
noncomputable section
namespace UndirectedSSSP.NativeLocalEntrance

open scoped NNReal
open OriginalSSSP (Edges)
open TruncatedPrim (Connected)
open LocalArms (Forest)
open LocalCopies (Mesh Copy)
open NativeWideBlocks (position index)
open Bottleneck (Path)
variable {n m : Nat} (es : Edges n m) (conn : Connected (OriginalLocal.tagged es)) (s : Fin n)

def keep := MSTTreeBuilder.flagIds m (NativeTwoPass.run (OriginalLocal.tagged es) conn).kept

theorem keep_exact : (keep es conn).get=OriginalLocal.active es := by
  funext i
  apply Bool.eq_iff_iff.mpr
  rw [show (keep es conn).get i=true ↔ _ from MSTTreeBuilder.flagged _ _]
  rw [NativeTwoPass.correct]
  simp only [OriginalLocal.active,decide_eq_true_eq]
  constructor
  · intro selected
    exact List.mem_map.mpr ⟨_,selected,rfl⟩
  · rintro member
    obtain ⟨e,selected,eq⟩ := List.mem_map.mp member
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp (Kruskal.forest_in_input _ selected)
    change j=i at eq
    exact eq ▸ selected

def ownerTree := OwnerForest.build es (keep es conn).get (NativeLocalPivots.bits es conn s).get

theorem owner_exact : ownerTree es conn s=OriginalLocal.forest es (NativeLocalPivots.bits es conn s).get := by
  unfold ownerTree OriginalLocal.forest
  rw [keep_exact]

def macroTable := Vector.ofFn (LocalAdmission.macroRow es (ownerTree es conn s))

theorem macro_read : (macroTable es conn s).get=LocalAdmission.macroRow es (ownerTree es conn s) := by
  funext i
  exact Vector.getElem_ofFn i.isLt

def mesh := NativeGrid.mesh es (LocalAdmission.radii es (ownerTree es conn s)) (macroTable es conn s).get
  (OriginalLocal.exponent (LocalArms.height es (ownerTree es conn s))) (Nat.succ_pos _)

theorem mesh_exact : mesh es conn s=OriginalLocal.graph es (NativeLocalPivots.bits es conn s).get := by
  unfold mesh OriginalLocal.graph
  rw [macro_read]
  exact congrArg (fun f : Forest es => NativeGrid.mesh es (LocalAdmission.radii es f) (LocalAdmission.macroRow es f)
    (OriginalLocal.exponent (LocalArms.height es f)) (Nat.succ_pos _)) (owner_exact es conn s)

theorem names : LocalPlacement.NamesNear es (mesh es conn s) (macroTable es conn s).get :=
  @NativeGrid.names _ _ es _ _ _ (Nat.succ_pos _)

theorem factor : 1<(mesh es conn s).factor :=
  one_lt_pow₀ (by norm_num : (1:ℝ)<2) (Nat.succ_ne_zero _)

theorem lifted (large : 2≤n) {N : Nat} (w : OriginalLocal.Word es N)
    (shortest : ∀a,PathBound.Weighted (LocalArms.physical es) (w.sites 0) (w.sites (Fin.last N)) a → OriginalLocal.cost w≤a) :
    ∃ c,c.site=w.sites (Fin.last N) ∧ LocalCopies.legal (mesh es conn s) c ∧
      LocalWords.Lift es (mesh es conn s) (macroTable es conn s).get
        (LocalCopies.native (w.sites 0) .inward) c (List.ofFn w.ids) := by
  rw [mesh_exact,macro_read,owner_exact]
  exact OriginalLocal.named_shortest _ large w shortest

def blockRows := NativeWideForest.graph es (mesh es conn s) (macroTable es conn s).get
def selected := NativeTwoPass.selected (blockRows es conn s)

def Ordinary (allow : ℝ≥0 → Prop) (x y : Fin (4*n)) : Prop :=
  ∃ i∈selected es conn s,LocalArms.Uses (blockRows es conn s) x i y ∧ allow ((blockRows es conn s).get i).weight

theorem blocks (admit : ℝ≥0 → Bool) (down : ∀ {a b},a≤b → admit b=true → admit a=true) (x y : Copy n) :
    position es (mesh es conn s) (macroTable es conn s).get (fun a => admit (NativeWideBlocks.price es a)) x =
      position es (mesh es conn s) (macroTable es conn s).get (fun a => admit (NativeWideBlocks.price es a)) y ↔
    Path (Ordinary es conn s (fun w => admit w=true)) (index x) (index y) := by
  rw [NativeWideForest.classes es _ _ (names es conn s) (factor es conn s) admit down]
  unfold Ordinary selected
  rw [NativeTwoPass.same_handles]
  rfl

theorem sparse : (selected es conn s).length≤4*n := NativeLocalBase.size _

theorem block_work : NativeTwoPass.measured (blockRows es conn s) ≤
    1200*(8*m+4*n+(4*n+3)*Accounting.bits (NativeTwoPass.budget (4*n+1))) := by
  apply (NativeTwoPass.measured_le _).trans
  have small := NativeWideForest.graph_size es (mesh es conn s) (macroTable es conn s).get
  omega

end UndirectedSSSP.NativeLocalEntrance
