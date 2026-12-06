import NativeLocalFastOwners
import NativeFlexibleEntrance
import NativeLocalMacroIndex

/-! Physical owner records, compressed macro queries, and the uniform local
shell exponent. The owner partition and arm prices used in the graph come
from the marked two-pass quotient and an undo traversal on original IDs. -/
noncomputable section
namespace UndirectedSSSP.NativeLocalFastStage

open scoped NNReal
open OriginalSSSP (Edges)
open TruncatedPrim (Connected)
open NativeMergeHierarchy (Link)
open LocalArms (Uses)
open LocalCopies (Mesh legal native)
open LocalWords (Lift)
open NativeLocalArmBounds (forest)
open Accounting (bits)
variable {n m : Nat}

def crossings (es : Edges n m) (keep : Vector Bool m) (host : Fin n → Fin n) : List (Link n (Fin m) ℝ) :=
  (List.finRange m).filterMap (fun i =>
    if keep.get i then
      let e := es.get i
      let a := host e.left
      let b := host e.right
      if a≠b then some ⟨a,b,i,(NativeLocalMacroIndex.cubed n e.weight).1⟩ else none
    else none)

def ordered (xs : List (Link n (Fin m) ℝ)) :=
  SSSP.OrderedGrouping.Costs.sort (fun x y : Link n (Fin m) ℝ => decide (x.height≤y.height)) xs

def checked (es : Edges n m) (host : Fin n → Fin n) (xs : List (Link n (Fin m) ℝ)) : Vector Bool m :=
  let index := NativePivotRMQ.prepare (NativeMergeHierarchy.build (ordered xs).1)
  es.map (fun row => !NativePivotRMQ.test index (fun a => decide (a<(row.weight:ℝ)))
    (host row.left) (host row.right))

structure Data (n m : Nat) where
  radius : Vector ℝ≥0 n
  macros : Vector Bool m

variable (es : Edges n m) (conn : Connected (OriginalLocal.tagged es)) (s : Fin n)

def physical : Data n m :=
  let r := NativeLocalFastOwners.records es conn s
  let hosts := fun x => (r.get x).item.host
  let keep := NativeLocalEntrance.keep es conn
  ⟨r.map (·.radius),checked es hosts (crossings es keep hosts)⟩

theorem radius : (physical es conn s).radius.get=LocalAdmission.radii es (forest es conn s) := by
  funext x
  exact (Vector.getElem_map _ x.isLt).trans (NativeLocalFastOwners.radius es conn s x)

theorem rows_eq : crossings es (NativeLocalEntrance.keep es conn)
    (fun x => ((NativeLocalFastOwners.records es conn s).get x).item.host)=NativeLocalMacroIndex.input es conn s := by
  rw [funext (NativeLocalFastOwners.owner es conn s)]
  rfl

theorem order_work : (ordered (crossings es (NativeLocalEntrance.keep es conn)
    (fun x => ((NativeLocalFastOwners.records es conn s).get x).item.host))).2≤3*n := by
  rw [rows_eq]
  exact NativeLocalMacroIndex.sort_work es conn s

theorem mask : (physical es conn s).macros.get=LocalAdmission.macroRow es (forest es conn s) := by
  change (checked es (fun x => ((NativeLocalFastOwners.records es conn s).get x).item.host)
    (crossings es (NativeLocalEntrance.keep es conn) (fun x => ((NativeLocalFastOwners.records es conn s).get x).item.host))).get=_
  rw [rows_eq,funext (NativeLocalFastOwners.owner es conn s)]
  exact funext (NativeLocalMacroIndex.correct es conn s)

def exponent (n : Nat) := OriginalLocal.exponent (NativeLocalPivots.limit n)

theorem exponent_le (n : Nat) : exponent n≤3+4*bits (bits (n+2)) := by
  let k := bits (n+2)
  have big : k<2^bits k := Nat.lt_log2_self
  have room : 8*k^4≤2^(3+4*bits k) := by
    rw [Nat.pow_add,Nat.mul_comm 4, Nat.pow_mul]
    exact Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left big.le _)
  change (8*k^4-1).log2+1≤3+4*bits k
  by_cases zero : 8*k^4-1=0
  · simp only [zero,Nat.log2_zero]; omega
  · have lt : 8*k^4-1<2^(3+4*bits k) := by
      have pos := Nat.pow_pos (n:=3+4*bits k) (by decide : 0<2)
      omega
    have h := (Nat.log2_lt zero).mpr lt
    omega

theorem width : 8*(LocalArms.height es (forest es conn s):ℝ)≤(2:ℝ)^exponent n := by
  have cap : (LocalArms.height es (forest es conn s):ℝ)≤(NativeLocalPivots.limit n:ℝ) :=
    by exact_mod_cast NativeLocalArmBounds.height es conn s
  exact (mul_le_mul_of_nonneg_left cap (by norm_num : (0:ℝ)≤8)).trans (OriginalLocal.span _)

/-- All numbered optimal words may enter the same preprocessed graph at
any of its physical sites. The shell constructor can choose its own
component keys, origins and level table. -/
theorem entrance (g : Mesh n) (names : LocalPlacement.NamesNear es g (physical es conn s).macros.get)
    (realized : g.radius=fun x => ((physical es conn s).radius.get x:ℝ))
    (factor : g.factor=(2:ℝ)^exponent n) {N : Nat} (w : OriginalLocal.Word es N)
    (optimal : ∀a,PathBound.Weighted (LocalArms.physical es) (w.sites 0) (w.sites (Fin.last N)) a → OriginalLocal.cost w≤a) :
    ∃c,c.site=w.sites (Fin.last N) ∧ legal g c ∧ Lift es g (physical es conn s).macros.get
      (native (w.sites 0) .inward) c (List.ofFn w.ids) := by
  apply NativeFlexibleEntrance.named w optimal
  intro v id edges shortest
  by_cases large : 2≤n
  · have minimal : LocalAdmission.RootMinimal es (forest es conn s) := by
      change LocalAdmission.RootMinimal es (NativeLocalEntrance.ownerTree es conn s)
      rw [NativeLocalEntrance.owner_exact]
      exact OwnerForest.minimal (OriginalLocal.covered es) _
    rw [radius] at realized
    exact NativeFlexibleEntrance.shortest_lift minimal large names realized (mask es conn s)
      ((width es conn s).trans_eq factor.symm) v id N edges shortest
  · exact NativeFlexibleEntrance.singleton_lift (by omega) names v id N edges

/-- An instance using the original shell constructor with the uniform
polylogarithmic width and the two-pass owner tables. -/
def mesh : Mesh n :=
  let p := physical es conn s
  NativeGrid.mesh es p.radius.get p.macros.get (exponent n) (Nat.succ_pos _)

theorem numbered {N : Nat} (w : OriginalLocal.Word es N)
    (optimal : ∀a,PathBound.Weighted (LocalArms.physical es) (w.sites 0) (w.sites (Fin.last N)) a → OriginalLocal.cost w≤a) :
    let g := mesh es conn s
    ∃c,c.site=w.sites (Fin.last N) ∧ legal g c ∧ Lift es g (physical es conn s).macros.get
      (native (w.sites 0) .inward) c (List.ofFn w.ids) :=
  entrance es conn s (mesh es conn s) (@NativeGrid.names _ _ es _ _ _ (Nat.succ_pos _)) rfl rfl w optimal

end UndirectedSSSP.NativeLocalFastStage
