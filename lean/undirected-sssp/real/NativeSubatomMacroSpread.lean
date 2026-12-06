import NativeSubatomMacroPaths

/-! Bounds on all intermediate vertex radii and all ordinary step prices
between actual macro entry and exit witnesses. The local radial guard
turns this into a polynomial-in-the-shell-factor whole-path gate window. -/
noncomputable section
namespace UndirectedSSSP.NativeSubatomMacroSpread
open scoped NNReal
open OriginalSSSP (Edges)
open LocalCopies (Arc)
open TruncatedPrim (Connected)
open NativeSubatomGateThreshold (Step Reached theta)
open NativeSubatomMacroOrigins (endpoint origin reached)
open NativeSubatomGateRows (originals)
open NativeWideBlocks (decode index price)
open NativeLocalGatePass (Price)
open NativeSubatomGateGeometry (radius)
open Bottleneck (Path)
variable {n m : Nat} (es : Edges n m) (conn : Connected (OriginalLocal.tagged es)) (s : Fin n) (j : Nat)
set_option quotPrecheck false
local notation "mesh" => NativeSubatomProgram.grid es conn s j
local notation "rows" => NativeSubatomProgram.rows es conn s j
local notation "net" => NativeSubatomGateRows.edges es conn s j
local notation "rank" => fun x => NativeWideOrder.rank mesh (decode x)
local notation "rad" => fun x => radius es conn s (decode x).site

def factor : ℝ≥0 := 2^(NativeSubatomProgram.q es conn s j).exponent

theorem one : 1≤factor es conn s j := one_le_pow₀ (by norm_num)
theorem meshFactor : (mesh).factor=(factor es conn s j:ℝ) := by rw [NativeLocalStateBank.scale];simp [factor]

theorem radial (x u y : Fin (4*n)) (l : rank x≤rank u) (r : rank u≤rank y) :
    rad u≤(factor es conn s j)^3*max (rad x) (rad y) := by
  have bound := NativeSubatomShellSpan.radius mesh (decode x) (decode u) (decode y) l r
  have atSite (v : Fin n) : (mesh).radius v=(radius es conn s v:ℝ) := by
    exact congrArg (fun w : ℝ≥0 => (w:ℝ)) (congrFun (NativeLocalFastStage.radius es conn s) v)
  rw [atSite,atSite,atSite,meshFactor] at bound
  exact_mod_cast bound

def Guard := ∀a∈NativeSubatomGateRows.ordinary es conn s j,price es a≤
  factor es conn s j*max (radius es conn s a.tail.site) (radius es conn s a.head.site)

variable (bounded : Guard es conn s j)

include bounded in
theorem repriced {f t x y : Fin (4*n)} (left : rank f≤rank x) (right : rank y≤rank t)
    (p : Path (Step es conn s j false (fun _ => True)) x y) :
    Path (Step es conn s j false (fun w => w≤((factor es conn s j)^4*max (rad f) (rad t):ℝ≥0))) x y := by
  induction p with
  | nil => exact .nil _
  | @cons u v w edge future ih =>
    obtain ⟨i,l,r,_⟩ := edge
    have adj : Step es conn s j false (fun _ => True) u v := ⟨i,l,r,trivial⟩
    have uv := NativeSubatomMacroPaths.ordered es conn s j (.cons adj (.nil _))
    have vt := (NativeSubatomMacroPaths.ordered es conn s j future).trans right
    let a := (originals es conn s j).get i
    have src : index a.tail=u := by simpa only [NativeGateBlockFlow.tail,NativeSubatomGateRows.get,Bool.false_eq_true,↓reduceIte] using l
    have dst : index a.head=v := by simpa only [NativeGateBlockFlow.head,NativeSubatomGateRows.get,Bool.false_eq_true,↓reduceIte] using r
    have sizes := max_le (radial es conn s j f u t left (uv.trans vt)) (radial es conn s j f v t (left.trans uv) vt)
    have emax := bounded a (List.get_mem _ i)
    have at_ : price es a=((net).get i).weight := by rw [NativeSubatomGateRows.get]
    have bound : ((net).get i).weight≤(factor es conn s j)^4*max (rad f) (rad t) := by
      simp only [←src,←dst,NativeWideBlocks.decode_index] at sizes
      exact at_.symm.le.trans (emax.trans ((mul_le_mul_of_nonneg_left sizes (by positivity)).trans_eq (by ring)))
    exact .cons ⟨i,l,r,WithTop.coe_le_coe.mpr bound⟩ (ih (left.trans uv) right)

include bounded in
theorem upper (x : Fin (4*n)) {a b : Arc n m} (before : reached es conn s j false x a)
    (after : reached es conn s j true x b) :
    (theta es conn s j).get x≤((factor es conn s j)^4*max (price es a) (price es b):ℝ≥0) := by
  obtain ⟨af,am,front⟩ := (NativeSubatomMacroPaths.witness es conn s j false x a).mp before
  obtain ⟨bf,bm,back⟩ := (NativeSubatomMacroPaths.witness es conn s j true x b).mp after
  let u := endpoint false a
  let z := endpoint true b
  have forward : Path (Step es conn s j false (fun _ => True)) x z := NativeSubatomMacroPaths.reverse es conn s j true _ back
  have av := (le_max_right ..).trans (NativeSubatomGateGeometry.macro_radius es conn s j a af am)
  have bv := (le_max_left ..).trans (NativeSubatomGateGeometry.macro_radius es conn s j b bf bm)
  have endpoints : max (rad u) (rad z)≤max (price es a) (price es b) := by
    simpa only [u,z,endpoint,Bool.false_eq_true,↓reduceIte,NativeWideBlocks.decode_index] using max_le_max av bv
  let k := factor es conn s j
  let w := max (price es a) (price es b)
  have expand : w≤k^4*w := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (one_le_pow₀ (n:=4) (one es conn s j)) w.property
  have enlarge : k^4*max (rad u) (rad z)≤k^4*w := mul_le_mul_of_nonneg_left endpoints (by positivity)
  let permit := fun p : Price => p≤(k^4*w:ℝ≥0)
  have lowF : Path (Step es conn s j false permit) u x := by
    apply (repriced es conn s j bounded (f:=u) (t:=z) (le_refl _) (NativeSubatomMacroPaths.ordered es conn s j forward) front).mono
    rintro v y ⟨i,l,r,c⟩
    exact ⟨i,l,r,c.trans (WithTop.coe_le_coe.mpr enlarge)⟩
  have lowB : Path (Step es conn s j false permit) x z := by
    apply (repriced es conn s j bounded (f:=u) (t:=z) (NativeSubatomMacroPaths.ordered es conn s j front) (le_refl _) forward).mono
    rintro v y ⟨i,l,r,c⟩
    exact ⟨i,l,r,c.trans (WithTop.coe_le_coe.mpr enlarge)⟩
  apply (NativeSubatomGateThreshold.exact es conn s j permit (fun h p => h.trans p) (by simp [permit]) x).mpr
  exact ⟨⟨a,af,am,WithTop.coe_le_coe.mpr ((le_max_left ..).trans expand),lowF⟩,
    ⟨b,bf,bm,WithTop.coe_le_coe.mpr ((le_max_right ..).trans expand),NativeSubatomMacroPaths.reverse es conn s j false permit lowB⟩⟩

end UndirectedSSSP.NativeSubatomMacroSpread
