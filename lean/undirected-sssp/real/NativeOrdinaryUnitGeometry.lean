import NativeSubatomProgram

/-! Unit-distortion shortest words satisfy the numerical entrance and radial guard contracts at every nontrivial component size. -/
noncomputable section
namespace UndirectedSSSP.NativeOrdinaryUnitGeometry
open scoped NNReal
open OriginalSSSP (Edges)
open LocalArms (Uses)
open LocalWords (Emits Protected)
open TruncatedPrim (Connected)
open NativeDistortedBank (grid input exponent_pos)
variable {n m : Nat} (es : Edges n m) (conn : Connected (OriginalLocal.tagged es)) (s : Fin n)

theorem scale (two : 2≤n) : 4*((n-1:Nat):ℝ)≤(n:ℝ)^3 := by
  have le : (4:ℝ)≤(n:ℝ)^2 := by
    have h : (2:ℝ)≤n := by exact_mod_cast two
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0≤(n:ℝ)+2 by positivity)]
  calc
    4*((n-1:Nat):ℝ) ≤ 4*(n:ℝ) := mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.sub_le n 1) (by norm_num)
    _ ≤ (n:ℝ)^2*n := mul_le_mul_of_nonneg_right le (by positivity)
    _ = _ := by ring

theorem lift (C : ℝ≥0) (j : Nat) (covers : (C:ℝ)≤2^j) (two : 2≤n) (room : 4*(C:ℝ)*((n-1:Nat):ℝ)≤(n:ℝ)^3)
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
  have width : 8*(C:ℝ)*(LocalArms.height es f:ℝ)≤g.factor := by
    rw [NativeLocalStateBank.scale]
    change 8*(C:ℝ)*(LocalArms.height es f:ℝ)≤(2:ℝ)^(NativeLocalFastStage.exponent n+j)
    rw [pow_add]
    calc
      _ = (8*(LocalArms.height es f:ℝ))*C := by ring
      _ ≤ _ := mul_le_mul (NativeLocalFastStage.width es conn s) covers (by positivity) (by positivity)
  exact NativeFlexibleEntrance.protected_lift minimal two
    (@NativeLocalStateBank.names n m (input es conn s j) (exponent_pos es conn s j)) rr (NativeLocalFastStage.mask es conn s) C.property room width v id N used selected

open NativeSubatomRadialGuard (test mask)
local notation "q" => NativeDistortedBank.input

theorem radial {j : Nat} (C : ℝ≥0) (covers : (C:ℝ)≤2^j) (two : 2≤n) (room : 4*(C:ℝ)*((n-1:Nat):ℝ)≤(n:ℝ)^3)
    (v : Nat→Fin n) (id : Nat→Fin m) (N : Nat) (used : ∀i<N,Uses es (v i) (id i) (v (i+1)))
    (protected_ : LocalWords.Protected es v id N C) {k : Nat} (hk : k<N) :
    (mask (q es conn s j)).get (id k)=true := by
  apply (test _ _).mpr
  cases kind : (q es conn s j).macros.get (id k) with
  | true => exact .inl rfl
  | false =>
    right
    let f := NativeLocalArmBounds.forest es conn s
    let g := LocalArms.geometry es f two
    let exponent := (q es conn s j).exponent
    let K : ℝ := 2^exponent
    have mini : LocalAdmission.RootMinimal es f := by
      change LocalAdmission.RootMinimal es (NativeLocalEntrance.ownerTree es conn s)
      rw [NativeLocalEntrance.owner_exact]
      exact OwnerForest.minimal (OriginalLocal.covered es) _
    have maskEq := congrFun (NativeLocalFastStage.mask es conn s) (id k)
    have radial := LocalAdmission.radial mini two (used k hk) (maskEq ▸ kind)
    let x := v k
    let y := v (k+1)
    let w := LocalArms.Price es (id k)
    have one : RadialPaths.Word g x y (0+w) (max (g.radius x) (max w (g.radius y))) :=
      .snoc (.nil _) radial
    have opt (a : ℝ) (walk : PathBound.Weighted (LocalArms.physical es) x y a) : 0+w≤(C:ℝ)*a := by
      simpa only [RadialPaths.total,Nat.add_zero] using protected_ k 1 (by omega) a walk
    have width : 8*(C:ℝ)*g.armFactor≤K := by
      change _≤(2:ℝ)^(NativeLocalFastStage.exponent n+j)
      rw [pow_add]
      calc
        _ = (8*(LocalArms.height es f:ℝ))*C := by change 8*(C:ℝ)*(LocalArms.height es f:ℝ)=_;ring
        _ ≤ _ := mul_le_mul (NativeLocalFastStage.width es conn s) covers (by positivity) (by positivity)
    have scale : 4*(C:ℝ)*((g.vertices.length-1:Nat):ℝ)≤g.scale := by
      change 4*(C:ℝ)*(((List.finRange n).length-1:Nat):ℝ)≤(n:ℝ)^3
      rw [List.length_finRange]
      exact room
    have peak := DistortedRadial.no_peak one C.property opt scale width (one_le_pow₀ (by norm_num : (1:ℝ)≤2))
    have bound := ((le_max_left w (g.radius y)).trans (le_max_right (g.radius x) _)).trans peak
    have rad (z : Fin n) : ((q es conn s j).radius.get z:ℝ)=g.radius z := by
      exact congrArg (fun a : ℝ≥0 => (a:ℝ)) (congrFun (NativeLocalFastStage.radius es conn s) z)
    rw [←rad,←rad] at bound
    change ((es.get (id k)).weight:ℝ)≤(2:ℝ)^exponent*max (((q es conn s j).radius.get x):ℝ) (((q es conn s j).radius.get y):ℝ) at bound
    have ok : (es.get (id k)).weight≤(2:ℝ≥0)^exponent*max ((q es conn s j).radius.get x) ((q es conn s j).radius.get y) := by exact_mod_cast bound
    obtain ⟨e,lookup,_,dir⟩ := used k hk
    obtain rfl := Option.some.inj lookup
    change (es.get (id k)).weight≤(2:ℝ≥0)^exponent*max ((q es conn s j).radius.get (es.get (id k)).left) ((q es conn s j).radius.get (es.get (id k)).right)
    rcases dir with ⟨l,r⟩|⟨r,l⟩
    · rw [l,r];exact ok
    · rw [l,r,max_comm];exact ok

end UndirectedSSSP.NativeOrdinaryUnitGeometry
