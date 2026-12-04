import NativeDistortedBank

/-! Cache the shell-factor multiple of each physical arm radius and keep
every macro. A radial row above both cached endpoint bounds cannot occur
on any distortion-protected word, by the one-edge no-peak argument. -/
noncomputable section
namespace UndirectedSSSP.NativeSubatomRadialGuard
open scoped NNReal BigOperators
open OriginalSSSP (Edges)
open LocalArms (Uses)
open TruncatedPrim (Connected)
open NativeNearComponents (Input twice)
open Accounting (bits)
variable {n m : Nat}

def double : Nat→ℝ≥0→ℝ≥0×Nat
  | 0,r => (r,0)
  | k+1,r => let p := double k r; (p.1+p.1,p.2+1)

theorem doubles (k : Nat) (r : ℝ≥0) : double k r=(2^k*r,k) := by
  induction k with
  | zero => simp [double]
  | succ k ih => simp [double,ih,pow_succ];ring

def scaled (q : Input n m) := q.radius.map (double q.exponent)

def tests (q : Input n m) :=
  let cap := scaled q
  Vector.ofFn (fun i : Fin m =>
    if q.macros.get i then (true,0) else
      let e := q.es.get i
      (decide (e.weight≤max (cap.get e.left).1 (cap.get e.right).1),2))

def mask (q : Input n m) := (tests q).map Prod.fst

theorem test (q : Input n m) (i : Fin m) :
    (mask q).get i=true ↔ q.macros.get i=true ∨
      (q.es.get i).weight≤(2:ℝ≥0)^q.exponent*max (q.radius.get (q.es.get i).left) (q.radius.get (q.es.get i).right) := by
  let e := q.es.get i
  have cap (x : Fin n) : (scaled q).get x=((2:ℝ≥0)^q.exponent*q.radius.get x,q.exponent) :=
    (Vector.getElem_map _ x.isLt).trans (doubles ..)
  rw [show (mask q).get i=((tests q).get i).1 from Vector.getElem_map _ i.isLt]
  rw [show (tests q).get i=_ from Vector.getElem_ofFn i.isLt]
  cases h : q.macros.get i <;> simp only [Bool.false_eq_true,↓reduceIte,true_or,false_or,decide_eq_true_eq]
  change e.weight≤max ((scaled q).get e.left).1 ((scaled q).get e.right).1 ↔ _
  rw [cap,cap,←mul_max_of_nonneg _ _ (by positivity)]

def work (q : Input n m) := (∑ x : Fin n,((scaled q).get x).2)+(∑ i : Fin m,((tests q).get i).2)

theorem cost (q : Input n m) : work q≤n*q.exponent+2*m := by
  have c (x : Fin n) : ((scaled q).get x).2=q.exponent := congrArg Prod.snd ((Vector.getElem_map _ x.isLt).trans (doubles ..))
  have t (i : Fin m) : ((tests q).get i).2≤2 := by
    rw [show (tests q).get i=_ from Vector.getElem_ofFn i.isLt]
    split <;> first | exact Nat.zero_le _ | exact le_rfl
  have fee := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => t i)
  simpa [work,c,Nat.mul_comm] using Nat.add_le_add_left fee (n*q.exponent)

variable (es : Edges n m) (conn : Connected (OriginalLocal.tagged es)) (s : Fin n) (j : Nat)
abbrev q := NativeDistortedBank.input es conn s j

theorem survives (C : ℝ≥0) (covers : (C:ℝ)≤2^j) (large : 2^(16*(j+5))<n)
    (v : Nat→Fin n) (id : Nat→Fin m) (N : Nat) (used : ∀i<N,Uses es (v i) (id i) (v (i+1)))
    (protected_ : LocalWords.Protected es v id N C) {k : Nat} (hk : k<N) :
    (mask (q es conn s j)).get (id k)=true := by
  apply (test _ _).mpr
  cases kind : (q es conn s j).macros.get (id k) with
  | true => exact .inl rfl
  | false =>
    right
    let f := NativeLocalArmBounds.forest es conn s
    let g := LocalArms.geometry es f (NativeLocalModes.nontiny large).2
    let exponent := (q es conn s j).exponent
    let K : ℝ := 2^exponent
    have mini : LocalAdmission.RootMinimal es f := by
      change LocalAdmission.RootMinimal es (NativeLocalEntrance.ownerTree es conn s)
      rw [NativeLocalEntrance.owner_exact]
      exact OwnerForest.minimal (OriginalLocal.covered es) _
    have maskEq := congrFun (NativeLocalFastStage.mask es conn s) (id k)
    have radial := LocalAdmission.radial mini (NativeLocalModes.nontiny large).2 (used k hk) (maskEq ▸ kind)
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
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left covers (by norm_num)) (by positivity)).trans (NativeLocalModes.ordinary_scale large)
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

end UndirectedSSSP.NativeSubatomRadialGuard
