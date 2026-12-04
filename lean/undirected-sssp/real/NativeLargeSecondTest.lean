import NativeAuxiliaryCoordinates
import NativePlanningWords

/-! The second pruning compares each original radial row with a true
detour through the two measured owner arms. Distortion multiples of arm
coordinates are cached by vertex; dictionary multiples are read by name.
The original row ID survives both tests on every protected word. -/
noncomputable section
namespace UndirectedSSSP.NativeLargeSecondTest
open scoped NNReal
open OriginalSSSP (Edges)
open TruncatedPrim (Connected)
open NativeLargePivots (Stage)
open NativeLargeOwnerPaths (host)
open NativeLargePrices (entries radial)
open NativeAuxiliaryCoordinates (values)
open OriginalOutput (OriginalWalk)
open LocalArms (Price Uses physical)
open LocalWords (Protected)
variable {n m j : Nat} {es : Edges n m} {conn : Connected (OriginalLocal.tagged es)} {s : Fin n}
variable (p : Stage es conn s j) (pos : ∀i,0<(es.get i).weight)
variable (out : NativeSmallBranchInput.Result (NativeAuxiliaryForest.input p pos))

def scaled := (values p pos out).map (NativeNearComponents.twice (j+1))

theorem scaled_at (x : Fin n) : (scaled p pos out).get x=2^(j+1)*(values p pos out).get x := by
  rw [show (scaled p pos out).get x=_ from Vector.getElem_map _ x.isLt,NativeNearComponents.twice_eq]
  rfl

def allowed : Vector Bool m :=
  let level := scaled p pos out
  let price := entries p pos
  let classified := radial p pos
  let retained := p.keep
  Vector.ofFn (fun i =>
    let e := es.get i
    if classified.get i then
      decide (e.weight+e.weight≤level.get e.left+(price.get i).scaled+level.get e.right)
    else retained.get i)

private theorem doubled (w b x y z : ℝ≥0) :
    w+w≤b*2*x+b*2*y+b*2*z ↔ w≤b*(x+y+z) := by
  rw [←two_mul,show b*2*x+b*2*y+b*2*z=2*(b*(x+y+z)) by ring]
  constructor
  · intro h
    exact le_of_not_gt (fun no => (not_le_of_gt (mul_lt_mul_of_pos_left no (by norm_num))) h)
  · exact fun h => mul_le_mul_of_nonneg_left h (by norm_num)

theorem test (i : Fin m) :
    (allowed p pos out).get i=true ↔ p.keep.get i=true ∧
      ((radial p pos).get i=true → (es.get i).weight≤2^j*
        ((values p pos out).get (es.get i).left+((entries p pos).get i).correction+(values p pos out).get (es.get i).right)) := by
  rw [show (allowed p pos out).get i=_ from Vector.getElem_ofFn _]
  cases flag : (radial p pos).get i with
  | false => simp
  | true =>
    have keep := ((NativeLargePrices.eligible p pos i).mp flag).1
    simp only [ite_true,decide_eq_true_eq,keep,true_and,forall_const,scaled_at,NativeLargePrices.cost,pow_succ]
    exact doubled _ _ _ _ _

theorem oriented {i : Fin m} {u v} (use_ : Uses es u i v) (keep : p.keep.get i=true) :
    ∃d,OriginalWalk (OriginalSSSP.Graph es) (host p u) (host p v) d ∧ d≤((entries p pos).get i).correction := by
  obtain ⟨d,walk,paid⟩ := NativeLargePrices.route p pos i keep
  obtain ⟨_,look,_,direction⟩ := use_
  obtain rfl := Option.some.inj look
  rcases direction with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨d,walk,paid⟩
  · exact ⟨d,ZeroContraction.reverse_walk walk,paid⟩

theorem first {C : ℝ} (bound : C≤2^j) (v : Nat → Fin n) (id : Nat → Fin m) {N : Nat}
    (used : ∀i<N,Uses es (v i) (id i) (v (i+1))) (selected : Protected es v id N C)
    {i} (hi : i<N) : p.keep.get (id i)=true := by
  obtain ⟨d,walk,keep⟩ := NativeLargePivots.numbered p (id i)
  have reverse {x y : Fin n} {w : ℝ} (e : physical es x w y) : physical es y w x := by
    obtain ⟨t,e,c⟩ := e
    exact ⟨t,e.reverse,c⟩
  have trueRoute : PathBound.Weighted (physical es) (v i) (v (i+1)) (d:ℝ) := by
    obtain ⟨_,look,_,dir⟩ := used i hi
    obtain rfl := Option.some.inj look
    rcases dir with ⟨a,b⟩|⟨a,b⟩
    · rwa [a,b] at walk
    · rw [←a,←b]
      exact PaddedBalls.reverse_walk (edge:=physical es) (fun e => reverse e) walk
  have paid := selected i 1 (by omega) _ trueRoute
  simp only [RadialPaths.total,Nat.add_zero,zero_add] at paid
  apply keep.mpr
  exact_mod_cast paid.trans (mul_le_mul_of_nonneg_right bound d.coe_nonneg)

theorem survives {C : ℝ} (bound : C≤2^j) (v : Nat → Fin n) (id : Nat → Fin m) {N : Nat}
    (used : ∀i<N,Uses es (v i) (id i) (v (i+1))) (selected : Protected es v id N C)
    {i} (hi : i<N) : (allowed p pos out).get (id i)=true := by
  have retained := first p bound v id used selected hi
  refine (test p pos out (id i)).mpr ⟨retained,fun _ => ?_⟩
  obtain ⟨u,pre,back⟩ := NativeAuxiliaryCoordinates.arm p pos out (v i)
  obtain ⟨d,bridge,change⟩ := oriented p pos (used i hi) retained
  obtain ⟨z,post,forward⟩ := NativeAuxiliaryCoordinates.arm p pos out (v (i+1))
  have walk := ((ZeroContraction.reverse_walk back).append bridge).append forward
  have paid := selected i 1 (by omega) _ (NativePlanningWords.weighted walk)
  simp only [RadialPaths.total,Nat.add_zero,zero_add] at paid
  have routeBound := add_le_add (add_le_add pre change) post
  have cost : (es.get (id i)).weight≤2^j*((values p pos out).get (v i)+((entries p pos).get (id i)).correction+(values p pos out).get (v (i+1))) := by
    have cc := mul_le_mul_of_nonneg_right bound (u+d+z).coe_nonneg
    have rr := mul_le_mul_of_nonneg_left routeBound (by positivity : (0:ℝ≥0)≤2^j)
    exact_mod_cast (paid.trans cc).trans (show ((2:ℝ)^j*(↑(u+d+z):ℝ))≤_ from by exact_mod_cast rr)
  obtain ⟨_,look,_,direction⟩ := used i hi
  obtain rfl := Option.some.inj look
  rcases direction with ⟨a,b⟩|⟨a,b⟩
  · rwa [a,b]
  · rw [a,b]
    rwa [show (values p pos out).get (v (i+1))+((entries p pos).get (id i)).correction+(values p pos out).get (v i)=
      (values p pos out).get (v i)+((entries p pos).get (id i)).correction+(values p pos out).get (v (i+1)) by ac_rfl]

end UndirectedSSSP.NativeLargeSecondTest
