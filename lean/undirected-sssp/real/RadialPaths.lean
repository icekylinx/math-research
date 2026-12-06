import PathBound
import MultiGrid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The no-interior-peak theorem for the ordinary hierarchy derives from
the arms, true pivot routes and optimality of the original path. -/
namespace UndirectedSSSP.RadialPaths
open UndirectedSSSP.Bottleneck
open UndirectedSSSP.PathBound
variable {V : Type u} {edge : V → ℝ → V → Prop}

structure Geometry (edge : V → ℝ → V → Prop) where
  owner : V → V
  radius : V → ℝ
  armFactor : ℝ
  scale : ℝ
  vertices : List V
  complete : ∀ x, x ∈ vertices
  positiveFactor : 0 ≤ armFactor
  positiveScale : 0 < scale
  sizeBound : 4*(vertices.length : ℝ) ≤ scale
  nonnegative : ∀ x, 0 ≤ radius x
  armOut : ∀ x, ∃ p, Weighted edge x (owner x) p ∧ p ≤ armFactor*radius x
  armIn : ∀ x, ∃ p, Weighted edge (owner x) x p ∧ p ≤ armFactor*radius x

structure Radial (g : Geometry edge) (x : V) (w : ℝ) (y : V) : Prop where
  original : edge x w y
  positive : 0 ≤ w
  change : g.radius y = g.radius x ∨ g.radius y ≤ w
  pivots : Path (Below edge (w/g.scale)) (g.owner x) (g.owner y)

inductive Word (g : Geometry edge) : V → V → ℝ → ℝ → Prop
  | nil (x) : Word g x x 0 (g.radius x)
  | snoc {x y z w total peak} : Word g x y total peak → Radial g y w z →
      Word g x z (total+w) (max peak (max w (g.radius z)))

theorem peak_bounds {g : Geometry edge} {x y total peak}
    (p : Word g x y total peak) :
    0 ≤ total ∧ 0 ≤ peak ∧ g.radius y ≤ peak ∧ peak ≤ max (g.radius x) total := by
  induction p with
  | nil => simp [g.nonnegative x]
  | @snoc y z w total peak prev e ih =>
    obtain ⟨tn,pn,ry,mp⟩ := ih
    refine ⟨by linarith [e.positive],pn.trans (le_max_left _ _),
      (le_max_right _ _).trans (le_max_right _ _),?_⟩
    have prevLe : peak ≤ max (g.radius x) (total+w) :=
      mp.trans (max_le_max_left _ (by linarith [e.positive]))
    have edgeLe : w ≤ max (g.radius x) (total+w) :=
      le_trans (by linarith : w ≤ total+w) (le_max_right _ _)
    apply max_le prevLe (max_le edgeLe ?_)
    rcases e.change with eq | sm
    · exact eq ▸ ry.trans prevLe
    · exact sm.trans edgeLe

theorem owner_path {g : Geometry edge} {x y total peak}
    (p : Word g x y total peak) :
    Path (Below edge (peak/g.scale)) (g.owner x) (g.owner y) := by
  induction p with
  | nil => exact .nil _
  | @snoc y z w total peak prev e ih =>
    have prom : ∀ {u v : V} {a b : ℝ}, a ≤ b →
        Below edge (a/g.scale) u v → Below edge (b/g.scale) u v :=
      fun ab ⟨q,eq,hq⟩ => ⟨q,eq,hq.trans (div_le_div_of_nonneg_right ab g.positiveScale.le)⟩
    exact (ih.mono (prom (le_max_left _ _))).append
      (e.pivots.mono (prom ((le_max_left _ _).trans (le_max_right _ _))))

theorem route_upper {d : V → ℝ} (lip : ∀ {x w y}, edge x w y → d y ≤ d x + w)
    {x y : V} {cost : ℝ} (p : Weighted edge x y cost) : d y ≤ d x+cost := by
  induction p with
  | nil => simp
  | cons e _ ih => linarith [lip e]

theorem no_peak {g : Geometry edge} {x y total peak}
    (p : Word g x y total peak) (d : V → ℝ)
    (lip : ∀ {x w y}, edge x w y → d y ≤ d x+w)
    (tight : d y = d x+total) {k : ℝ} (wide : 8*g.armFactor ≤ k) (unit : 1 ≤ k) :
    peak ≤ k*max (g.radius x) (g.radius y) := by
  obtain ⟨tn,pn,_,peakLe⟩ := peak_bounds p
  obtain ⟨left,lp,lc⟩ := g.armOut x
  obtain ⟨right,rp,rc⟩ := g.armIn y
  obtain ⟨bridge,bp,bc⟩ := short_route (div_nonneg pn g.positiveScale.le)
    g.vertices g.complete (owner_path p)
  have L := route_upper (edge := edge) (d := d) lip lp
  have R := route_upper (edge := edge) (d := d) lip rp
  have B := route_upper (edge := edge) (d := d) lip bp
  have n1 : ((g.vertices.length-1 : Nat) : ℝ) ≤ (g.vertices.length : ℝ) := by
    exact_mod_cast Nat.sub_le g.vertices.length 1
  have hscale : 4*((g.vertices.length-1 : Nat) : ℝ) ≤ g.scale :=
    (by linarith [g.sizeBound])
  have hp := mul_le_mul_of_nonneg_right hscale (div_nonneg pn g.positiveScale.le)
  have cancel : g.scale * (peak/g.scale) = peak := by rw [mul_comm, div_mul_cancel₀ peak g.positiveScale.ne']
  have bb : 4*bridge ≤ peak := by linarith only [hp,bc,cancel,
    show 4*((g.vertices.length-1 : Nat) : ℝ)*(peak/g.scale) =
        4*(((g.vertices.length-1 : Nat) : ℝ)*(peak/g.scale)) by ring]
  let mx := max (g.radius x) (g.radius y)
  have xr : g.radius x ≤ mx := le_max_left _ _
  have yr : g.radius y ≤ mx := le_max_right _ _
  have mpos : 0 ≤ mx := (g.nonnegative x).trans xr
  have lx := mul_le_mul_of_nonneg_left xr g.positiveFactor
  have ry := mul_le_mul_of_nonneg_left yr g.positiveFactor
  have widen := mul_le_mul_of_nonneg_right wide mpos
  have km : mx ≤ k*mx := by simpa using mul_le_mul_of_nonneg_right unit mpos
  rcases le_max_iff.mp peakLe with small | physical
  · exact small.trans (xr.trans km)
  · change peak ≤ k*mx
    linarith [show 8*g.armFactor*mx=8*(g.armFactor*mx) by ring]

def total (w : Nat → ℝ) (s : Nat) : Nat → ℝ
  | 0 => 0
  | n+1 => total w s n + w (s+n)

def peak (r w : Nat → ℝ) (s : Nat) : Nat → ℝ
  | 0 => r s
  | n+1 => max (peak r w s n) (max (w (s+n)) (r (s+n+1)))

theorem segment {g : Geometry edge} (site : Nat → V) (w : Nat → ℝ) {last}
    (step : ∀ i < last, Radial g (site i) (w i) (site (i+1))) (s n : Nat)
    (h : s+n ≤ last) :
    Word g (site s) (site (s+n)) (total w s n) (peak (g.radius ∘ site) w s n) := by
  induction n with
  | zero => exact .nil _
  | succ n ih =>
    exact .snoc (ih (by omega)) (step (s+n) (by omega))

theorem inside_peak (r w : Nat → ℝ) (s n i : Nat) (hi : s ≤ i) (hj : i ≤ s+n) :
    r i ≤ peak r w s n := by
  induction n with
  | zero => have : s = i := by omega
            subst i
            exact le_refl _
  | succ n ih =>
    by_cases h : i ≤ s+n
    · exact (ih h).trans (le_max_left _ _)
    · have : i = s+n+1 := by omega
      rw [this]
      exact (le_max_right _ _).trans (le_max_right _ _)

theorem segment_distance (site : Nat → V) (w : Nat → ℝ) (d : V → ℝ) {last}
    (tight : ∀ i < last, d (site (i+1)) = d (site i)+w i)
    (s n : Nat) (h : s+n ≤ last) : d (site (s+n)) = d (site s)+total w s n := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    change d (site (s+n+1)) = d (site s)+(total w s n+w (s+n))
    rw [tight (s+n) (by omega),ih (by omega)]
    ring

/-- One optimal sequence supplies the three-point inequality simultaneously
for every contiguous subword, including every subword of length zero. -/
theorem all_subwords {g : Geometry edge} (site : Nat → V) (w : Nat → ℝ) (d : V → ℝ)
    (lip : ∀ {x wt y}, edge x wt y → d y ≤ d x+wt) {last : Nat}
    (tight : ∀ i < last, d (site (i+1)) = d (site i)+w i)
    (radial : ∀ i < last, Radial g (site i) (w i) (site (i+1)))
    {k : ℝ} (wide : 8*g.armFactor ≤ k) (unit : 1 ≤ k) :
    MultiGrid.NoPeak (g.radius ∘ site) k last := by
  intro i j l ij jl hl
  let len := l-i
  have eq : i+len = l := by dsimp [len]; omega
  have within : i+len ≤ last := eq ▸ hl
  have shape := no_peak (g := g) (segment site w radial i len within) d lip
    (segment_distance site w d tight i len within) wide unit
  have posJ := inside_peak (g.radius ∘ site) w i len j ij (eq ▸ jl)
  simpa only [eq, Function.comp_apply] using posJ.trans shape

end UndirectedSSSP.RadialPaths
