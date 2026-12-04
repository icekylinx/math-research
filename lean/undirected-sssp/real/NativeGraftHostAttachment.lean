import NativeAtomHosts
import NativeLocalShoulders
/-! Attach each selected local source to its actual hard host. Unused
auxiliary sources retain their given coordinates. Each endpoint arm is
charged to the incident selected link, including repeated incidences. -/
noncomputable section
namespace UndirectedSSSP.NativeGraftHostAttachment
open scoped NNReal
open NativeClockGaps (Anchors Leg Route)
open NativeLocalCenters (number decode Point)
open NativeAtomSnapshot (Raw)
open NativeAtomPorts (Atom)
open NativeRoles (Address)
variable {n m k b : Nat} {s : Fin n} {es : OriginalMarks.Original n m}
    {p : OriginalMarks.Prepared es s k} {g : HardeningPipeline.Geometry es p}
    {ports : Fin b→Address n} {K factor ε cap : ℝ≥0} {one : 1≤K} {a : Atom g ports K factor}
variable (c : Raw one ε cap a) (phase : Fin b→ℝ)
set_option maxHeartbeats 1400000

def tag : Point b→Fin b := Sum.elim id id

theorem tag_point (i : Fin b) : tag (c.point i)=i := by
  unfold Raw.point
  split <;> rfl

def owner (x : Fin (b+b)) : Option (Fin b) :=
  let i := tag (decode x)
  if number (c.point i)=x then some i else none

theorem owner_iff (x : Fin (b+b)) (i : Fin b) : owner c x=some i ↔ number (c.point i)=x := by
  unfold owner
  dsimp only
  split
  · rename_i eq
    constructor
    · intro same;exact Option.some.inj same ▸ eq
    · intro been
      have separate := NativeLocalShoulders.point_injective c (finSumFinEquiv.injective (eq.trans been.symm))
      exact congrArg some separate
  · rename_i ne
    constructor
    · intro no;contradiction
    · intro eq
      subst x
      simp only [NativeLocalCenters.decode_number,tag_point] at ne
      exact (ne trivial).elim

def anchors : Anchors (Fin (b+b)) (Fin n) where
  site x := match owner c x with
    | some i => (NativeAtomHosts.hosts g ports phase).site i
    | none => (NativeCenterLegs.points g ports phase).site x
  offset := (NativeCenterLegs.points g ports phase).offset

theorem port (i : Fin b) :
    (anchors c phase).site (number (c.point i))=(NativeAtomHosts.hosts g ports phase).site i ∧
      (anchors c phase).offset (number (c.point i))=(NativeAtomHosts.hosts g ports phase).offset i := by
  exact ⟨by simp only [anchors,(owner_iff c _ i).mpr rfl],(NativeAtomHosts.phase c phase i).symm⟩

def arm (x : Fin (b+b)) := ((owner c x).map (NativeAtomHosts.radius c)).getD 0

def enter (x : Fin (b+b)) : Route (NativeSelectedPaths.graph es) ((anchors c phase).site x)
    ((NativeCenterLegs.points g ports phase).site x) (arm c x) := by
  cases got : owner c x with
  | none =>
    simp only [anchors,arm,got,Option.map_none,Option.getD_none];exact .point _
  | some i =>
    have exact_ := (owner_iff c x i).mp got
    simpa only [anchors,arm,got,Option.map_some,Option.getD_some,exact_] using NativeAtomHosts.enter c phase i

theorem shoulder {r : Fin (b+b)} {t : NativeLocalSelected.Tree b} (stored : c.state.trees.get r=some t)
    {e : NativeLocalSelected.Edge b} (held : e∈t.links) {x : Fin (b+b)} (touch : e.tail=x ∨ e.head=x) :
    ((ε:ℝ)/5)*(arm c x:ℝ)≤min e.height (cap:ℝ) := by
  cases got : owner c x with
  | none =>
    simp only [arm,got,Option.map_none,Option.getD_none,NNReal.coe_zero,mul_zero]
    exact NativeLocalShoulders.nonnegative c stored held
  | some i =>
    have same := (owner_iff c x i).mp got
    simp only [arm,got,Option.map_some,Option.getD_some]
    exact NativeLocalShoulders.edge c stored held i (same ▸ touch)

def transfer {x y : Fin (b+b)} (path : Leg (NativeSelectedPaths.graph es) (NativeCenterLegs.points g ports phase) x y) :
    Leg (NativeSelectedPaths.graph es) (anchors c phase) x y :=
  NativeLegCoordinates.through path x y (enter c phase x) (enter c phase y).back rfl rfl

theorem billed {x y : Fin (b+b)} (path : Leg (NativeSelectedPaths.graph es) (NativeCenterLegs.points g ports phase) x y) :
    (transfer c phase path).cost=(arm c x:ℝ)+path.cost+(arm c y:ℝ) := NativeLegCoordinates.through_cost ..

end UndirectedSSSP.NativeGraftHostAttachment
