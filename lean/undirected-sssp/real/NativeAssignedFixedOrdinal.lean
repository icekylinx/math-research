import NativeAssignedFirstFixedRoots
import NativeGraftRanks

/-! The true fixed-anchor embedding is increasing through both placements,
including the intermediate sixteen-lane expansion. Distinct original bins
also keep their order through every local copy expansion. -/
noncomputable section
namespace UndirectedSSSP.NativeAssignedFixedOrdinal
open OrderedCuts (rank original Location)
open NativeCappedForest (ClockTree inject capSite)
open NativeRegularExtremes (Frame)
open NativePhysicalExtremes (site fixed)
open MarkTree (Site)
open scoped NNReal

theorem injected (t : ClockTree) (inside : Site t→ClockTree) (a b : Site t) (u : Site (inside a))
    (v : Site (inside b)) (less : rank a<rank b) : rank (inject inside a u)<rank (inject inside b v) := by
  induction t with
  | vertex => cases a;cases b;exact (Nat.lt_irrefl _ less).elim
  | join l w r il ir =>
    let L := fun x : Site l => inside (.left x)
    let R := fun y : Site r => inside (.right y)
    let shift := rank.lpack (NativeCappedForest.cap w (NativeCappedForest.graft l L))
    cases a with
    | left x =>
      cases b with
      | left y =>
        change rank (capSite w (inject L x u))<rank (capSite w (inject L y v))
        rw [NativeGraftRanks.cap_rank,NativeGraftRanks.cap_rank]
        exact il L x y u v less
      | right y =>
        change rank (capSite w (inject L x u))<shift+rank (capSite w (inject R y v))
        exact (OrderedCuts.rank_lt (capSite w (inject L x u))).trans_le (Nat.le_add_right _ _)
    | right x =>
      cases b with
      | left y =>
        change rank.lpack l+rank x<rank y at less
        have small := OrderedCuts.rank_lt y
        omega
      | right y =>
        change shift+rank (capSite w (inject R x u))<shift+rank (capSite w (inject R y v))
        rw [NativeGraftRanks.cap_rank,NativeGraftRanks.cap_rank]
        exact Nat.add_lt_add_left (ir R x y u v (Nat.lt_of_add_lt_add_left less)) _

private theorem one {t : ClockTree} (frame : Frame t) (x y : Site t) (less : rank x<rank y) :
    rank (site frame (fixed x))<rank (site frame (fixed y)) := by
  induction frame with
  | leaf => cases x;cases y;exact (Nat.lt_irrefl _ less).elim
  | @fork l r w first last L R il ir =>
    let f:=Frame.fork w first last L R
    have left (u : Site l) : rank (site f (fixed (Site.left u)))=
        rank.lpack first.tree+rank (site L (fixed u)) := by
      change rank (site f (.left (fixed u)))=_
      generalize fixed u=p
      cases p <;> rfl
    have right (u : Site r) : rank (site f (fixed (Site.right u)))=
        rank.lpack first.tree+(rank.lpack L.tree+rank (site R (fixed u))) := by
      change rank (site f (.right (fixed u)))=_
      generalize fixed u=p
      cases p <;> rfl
    change rank (site f (fixed x))<rank (site f (fixed y))
    cases x with
    | left x =>
      cases y with
      | left y => rw [left,left];exact Nat.add_lt_add_left (il x y less) _
      | right y =>
        rw [left,right]
        exact Nat.add_lt_add_left ((OrderedCuts.rank_lt (site L (fixed x))).trans_le (Nat.le_add_right _ _)) _
    | right x =>
      cases y with
      | left y =>
        change rank.lpack l+rank x<rank y at less
        have small := OrderedCuts.rank_lt y
        omega
      | right y =>
        rw [right,right]
        exact Nat.add_lt_add_left (Nat.add_lt_add_left (ir x y (Nat.lt_of_add_lt_add_left less)) _) _

def Earlier (p q : Nat×Nat) := p.1=q.1 ∧ p.2<q.2

theorem embedded {trees : Nat→ClockTree} (frame : ∀i,Frame (trees i)) (x y : Location trees)
    (before : Earlier (original x) (original y)) :
    Earlier (original (NativeAssignedAnchorCoordinates.embed frame x))
      (original (NativeAssignedAnchorCoordinates.embed frame y)) := by
  rcases x with ⟨i,x⟩
  rcases y with ⟨j,y⟩
  obtain ⟨eq,less⟩ := before
  change i=j at eq
  subst j
  exact ⟨rfl,one (frame i) x y less⟩

theorem lane {trees : Nat→ClockTree} (ν : ℝ) (x y : Location trees) (a b : Fin 16)
    (before : Earlier (original x) (original y)) :
    Earlier (original (NativeAssignedAnchorCoordinates.along ν x a))
      (original (NativeAssignedAnchorCoordinates.along ν y b)) := by
  rw [←NativeAssignedAnchorCoordinates.lane,←NativeAssignedAnchorCoordinates.lane]
  rcases before with ⟨home,order⟩
  refine ⟨home,?_⟩
  change 16*(original x).2+a.val<16*(original y).2+b.val
  have bound := a.isLt
  omega

open ExecutableFrontend (InputEdges SourceMask)
open NativeMemoryJobs (Forest Handle capacity)
open NativeGroupedSolve (Parameters geometry)
variable {n m : Nat} {s : Fin n} {es : InputEdges n m ℝ≥0} {mask : SourceMask es s}
  (q : mask.Quotient) (p : Parameters) (D : Forest q.addresses.size)
  (δ : ℝ) (seed : Fin (capacity q D)) (inside : D.fallback.tree<D.count) (dp : 0≤δ) (large : 1≤p.guard)
  (η ν : ℝ)
local notation "src" => fun a : Handle q D => NativeMarkedFiberJobs.location D.count D.names D.fallback (NativeMemoryCopies.drop a)
local notation "L" => NativeAssignedRegularForest.frame D (NativeFiberJobs.source q seed) (geometry q p) δ p.guard inside dp large
local notation "mid" => NativeAssignedFirstFixedRoots.middle q p D δ seed inside dp large
local notation "atNative" => NativeAssignedFirstFixedRoots.native q p D δ seed inside dp large η ν
local notation "frames" => NativeAssignedPromotedJobs.frames q p D δ seed inside dp large η ν

theorem native (a b : Handle q D) (old : Earlier (original (src a)) (original (src b))) :
    Earlier (original (atNative a)) (original (atNative b)) := by
  have saved := embedded L (src a) (src b) old
  have moved : Earlier (original (mid a)) (original (mid b)) := by
    simpa only [NativeAssignedFirstFixedRoots.middle,NativeAssignedFirstFixedRoots.cast_key] using saved
  exact embedded (frames) _ _ (lane ν _ _ (NativeLaneAnchors.code a) (NativeLaneAnchors.code b) moved)

end UndirectedSSSP.NativeAssignedFixedOrdinal
