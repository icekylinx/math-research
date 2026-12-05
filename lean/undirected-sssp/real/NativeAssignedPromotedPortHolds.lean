import NativeAssignedPromotedOwners

/-! The two-tick owner of a live promoted request contains the actual old
callback leaf. An endpoint seated by the regular frame can leave a strict
descendant's interval, but a held seat always pulls back inside its owner. -/
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1500000
namespace UndirectedSSSP.NativeAssignedPromotedPortHolds
open scoped NNReal
open NativeCappedForest (ClockTree)
open NativePhysicalExtremes (Position site)
open NativeScopedPlacements (anchor)
open NativeRegularExtremes (Frame)
open NativePlateauFrameHosts (lift)
open NativePlateauHosts (promote)
open AffordablePlacement (Container)
open MarkTree (Site)
open OrderedCuts (Location rank original)

theorem inside {t : ClockTree} (p : Position t) : p.container.Holds (anchor p) := by
  induction p with
  | original | first | last => trivial
  | left _ ih | right _ ih => exact ih

theorem held {t : ClockTree} (f : Frame t) (c : Container t) (p : Position t)
    (on : (lift f c).Holds (site f p)) : c.Holds (anchor p) := by
  induction f with
  | leaf => cases c; trivial
  | fork _ _ _ _ _ il ir =>
    cases c with
    | here => trivial
    | left c => cases p with
      | first | last | right => exact False.elim on
      | left p => exact il c p on
    | right c => cases p with
      | first | last | left => exact False.elim on
      | right p => exact ir c p on

def AtRoot {T : Nat→ClockTree} (i : Nat) (c : Container (T i)) (loc : Location T) :=
  ∃ eq : loc.tree=i, c.Holds (eq ▸ loc.site)

theorem recorded {T : Nat→ClockTree} (i : Nat) (c : Container (T i)) (loc : Location T)
    (p : Position (T loc.tree)) (source : anchor p=loc.site)
    (eq : loc.tree=i) (owner : eq ▸ promote p.container=c) : AtRoot i c loc := by
  obtain ⟨j,s⟩ := loc
  change j=i at eq
  subst i
  refine ⟨rfl,?_⟩
  change promote p.container=c at owner
  rw [←owner,←source]
  exact NativePlateauHosts.holds _ _ (inside p)

private theorem cast_rank {t u : ClockTree} (eq : t=u) (x : Site t) :
    rank (eq ▸ x : Site u)=rank x := by cases eq; rfl

private theorem cast_holds {t u : ClockTree} (eq : t=u) (c : Container u) (x : Site t)
    (on : (eq.symm ▸ c : Container t).Holds x) : c.Holds (eq ▸ x) := by cases eq; exact on

private theorem pull {T U : Nat→ClockTree} (frame : ∀i, Frame (T i)) (eq : ∀i, U i=(frame i).tree)
    (i : Nat) (c : Container (T i)) (old : Location T) (new : Location U) (move : Position (T old.tree))
    (source : anchor move=old.site) (coord : original new=(old.tree,rank (site (frame old.tree) move)))
    (on : AtRoot i (NativeAssignedPromotedOwners.rise (frame i) (eq i) c) new) : AtRoot i c old := by
  obtain ⟨r,x⟩ := old
  obtain ⟨j,y⟩ := new
  obtain ⟨same,seen⟩ := on
  change j=i at same
  subst i
  obtain ⟨home,ord⟩ := Prod.mk.inj coord
  change j=r at home
  subst r
  have atSite : (eq j ▸ y : Site (frame j).tree)=site (frame j) move :=
    NativeGraftRanks.injective _ ((cast_rank (eq j) y).trans ord)
  have located := cast_holds (eq j) (lift (frame j) c) y seen
  rw [atSite] at located
  exact ⟨rfl,source ▸ held _ c move located⟩

open ExecutableFrontend (InputEdges SourceMask)
open NativeMemoryJobs (Forest Handle)
open NativeMemoryCopies (drop)
open NativeMarkedFiberJobs (slots location)
open NativeGroupedSolve (Parameters geometry)
open NativeAssignedRegularRegistration (whereAt key direction allowance)
variable {n m : Nat} {s : Fin n} {es : InputEdges n m ℝ≥0} {mask : SourceMask es s}
  (q : mask.Quotient) (p : Parameters) (D : Forest q.addresses.size) (δ : ℝ)
  (seed : Fin (slots D.count D.names)) (valid : D.fallback.tree<D.count) (dp : 0≤δ) (large : 1≤p.guard) (η : ℝ)
local notation "G" => geometry q p
local notation "missing" => NativeFiberJobs.source q seed
local notation "frames" => NativeAssignedRegularForest.frame D missing G δ p.guard valid dp large
local notation "first" => NativeAssignedRegularExecution.family q p D δ seed valid dp large (fun _ => 0) (fun _ => 0)
local notation "start" => NativeAssignedPromotedJobs.start q p D δ seed valid dp large
local notation "sparse" => NativeAssignedPromotedJobs.sparse q p D δ seed valid dp large η
local notation "fitted" => NativeAssignedPromotedOwners.fitted q p D δ seed valid dp large
local notation "host" => NativeAssignedPromotedOwners.host q p D δ seed valid dp large
local notation "loc" => whereAt D.names D.fallback missing
local notation "price" => allowance D.names missing (NativeRoles.table G) δ
local notation "dir" => direction D.names missing
local notation "scan" => NativeAssignedRegularHooks.compile D.names D.fallback missing G δ p.guard valid dp large
local notation "ok" => NativeAssignedRegularHooks.valid D.names D.fallback missing G δ p.guard valid dp large
local notation "pos" => NativeAssignedRegularPayments.nonnegative D.names missing G δ dp
local notation "motion" => NativeAssignedRegularPlacement.motion loc price dir scan ok pos

theorem actual (i : Nat) (c : Container (D.trees i)) (a : Handle q D)
    (owns : NativeAssignedPromotedOwners.Owns q p D δ seed valid dp large η i c a) :
    AtRoot i c (location D.count D.names D.fallback (drop a)) := by
  obtain ⟨_,same,where_⟩ := owns
  have on : AtRoot i (host i c) (start a) := recorded i _ _ (sparse a).position (sparse a).source same where_
  let k := key D.names (drop a)
  have coords : original (start a)=((loc k).tree,rank (site (frames (loc k).tree) (motion k).position)) := by
    unfold NativeAssignedPromotedJobs.start
    rw [NativeAssignedRegularExecution.installed]
    rfl
  rw [← NativeAssignedRegularRegistration.old_key D.names D.fallback missing (drop a)]
  exact pull frames fitted i c (loc k) (start a) (motion k).position (NativeAssignedRegularGeometry.anchored _) coords on

end UndirectedSSSP.NativeAssignedPromotedPortHolds
