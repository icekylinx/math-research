import NativeAssignedPromotedJobs
import NativeAssignedAnchorCoordinates

/-! Preserve the source of a real handle before either adjustment. If
its fixed coordinate is occupied by a moved handle in either pass,
the two original sites and the sixteen-lane codes identify one input. -/
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1400000
namespace UndirectedSSSP.NativeAssignedFirstFixedRoots
open NativeCappedForest (ClockTree)
open NativeRegularExtremes (Frame)
open NativePhysicalExtremes (Position site fixed)
open NativeScopedPlacements (anchor)
open NativeLaneAnchors (point code)
open MarkTree (Site)
open OrderedCuts (rank Location original)

theorem old_point {t : ClockTree} (f : Frame t) (p : Position t) (x : Site t)
    (eq : site f p=site f (fixed x)) : anchor p=x := by
  induction f with
  | leaf => cases x;cases p <;> first | rfl | (rename_i x;cases x;rfl)
  | @fork l r w first last L R il ir =>
    let fr := Frame.fork w first last L R
    have leftSite (p : Position l) :
        site fr (.left p)=Site.right (Site.left (Site.left (site L p))) := by cases p <;> rfl
    have rightSite (p : Position r) :
        site fr (.right p)=Site.right (Site.left (Site.right (site R p))) := by cases p <;> rfl
    cases x with
    | left x =>
      cases p with
      | first z | last z | right z => cases eq
      | left z =>
        have localEq : site fr (.left z)=site fr (.left (fixed x)) := eq
        rw [leftSite,leftSite] at localEq
        dsimp only [fr,Frame.tree] at localEq
        rw [Site.right.injEq,Site.left.injEq,Site.left.injEq] at localEq
        exact congrArg Site.left (il _ x localEq)
    | right x =>
      cases p with
      | first z | last z | left z => cases eq
      | right z =>
        have localEq : site fr (.right z)=site fr (.right (fixed x)) := eq
        rw [rightSite,rightSite] at localEq
        dsimp only [fr,Frame.tree] at localEq
        rw [Site.right.injEq,Site.left.injEq,Site.right.injEq] at localEq
        exact congrArg Site.right (ir _ x localEq)

theorem common {T : Nat→ClockTree} (ν : ℝ) (frames : ∀i,Frame (NativeLaneAnchors.tree ν (T i)))
    (a b : Location T) (lo hi : Fin 16) (p : Position (NativeLaneAnchors.tree ν (T a.tree)))
    (source : anchor p=point ν a.site lo)
    (eq : original (⟨a.tree,site (frames a.tree) p⟩ : Location (NativeExtremeAnchors.trees' frames))=
      original (⟨b.tree,site (frames b.tree) (fixed (point ν b.site hi))⟩ : Location (NativeExtremeAnchors.trees' frames))) :
    original a=original b ∧ lo=hi := by
  obtain ⟨u,x⟩ := a
  obtain ⟨v,y⟩ := b
  obtain ⟨roots,ranks⟩ := Prod.mk.inj eq
  change u=v at roots
  subst v
  have found := old_point (frames u) p (point ν y hi) (NativeFiberJobs.rank_injective _ ranks)
  obtain ⟨same,laneEq⟩ := NativeLaneAnchors.inverse ν x y lo hi (source.symm.trans found)
  exact ⟨congrArg (fun z : Site (T u) => (u,rank z)) same,laneEq⟩

open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (Parameters geometry)
open NativeMemoryJobs (Forest Handle capacity roster enabled)
open NativeFiberJobs (Family handle)
variable {n m : Nat} {s : Fin n} {es : InputEdges n m ℝ≥0} {mask : SourceMask es s}
  (q : mask.Quotient) (p : Parameters) (D : Forest q.addresses.size)
  (δ : ℝ) (seed : Fin (capacity q D)) (inside : D.fallback.tree<D.count) (dp : 0≤δ) (large : 1≤p.guard)
  (η ν : ℝ) (np : 0<ν)
local notation "T" => NativeRoles.table (geometry q p)
local notation "first" => NativeAssignedRegularExecution.family q p D δ seed inside dp large (fun _ => 0) (fun _ => 0)
local notation "start" => NativeAssignedPromotedJobs.start q p D δ seed inside dp large
local notation "wish" => NativeAssignedPromotedJobs.targets q p D δ seed inside dp large η
local notation "frame" => NativeAssignedPromotedJobs.frames q p D δ seed inside dp large η ν
local notation "Y" => NativeAssignedPromotedJobs.family q p D δ seed inside dp large η ν np
local notation "names" => (roster q p D).filter (fun a => a.role.role.real)
local notation "tag" => handle Y T

local notation "missing" => NativeFiberJobs.source q seed
local notation "G" => geometry q p
local notation "L" => NativeAssignedRegularForest.frame D missing G δ p.guard inside dp large
local notation "loc" => NativeAssignedRegularRegistration.whereAt D.names D.fallback missing
local notation "dir" => NativeAssignedRegularRegistration.direction D.names missing
local notation "fare" => NativeAssignedRegularRegistration.allowance D.names missing T δ
local notation "scan" => NativeAssignedRegularHooks.compile D.names D.fallback missing G δ p.guard inside dp large
local notation "law" => NativeAssignedRegularHooks.valid D.names D.fallback missing G δ p.guard inside dp large
local notation "pos" => NativeAssignedRegularPayments.nonnegative D.names missing G δ dp
local notation "move" => NativeAssignedRegularPlacement.motion loc fare dir scan law pos
local notation "drop" => NativeMemoryCopies.drop
local notation "source" => fun a : Handle q D=>NativeMarkedFiberJobs.location D.count D.names D.fallback (drop a)
local notation "firstEq" => NativeAssignedRegularExecution.installed q p D δ seed inside dp large (fun _=>0) (fun _=>0)

theorem physical_eq : (first).trees=NativeExtremeAnchors.trees' L := by rw [firstEq] <;> rfl

def cast {t u : Nat→ClockTree} (eq : t=u) (x : Location t) : Location u := eq ▸ x

theorem cast_key {t u : Nat→ClockTree} (eq : t=u) (x : Location t) : original (cast eq x)=original x := by
  cases eq;rfl

def middle (a : Handle q D) : Location (first).trees :=
  cast (physical_eq q p D δ seed inside dp large).symm (NativeAssignedAnchorCoordinates.embed L (source a))

def native (a : Handle q D) :=
  NativeAssignedAnchorCoordinates.embed frame (NativeAssignedAnchorCoordinates.along ν
    (middle q p D δ seed inside dp large a) (code a))

private theorem first_projection {trees : Nat→ClockTree} (f : ∀i,Frame (trees i))
    (a b : Location trees) (r : Position (trees a.tree)) (anchored : anchor r=a.site)
    (same : (a.tree,rank (site (f a.tree) r))=original (NativeAssignedAnchorCoordinates.embed f b)) :
    original a=original b := by
  obtain ⟨i,x⟩ := a
  obtain ⟨j,y⟩ := b
  obtain ⟨home,num⟩ := Prod.mk.inj same
  change i=j at home
  subst j
  have atX:=old_point (f i) r y (NativeFiberJobs.rank_injective _ num)
  have eq : x=y := anchored.symm.trans atX
  cases eq;rfl

theorem old_source (a b : Handle q D)
    (same : original (start a)=original (middle q p D δ seed inside dp large b)) :
    original (source a)=original (source b) := by
  rw [middle,cast_key] at same
  unfold NativeAssignedPromotedJobs.start at same
  rw [firstEq] at same
  let key:=NativeAssignedRegularRegistration.key (count:=D.count) D.names (drop a)
  have old : loc key=source a := NativeAssignedRegularRegistration.old_key D.names D.fallback missing (drop a)
  exact (congrArg original old).symm.trans (first_projection L (loc key) (source b) (move key).position
    (NativeAssignedRegularGeometry.anchored (move key)) same)

theorem fixed_source (a b : Handle q D)
    (same : original (middle q p D δ seed inside dp large a)=original (middle q p D δ seed inside dp large b)) :
    original (source a)=original (source b) := by
  simp only [middle,cast_key] at same
  exact first_projection L (source a) (source b) (fixed (source a).site) (NativeScopedPlacements.old_anchor _) same

theorem named (δ : ℝ) (a b : Handle q D) (ax : enabled q p D a=true) (by_ : enabled q p D b=true)
    (same : original (source a)=original (source b)) (bank : code a=code b) : a=b := by
  apply NativeLaneIdentity.unique T δ D.names D.count D.fallback a b
    (Bool.and_eq_true_iff.mp ax).1 (Bool.and_eq_true_iff.mp by_).1 _ bank
  exact congrArg (fun x=>original (NativeRegularFiberExecution.moved T δ D.names x)) (NativeMarkedFiberJobs.key_inj D.trees same)

local notation "mid" => middle q p D δ seed inside dp large
local notation "atN" => native q p D δ seed inside dp large η ν

theorem distinct (a b : Handle q D) (ax : enabled q p D a=true) (by_ : enabled q p D b=true)
    (same : original (atN a)=original (atN b)) : a=b := by
  obtain ⟨prior,lane⟩:=common ν frame (mid a) (mid b) (code a) (code b) _
    (NativeScopedPlacements.old_anchor _) same
  exact named q p D δ a b ax by_ (fixed_source q p D δ seed inside dp large a b prior) lane

theorem inert (a b : Handle q D) (ax : enabled q p D a=true) (by_ : enabled q p D b=true)
    (same : original (NativeAssignedAnchorCoordinates.embed frame (NativeAssignedAnchorCoordinates.along ν (start a) (code a)))=
      original (atN b)) : a=b := by
  obtain ⟨prior,lane⟩:=common ν frame (start a) (mid b) (code a) (code b) _ (NativeScopedPlacements.old_anchor _) same
  exact named q p D δ a b ax by_ (old_source q p D δ seed inside dp large a b prior) lane

theorem moved (a b : Handle q D) (ax : enabled q p D a=true) (by_ : enabled q p D b=true)
    (same : original (NativeAssignedPromotedJobs.clock q p D δ seed inside dp large η ν a)=original (atN b)) : a=b := by
  let r:=NativeLaneAnchors.lift ν (wish a).position (code a)
  have src : anchor r=point ν (start a).site (code a) := by
    rw [show anchor r=point ν (anchor (wish a).position) (code a) from NativeLaneAnchors.lift_anchor ..,(wish a).source]
  obtain ⟨prior,lane⟩:=common ν frame (start a) (mid b) (code a) (code b) r src same
  exact named q p D δ a b ax by_ (old_source q p D δ seed inside dp large a b prior) lane

end UndirectedSSSP.NativeAssignedFirstFixedRoots
