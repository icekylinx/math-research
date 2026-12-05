import NativeAssignedResidentCrossingBudget
import NativeAssignedFirstHostPorts
import NativeAssignedMountedPivots

/-! Count first-pass packet crossings after the second pass is projected to
its physically fixed leaves. The two distinct port regions of a native fork
are each contiguous in the full sixteen-lane tree. The counters inspect
the complete sparse edge list with its repeated occurrence IDs. -/
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 3000000
namespace UndirectedSSSP.NativeAssignedFirstCrossingBudget
open scoped NNReal BigOperators
open NativeCappedForest (ClockTree)
open NativeRegularExtremes (Frame)
open NativeSoftBodyPacketSites (Packet container)
open NativePhysicalExtremes (Position)
open NativeGraftPacketHosts (host)
open AffordablePlacement (Container)
open MarkTree (Site)
open NativeAdjacentBoundaries (edges)

def zoom (ν : ℝ) : {t : ClockTree}→Container t→Container (NativeLaneAnchors.tree ν t)
  | _,.here => .here
  | .join _ w _,.left c => .left (zoom (min ν w) c)
  | .join _ w _,.right c => .right (zoom (min ν w) c)

theorem zoom_holds (ν : ℝ) {t : ClockTree} (c : Container t) (x : Site t) (k : Fin 16) :
    (zoom ν c).Holds (NativeLaneAnchors.point ν x k) ↔ c.Holds x := by
  induction c generalizing ν with
  | here => rfl
  | left c ih | right c ih => cases x <;> first | apply ih | rfl

theorem owner {t : ClockTree} (p : Packet t) (r : Position t)
    (atPort : r.tick=NativeSoftBodyPacketSites.tick p) : r.container=host p := by
  induction p with
  | @first l r w =>
    cases ‹Position (.join l w r)› with
    | first => rfl
    | last => rfl
    | left x => change x.tick+1=0 at atPort;omega
    | right x => change x.tick+AffordablePlacement.span l+2=0 at atPort;omega
  | @last l r w =>
    cases ‹Position (.join l w r)› with
    | first => rfl
    | last => rfl
    | left x => have := x.fits;simp only [NativeSoftBodyPacketSites.tick,Position.tick,AffordablePlacement.span] at atPort;omega
    | right x => have := x.fits;simp only [NativeSoftBodyPacketSites.tick,Position.tick,AffordablePlacement.span] at atPort;omega
  | @left l r w p ih =>
    cases ‹Position (.join l w r)› with
    | first => change 0=NativeSoftBodyPacketSites.tick p+1 at atPort;omega
    | last => have := NativeSoftBodyPacketSites.bound p;simp only [NativeSoftBodyPacketSites.tick,Position.tick,AffordablePlacement.span] at atPort;omega
    | left x => exact congrArg Container.left (ih x (Nat.add_right_cancel atPort))
    | right x => have := NativeSoftBodyPacketSites.bound p;simp only [NativeSoftBodyPacketSites.tick,Position.tick] at atPort;omega
  | @right l r w p ih =>
    cases ‹Position (.join l w r)› with
    | first => change 0=NativeSoftBodyPacketSites.tick p+AffordablePlacement.span l+2 at atPort;omega
    | last => have := NativeSoftBodyPacketSites.bound p;simp only [NativeSoftBodyPacketSites.tick,Position.tick,AffordablePlacement.span] at atPort;omega
    | left x => have := x.fits;simp only [NativeSoftBodyPacketSites.tick,Position.tick] at atPort;omega
    | right x => exact congrArg Container.right (ih x (Nat.add_right_cancel (Nat.add_right_cancel atPort)))

def ports : {t : ClockTree}→Container t→List (Packet t)
  | .vertex _,.here => []
  | .join ..,.here => [.first,.last]
  | _,.left c => (ports c).map NativeGroupCuts.Group.left
  | _,.right c => (ports c).map NativeGroupCuts.Group.right

theorem listed (p : Packet t) : p∈ports (host p) := by
  induction p with
  | first | last => simp [ports,host]
  | left p ih => exact List.mem_map.mpr ⟨p,ih,rfl⟩
  | right p ih => exact List.mem_map.mpr ⟨p,ih,rfl⟩

theorem atMostTwo {t : ClockTree} (c : Container t) : (ports c).length≤2 := by
  induction c with
  | @here t => cases t <;> simp [ports]
  | left _ ih | right _ ih => simpa only [ports,List.length_map] using ih

def crossed {t : ClockTree} (f : Frame t) (ν : ℝ) (page : Site (NativeLaneAnchors.tree ν f.tree)→Option A)
    (p : Packet t) :=
  let boundary := zoom ν (container f p)
  (edges (NativeLaneAnchors.tree ν f.tree) (NativeAssignedAnchorShortcuts.dated page)).countP fun e =>
    NativeAssignedPacketSeams.bit boundary e.2.1.1!=NativeAssignedPacketSeams.bit boundary e.2.2.1

theorem crossing {t : ClockTree} (f : Frame t) (ν : ℝ) (page : Site (NativeLaneAnchors.tree ν f.tree)→Option A)
    (p : Packet t) : crossed f ν page p≤2 :=
  NativeAssignedPacketSeams.dated_crossings (zoom ν (container f p)) page

def visits {t : ClockTree} (f : Frame t) (ν : ℝ) (page : Site (NativeLaneAnchors.tree ν f.tree)→Option A)
    (rows : List (Position t)) (c : Container t) : Nat := by
  classical
  exact if 0<c.height ∧ ∃p∈rows,p.container=c
    then ((ports c).map (crossed f ν page)).sum else 0

theorem four {t : ClockTree} (f : Frame t) (ν : ℝ) (page : Site (NativeLaneAnchors.tree ν f.tree)→Option A)
    (rows : List (Position t)) (c : Container t) : visits f ν page rows c≤4 := by
  classical
  have sum (xs : List (Packet t)) : (xs.map (crossed f ν page)).sum≤2*xs.length := by
    induction xs with
    | nil => simp
    | cons p ps ih =>
      have one := crossing f ν page p
      simp only [List.map_cons,List.sum_cons,List.length_cons]
      omega
  have size := atMostTwo c
  have counted := sum (ports c)
  unfold visits
  split <;> omega

theorem paid_at {t : ClockTree} (f : Frame t) (ν : ℝ) (page : Site (NativeLaneAnchors.tree ν f.tree)→Option A)
    (rows : List (Position t)) (p : Packet t) (resident : Position t) (issued : resident∈rows)
    (named : resident.container=host p) (positive : 0<(host p).height) :
    crossed f ν page p≤visits f ν page rows (host p) := by
  classical
  rw [visits,if_pos ⟨positive,resident,issued,named⟩]
  exact List.single_le_sum (fun a _ => Nat.zero_le a) (List.mem_map.mpr ⟨p,listed p,rfl⟩)

theorem physical {t : ClockTree} (f : Frame t) (ν : ℝ) (page : Site (NativeLaneAnchors.tree ν f.tree)→Option A)
    (rows : List (Position t)) (p : Packet t) (r : Position t) (issued : r∈rows) (k : Fin 16)
    (present : (zoom ν (container f p)).Holds (NativeLaneAnchors.point ν (NativePhysicalExtremes.site f r) k))
    (positive : 0<(host p).height) : crossed f ν page p≤visits f ν page rows (host p) := by
  have held := (zoom_holds _ _ _ _).mp present
  exact paid_at _ _ _ _ _ r issued (owner p r ((NativeSoftBodyPacketSites.contains p f r).mp held)) positive

open ExecutableFrontend (InputEdges SourceMask)
open NativeGraftedNames (Directory)
open NativeMemoryGraft (Fees)
open NativeGraftedClocks (Forest)
open NativeMemoryJobs (Handle)
variable {n m : Nat} {s : Fin n} {es : InputEdges n m ℝ≥0} {mask : SourceMask es s} {q : mask.Quotient}
  {limit : Nat} {ε : ℝ≥0} {f : Forest (NativeGraftPhysicalRouter.canonical q limit ε)}
  {d : Directory _ f} {fees : Fees q ε} (out : NativeMemoryGraft.Output f d fees) (eps : 0<ε)
  (C : Nat) (cp : 0<C) (δ : ℝ≥0) (η : ℝ)
local notation "D" => NativePreplacementGraft.build C cp out eps
local notation "A" => Handle q D
local notation "P" => NativeRadialCompiler.parameters q.addresses.size
local notation "micro" => NativeMemoryRegistration.micro q
local notation "pos" => NativeMemoryRegistration.micro_positive q
local notation "valid" => NativeAssignedCalibratedJobs.roots out eps C cp
local notation "guard" => NativeAssignedCalibratedJobs.guard_ok q.addresses.size
local notation "before" => NativeAssignedRegularExecution.family q P D δ 0 valid δ.coe_nonneg guard (fun _=>0) (fun _=>0)
local notation "lanes" => fun i=>NativeLaneAnchors.tree micro ((before).trees i)
local notation "frame" => NativeAssignedPromotedJobs.frames q P D δ 0 valid δ.coe_nonneg guard η micro
local notation "Y" => NativeAssignedPromotedJobs.family q P D δ 0 valid δ.coe_nonneg guard η micro pos
local notation "page" => NativeAssignedInertAnchors.expanded q P D δ 0 valid δ.coe_nonneg guard η micro pos

local notation "missing" => NativeFiberJobs.source q (0 : Fin (NativeMemoryJobs.capacity q D))
local notation "G" => NativeGroupedSolve.geometry q P
local notation "T" => NativeRoles.table G
local notation "firstFrame" => NativeAssignedRegularForest.frame D missing G (δ : ℝ) (P).guard valid δ.coe_nonneg guard
local notation "loc" => NativeAssignedRegularRegistration.whereAt (D).names (D).fallback missing
local notation "price" => NativeAssignedRegularRegistration.allowance (D).names missing T (δ : ℝ)
local notation "dir" => NativeAssignedRegularRegistration.direction (D).names missing
local notation "run_" => NativeAssignedRegularHooks.compile (D).names (D).fallback missing G (δ : ℝ) (P).guard valid δ.coe_nonneg guard
local notation "law" => NativeAssignedRegularHooks.valid (D).names (D).fallback missing G (δ : ℝ) (P).guard valid δ.coe_nonneg guard
local notation "nn" => NativeAssignedRegularPayments.nonnegative (D).names missing G (δ : ℝ) δ.coe_nonneg
local notation "where_" => NativeAssignedRegularWords.position loc price dir run_ law nn
local notation "H" => NativeAssignedExteriorClassCharges.hostType out eps C cp
local notation "issued" => fun (i : Fin f.roots.size) => (NativeAssignedRegularForest.localRows D missing i).map where_

def originalPage (i : Fin f.roots.size) (x : Site (NativeLaneAnchors.tree micro (firstFrame i.val).tree)) :
    Option (Nat×A) :=
  let treeEq : (firstFrame i.val).tree=(before).trees i.val := by rw [NativeAssignedRegularExecution.installed];rfl
  NativeAssignedPivotBoundaries.base (frame i.val) (NativeAssignedPivotSheets.tagged 0 (page i))
    (congrArg (NativeLaneAnchors.tree micro) treeEq ▸ x)

def events (h : H) :=
  visits (firstFrame h.1.val) micro (originalPage out eps C cp δ η h.1) (issued h.1) h.2

theorem normalized (h : H) (active : 0<events out eps C cp δ η h) :
    NativePlateauHosts.promote h.2=h.2 := by
  classical
  unfold events visits at active
  split at active
  next yes =>
    obtain ⟨positive,p,hit,eq⟩ := yes
    obtain zero|kept := NativeAssignedFirstHostPorts.registered D missing G (δ : ℝ) (P).guard valid δ.coe_nonneg guard h.1 p hit
    · exact ((ne_of_gt positive) (eq ▸ zero)).elim
    · rw [←eq]
      exact kept.1
  next => omega

theorem input :
    (ε:ℝ)*NativeAssignedResidentCrossingBudget.weighted out eps C cp (events out eps C cp δ η)≤
      6914400*(q.addresses.size:ℝ) := by
  have actual := NativeAssignedResidentCrossingBudget.measured out eps C cp (events out eps C cp δ η) 4
    (fun h=>four _ _ _ _ _) (normalized out eps C cp δ η)
  simpa only [Nat.cast_ofNat,show (1728600:ℝ)*4=6914400 by norm_num] using actual

theorem both :
    (ε:ℝ)*(NativeAssignedResidentCrossingBudget.weighted out eps C cp (events out eps C cp δ η)+
      NativeAssignedResidentCrossingBudget.total out eps C cp δ η)≤13828800*(q.addresses.size:ℝ) := by
  rw [mul_add]
  linarith only [input out eps C cp δ η,NativeAssignedResidentCrossingBudget.input out eps C cp δ η]

/-- Combine both real crossing streams with the second-pass internal walks. -/
theorem with_second_packets :
    (ε:ℝ)*(NativeAssignedResidentCrossingBudget.weighted out eps C cp (events out eps C cp δ η)+
      NativeAssignedResidentCrossingBudget.total out eps C cp δ η+
      ∑h∈NativeAssignedResidentCrossingBudget.slots out eps C cp,NativeAssignedResidentCrossingBudget.internal out eps C cp δ η h)≤
      17286000*(q.addresses.size:ℝ) := by
  rw [mul_add]
  linarith only [both out eps C cp δ η,NativeAssignedResidentCrossingBudget.internal_input out eps C cp δ η]

end UndirectedSSSP.NativeAssignedFirstCrossingBudget
