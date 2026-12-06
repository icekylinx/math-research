import NativeAssignedPromotedJobs
import NativePreplacementTargetOwners

/-! Identify the old preplacement container of an actual positive
promoted request in the assigned-LCA job. Across its complete
source-ordered roster, this owner issues at most its two exterior ticks. -/
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1900000
namespace UndirectedSSSP.NativeAssignedPromotedOwners
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (Parameters geometry)
open NativeMemoryJobs (Forest Handle)
open NativeMarkedFiberJobs (slots)
open NativeCappedForest (ClockTree)
open NativeRegularExtremes (Frame)
open NativePhysicalExtremes (Position)
open NativePlateauHosts (promote)
open NativePlateauFrameHosts (Flat lift)
open NativePromotedMemoryPlan (side laneNode)
open AffordablePlacement (Container front rear)

def rise {t u : ClockTree} (f : Frame t) (eq : u=f.tree) (c : Container t) : Container u := eq.symm ▸ lift f c

private theorem lifted {t u : ClockTree} (f : Frame t) (flat : Flat f) (eq : u=f.tree) (d : Container u) (pos : 0<d.height) :
    ∃c : Container t,c.height=d.height ∧ promote d=rise f eq c := by
  cases eq
  obtain ⟨b,same,atB⟩ := NativePlateauFrameHosts.origin f flat d pos
  exact ⟨promote b,(NativePlateauHosts.retained b).trans same.symm,atB⟩

private theorem transported {trees : Nat→ClockTree} {i j : Nat} (h : i=j)
    (c : Container (trees i)) (d : Container (trees j)) (eq : h ▸ c=d) (dir : Bool) (ν : ℝ) :
    (if dir then front (laneNode ν c) else rear (laneNode ν c))=(if dir then front (laneNode ν d) else rear (laneNode ν d)) := by
  cases h;cases eq;rfl

variable {n m : Nat} {s : Fin n} {es : InputEdges n m ℝ≥0} {mask : SourceMask es s}
  (q : mask.Quotient) (p : Parameters) (D : Forest q.addresses.size)
  (δ : ℝ) (seed : Fin (slots D.count D.names)) (inside : D.fallback.tree<D.count) (dp : 0≤δ) (large : 1≤p.guard)
  (η ν : ℝ)
local notation "G" => geometry q p
local notation "missing" => NativeFiberJobs.source q seed
local notation "frames" => NativeAssignedRegularForest.frame D missing G δ p.guard inside dp large
local notation "first" => NativeAssignedRegularExecution.family q p D δ seed inside dp large (fun _ => 0) (fun _ => 0)
local notation "sourceAt" => NativeAssignedPromotedJobs.start q p D δ seed inside dp large
local notation "raw" => NativeAssignedPromotedJobs.sparse q p D δ seed inside dp large η
local notation "req" => NativeAssignedPromotedJobs.request q p D δ seed inside dp large η ν

theorem fitted (i : Nat) : (first).trees i=(frames i).tree :=
  congrFun (NativeAssignedRegularExecution.tree_eq q p D δ seed inside dp large) i

def host (i : Nat) (c : Container (D.trees i)) := rise (frames i) (fitted q p D δ seed inside dp large i) c
local notation "mapped" => host q p D δ seed inside dp large

def Owns (i : Nat) (c : Container (D.trees i)) (a : Handle q D) : Prop :=
  (side (raw a).position).isSome=true ∧
    ∃same : (sourceAt a).tree=i,same ▸ promote (raw a).position.container=mapped i c

theorem origin (a : Handle q D) (pos : 0<(raw a).position.container.height) (moved : (side (raw a).position).isSome=true) :
    ∃c : Container (D.trees (sourceAt a).tree),c.height=(raw a).position.container.height ∧
      Owns q p D δ seed inside dp large η (sourceAt a).tree c a := by
  let i := (sourceAt a).tree
  have flat : Flat (frames i) := by
    rw [NativeAssignedRegularCoverage.frame_exact q p D δ seed inside dp large i]
    exact NativePlateauFrameHosts.assembled _ _
  obtain ⟨c,same,atC⟩ := lifted (frames i) flat (fitted q p D δ seed inside dp large i) (raw a).position.container pos
  exact ⟨c,same,moved,rfl,atC⟩

theorem tick (i : Nat) (c : Container (D.trees i)) (a : Handle q D) (owns : Owns q p D δ seed inside dp large η i c a) :
    (req a).position.tick=front (laneNode ν (mapped i c)) ∨ (req a).position.tick=rear (laneNode ν (mapped i c)) := by
  obtain ⟨moved,same,located⟩ := owns
  obtain ⟨dir,on⟩ := Option.isSome_iff_exists.mp moved
  have emitted : (req a).position.tick=if dir then front (laneNode ν (promote (raw a).position.container))
      else rear (laneNode ν (promote (raw a).position.container)) := by
    change (NativeLaneAnchors.lift ν (NativePromotedMemoryPlan.target _).position _).tick=_
    rw [NativePromotedMemoryPlan.target_position]
    exact NativePromotedMemoryPlan.tick _ dir on ν (NativeLaneAnchors.code a)
  have fixed := emitted.trans (transported (trees:=(first).trees) same _ _ located dir ν)
  cases dir <;> simp_all

def ticks (i : Nat) (c : Container (D.trees i)) : Finset Nat := by
  classical
  exact (((NativeMemoryJobs.orderedRoster q p D).filter (fun a => decide (Owns q p D δ seed inside dp large η i c a))).map
    (fun a => (req a).position.tick)).toFinset

theorem multiplicity (i : Nat) (c : Container (D.trees i)) : (ticks q p D δ seed inside dp large η ν i c).card≤2 := by
  classical
  let k := laneNode ν (mapped i c)
  have incl : ticks q p D δ seed inside dp large η ν i c⊆({front k,rear k} : Finset Nat) := by
    intro x listed
    obtain ⟨a,h,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp listed)
    rcases tick q p D δ seed inside dp large η ν i c a (of_decide_eq_true (List.mem_filter.mp h).2) with atF|atR
    · simp [k,atF]
    · simp [k,atR]
  exact (Finset.card_le_card incl).trans (Finset.card_le_two ..)

section Calibrated
open NativeShadowSeeds (back)
open NativeVariableCenters (Prepared)
variable {limit : Nat} {prep : Prepared q (NativeShadowSeeds.seed q limit) (back q limit)} {idx : NativeAtomCapIndex.Compiled q limit}
  {ε : ℝ≥0} {b : NativeAtomBank.Bank q limit prep idx ε}
  {f : NativeGraftedClocks.Forest b} {d : NativeGraftedNames.Directory b f} {fees : NativeMemoryGraft.Fees q ε}
  (out : NativeMemoryGraft.Output f d fees) (eps : 0<ε) (C : Nat) (cp : 0<C)
local notation "calibrated" => NativePreplacementGraft.build C cp out eps
local notation "params" => NativeRadialCompiler.parameters q.addresses.size
variable (sourceSlot : Fin (slots (NativePreplacementGraft.build C cp out eps).count (NativePreplacementGraft.build C cp out eps).names)) (validRoot : (NativePreplacementGraft.build C cp out eps).fallback.tree<(NativePreplacementGraft.build C cp out eps).count)
  (guard : 1≤(NativeRadialCompiler.parameters q.addresses.size).guard)
local notation "target" => NativeAssignedPromotedJobs.sparse q params calibrated δ sourceSlot validRoot dp guard η
local notation "starting" => NativeAssignedPromotedJobs.start q params calibrated δ sourceSlot validRoot dp guard

theorem calibrated_owner (a : Handle q calibrated) (member : a∈NativeMemoryJobs.orderedRoster q params calibrated)
    (positive : 0<(target a).position.container.height) (moved : (side (target a).position).isSome=true) :
    let w := (target a).position.container.height
    ∃i : Fin f.roots.size,∃c : Container ((calibrated).trees i.val),c.height=w ∧
      Owns q params calibrated δ sourceSlot validRoot dp guard η i.val c a ∧
      (ticks q params calibrated δ sourceSlot validRoot dp guard η ν i.val c).card≤2 ∧
      (NativePreplacementTargetOwners.Single (f:=f) (fees:=fees) C cp i w ∨ NativePreplacementShellOwners.Paid b C cp w) := by
  intro w
  let root := (starting a).tree
  obtain ⟨c,fee,owner⟩ := origin q params calibrated δ sourceSlot validRoot dp guard η a positive moved
  have on := ((NativeMemoryJobs.roster_exact q params calibrated a).mp ((NativeMemoryJobs.orderedRoster_members ..).mp member)).2
  let i : Fin f.roots.size := ⟨root,NativeAssignedPromotedJobs.root_valid q params calibrated δ sourceSlot validRoot dp guard a on⟩
  refine ⟨i,c,fee,owner,multiplicity q params calibrated δ sourceSlot validRoot dp guard η ν i.val c,?_⟩
  have eq : c.height=w := fee
  rw [←eq]
  exact NativePreplacementTargetOwners.preplacement out eps C cp i c (fee ▸ positive)

end Calibrated
end UndirectedSSSP.NativeAssignedPromotedOwners
