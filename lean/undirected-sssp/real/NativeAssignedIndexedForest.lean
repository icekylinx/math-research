import NativeAssignedObservedForest
import NativeQuotedForestAgenda

/-! Indexed activation, minimum incoming quotes and addressed writers for
the concrete two-pass forest. The paid root is exactly the root entered by
this ordered executor, including its incoming book and recursive probes. -/
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 2000000
namespace UndirectedSSSP.NativeAssignedIndexedForest
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeGraftedClocks (Forest)
open NativeGraftedNames (Directory)
open NativeMemoryGraft (Fees)
open NativeMemoryJobs (capacity Handle)
open NativeRetimeMixedService (Offer adjacent buckets)
open NativeAssignedMixedRouting (quotes metric)
open NativePhysicalReserveTable (spare reserve)
open NativeMixedFrameBoundaries (bridges packets packetCost)
open NativeSoftBodyPacketSites (Packet)
open NativeAdjacentAllowance (bill)
open OrderedCuts (rank)
variable {n m : Nat} {s : Fin n} {es : InputEdges n m ℝ≥0} {mask : SourceMask es s} {q : mask.Quotient}
  {limit : Nat} {ε : ℝ≥0} {f : Forest (NativeGraftPhysicalRouter.canonical q limit ε)}
  {d : Directory _ f} {fees : Fees q ε} (out : NativeMemoryGraft.Output f d fees) (eps : 0<ε) (C : Nat) (cp : 0<C)
  (δ : ℝ≥0) (η : ℝ)
local notation "D" => NativePreplacementGraft.build C cp out eps
local notation "P" => NativeRadialCompiler.parameters q.addresses.size
local notation "G" => OriginalRows.graph (HardeningPipeline.edges q.numerical)
local notation "T" => NativeRoles.table (NativeGroupedSolve.geometry q P)
local notation "micro" => NativeMemoryRegistration.micro q
local notation "np" => NativeMemoryRegistration.micro_positive q
local notation "good" => NativeAssignedCalibratedJobs.roots out eps C cp
local notation "large" => NativeAssignedCalibratedJobs.guard_ok q.addresses.size
local notation "seed" => (0 : Fin (capacity q D))
local notation "first" => NativeAssignedRegularExecution.family q P D δ seed good δ.coe_nonneg large (fun _ => 0) (fun _ => 0)
local notation "frame" => NativeAssignedPromotedJobs.frames q P D δ seed good δ.coe_nonneg large η micro
local notation "Y" => NativeAssignedPromotedJobs.family q P D δ seed good δ.coe_nonneg large η micro np
local notation "label" => NativeFiberJobs.handle Y T
local notation "base" => NativeAssignedPromotedSourceBills.quote out eps C cp
local notation "rosterProgram" => NativeAssignedCalibratedJobs.program out eps C cp δ η
local notation "source" => (rosterProgram).source
local notation "offers" => NativeAssignedPhysicalOffers.inventory out eps C cp δ η
local notation "qts" => quotes Y T source base offers
local notation "dist" => metric Y T source base offers
local notation "fare" => fun a b => (adjacent base (buckets offers) a b).amount
open ClosedPhysicalRoot (Book)
local notation "H" => Handle q D
local notation "pool" => List.finRange f.roots.size
local notation "office" => NativeFiberJobs.bank Y T
local notation "credit" => NativeAssignedOuterForest.credit out eps C cp δ η
local notation "config" => NativeAssignedPhysicalOffers.compile out eps C cp δ η

local notation "addresses" => NativeCopiedForest.rootTable source (rosterProgram).placement
local notation "R" => NativeCopiedReceipts.compiled rosterProgram
local notation "owner" => NativeSoftBodyMemory.owner T
local notation "baseIndex" => NativeSoftBodyBusiness.build R owner
local notation "E" => NativeAssignedObservedForest.Entry out eps C cp δ η
local notation "slots" => NativeAssignedRootMemory.slots out eps C cp δ η
local notation "locations" => NativeAssignedRootMemory.location out eps C cp δ η
local notation "executable" => NativeAssignedRootMemory.execute out eps C cp δ η
local notation "task" => NativeAssignedRootMemory.job out eps C cp δ η
local notation "extent" => 8*q.addresses.size*(2*capacity q D)

structure Prepared where
  root : Fin f.roots.size
  sites : WindowExhaustion.Sites H
  issued : office root=some sites
  writer : IndexedNativeCalendar.Dispatch (locations root).ports R extent (R).batches.length

local notation "Pr" => Prepared out eps C cp δ η

def compile : Fin f.roots.size→Option Pr :=
  let shared := NativeCopiedForest.prepare source T (rosterProgram).placement R
  fun i => match eq : office i with
  | none => none
  | some sites => some ⟨i,sites,eq,NativeCopiedForest.writer shared (locations i).ports (fun _ => rfl)⟩

theorem root_eq {i : Fin f.roots.size} {pr : Pr} (hit : compile out eps C cp δ η i=some pr) : pr.root=i := by
  unfold compile at hit
  split at hit
  · contradiction
  · cases Option.some.inj hit;rfl

structure Opened where
  receipt : E
  book : Book H H
  exact_ : book=NativeAssignedObservedForest.after out eps C cp δ η receipt

local notation "Record" => Opened out eps C cp δ η

def spec : NativeCappedRootAgenda.Spec H H Pr (Fin f.roots.size) Record f.roots.size :=
  ⟨(·.root),id,(·.receipt.root),(·.receipt.before),(·.book),fun b => PhysicalBusiness.Sound G q.source NativeCopiedRows.Copy.site b.physical⟩

def enter (compare : DecidableLE ℝ) (bodies : NativeSoftBodyBusiness.Index R owner) (same : bodies=baseIndex) :
    NativeCappedObserverAgenda.Open (spec out eps C cp δ η) (rosterProgram).seeds (fun (_ : Unit) _ => True) addresses := by
  intro pr b index _ valid _ enabled sound
  let i := pr.root
  let job := task i pr.sites pr.issued
  let loc := locations i
  let bank := slots i
  let code := config i
  let family := NativeSoftBodyBusiness.atSite loc R bodies owner
  let vis : NativeCappedKernel.Visitor H H job.tree _ := fun x =>
    NativeCappedIndexedJob.visitor bank loc (NativeSoftBodyIndexedRoots.writer (rows:=R) (family:=family x) rfl pr.writer) x
  let read := IndexedRootForest.quoted compare addresses index job b
  let win := ArchiveRoot.extrema job.handles read
  let start := NativeColdPhysical.mount bank (NativePhysicalCalendar.initial (tree:=job.tree) b read win.1)
  let result := NativeCappedKernel.begin bank code.leaders vis code.program win.1 ⟨win.2,true⟩ start
  have visitor : vis=NativeObservedWaitingExecution.visitor bank loc (NativeSoftBodyBusiness.atSite loc R baseIndex owner) := by
    subst bodies
    funext x
    exact congrFun (NativeCappedIndexedJob.visitor_exact bank loc
      (NativeSoftBodyIndexedRoots.writer (rows:=R) (family:=family x) rfl pr.writer)) x
  let e : E := ⟨i,pr.sites,pr.issued,b,enabled⟩
  have exact_ : result.1.store.machine.body=NativeAssignedObservedForest.after out eps C cp δ η e := by
    dsimp only [result,start,win]
    rw [visitor,show read=job.quote b from IndexedRootForest.quoted_exact compare addresses index job b valid]
    rfl
  let recd : Record := ⟨e,result.1.store.machine.body,exact_⟩
  refine ⟨recd,(),rfl,rfl,?_,trivial,?_⟩
  · change NativePatchedForest.Segment addresses b recd.book
    rw [recd.exact_]
    exact (NativeAssignedRootMemory.segment out eps C cp δ η i pr.sites pr.issued b).1
  · change PhysicalBusiness.Sound G q.source NativeCopiedRows.Copy.site recd.book.physical
    rw [recd.exact_]
    exact (NativeAssignedRootMemory.archive out eps C cp δ η i pr.sites pr.issued b sound).sound

local notation "prepared" => (pool).filterMap (compile out eps C cp δ η)
def run (compare : DecidableLE ℝ) :=
  let b := GraphForest.initial (A:=H) source
  let index := NativeArchiveIndex.empty f.roots.size extent
  NativeCappedObserverAgenda.run (spec out eps C cp δ η) (rosterProgram).seeds (fun (_ : Unit) _ => True) addresses compare
    (enter out eps C cp δ η compare baseIndex rfl) prepared b index ()
    ⟨NativeArchiveIndex.empty_agrees _,fun _ h => by cases h⟩ trivial (fun _ h => by cases h)
    (PhysicalBusiness.initial_sound G q.source NativeCopiedRows.Copy.site source rfl)

local notation "measured" => fun e : Record => NativeAssignedObservedForest.probes out eps C cp δ η e.receipt

def failures (compare : DecidableLE ℝ) := (((run out eps C cp δ η compare).opened).map measured).sum

private theorem traced {xs b log last}
    (tr : NativeCappedRootAgenda.Trace (spec out eps C cp δ η) (rosterProgram).seeds xs b log last) :
    ((log.map measured).sum:ℝ)≤(xs.map credit).sum := by
  induction tr with
  | nil => simp
  | skip j _ _ ih =>
    exact ih.trans (le_add_of_nonneg_left (NativeAssignedRootMemory.credit_nonneg out eps C cp δ η j))
  | step e _ ih =>
    have billed := NativeAssignedRootMemory.root out eps C cp δ η e.receipt.root e.receipt.sites e.receipt.registered e.receipt.before
    change ((measured) e:ℝ)≤credit e.receipt.root at billed
    simp only [List.map_cons,List.sum_cons,Nat.cast_add]
    exact add_le_add billed ih

theorem paid (compare : DecidableLE ℝ) : (failures out eps C cp δ η compare:ℝ)≤((pool).map credit).sum := by
  have bounded := traced out eps C cp δ η (run out eps C cp δ η compare).trace
  have per (xs : List (Fin f.roots.size)) :
      (((xs.filterMap (compile out eps C cp δ η)).map (·.root)).map credit).sum≤(xs.map credit).sum := by
    induction xs with
    | nil => rfl
    | cons i xs ih =>
      cases eq : compile out eps C cp δ η i with
      | none =>
        simp only [List.filterMap_cons,eq,List.map_cons,List.sum_cons]
        exact ih.trans (le_add_of_nonneg_left (NativeAssignedRootMemory.credit_nonneg out eps C cp δ η i))
      | some pr =>
        simp only [List.filterMap_cons,eq,List.map_cons,List.sum_cons,root_eq out eps C cp δ η eq]
        exact add_le_add le_rfl ih
  exact bounded.trans (per pool)

variable (q0 : mask.Quotient) (limit0 : Nat) (ε0 : ℝ≥0) (eps0 : 0<ε0)
local notation "F" => NativeGraftedClocks.run q0 limit0 ε0
local notation "built" => NativeMemoryGraft.compile F (NativeGraftedNames.build F) (NativeMemoryGraft.prices q0 ε0)

theorem input (compare : DecidableLE ℝ) : (failures built eps0 C cp δ η compare:ℝ)≤
    70*((95872*q0.addresses.size:Nat):ℝ)+48*(((List.finRange (F).roots.size).map
      (NativeAssignedOwnedForest.roads built eps0 C cp δ η)).sum+
      4*NativeAssignedHostLedger.congestion built eps0 C cp δ η*
        ((3+4*(C:ℝ)*(1+335/(ε0:ℝ)))*(129*q0.addresses.size:Nat))) :=
  (paid built eps0 C cp δ η compare).trans (NativeAssignedHostLedger.input C cp δ η q0 limit0 ε0 eps0)

end UndirectedSSSP.NativeAssignedIndexedForest
