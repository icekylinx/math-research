import NativeAssignedPromotedJobs
import NativeMixedFrameBoundaries

/-! The two-pass assigned/promoted job pays one exact physical unit in
each of its real packet boundary terms. Consequently its complete
adjacent bill is the sum of the actual join seams and one weighted
adjacent span for each front and rear packet. -/
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1700000
namespace UndirectedSSSP.NativeAssignedPromotedPackets
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (Parameters geometry)
open NativeMemoryJobs (Forest Handle roster_exact orderedRoster_members)
open NativeMarkedFiberJobs (slots)
open NativeSoftBodyPacketSites (Packet container)
open NativeLaneForest (Request localRows)
open NativeCappedForest (ClockTree)
open NativePhysicalReserveTable (subtree embed)
open NativeAdjacentBoundaries (edges)
open NativeReserveMetricBounds (span names)
open NativeGraftPacketHosts (host)
open NativePhysicalExtremes (site)
open NativeScopedPlacements (anchor)
open MarkTree (Site)
open OrderedCuts (original rank)

private theorem emit {trees : Nat→ClockTree} (n : Nat) (ν : ℝ) (xs : List (Request trees)) (r : Request trees)
    (listed : r∈xs) (i : Fin n) (z : Site (NativePassiveForest.frames ν n xs i.val).tree)
    (atZ : original (NativePassiveForest.physical ν n xs r)=(i.val,rank z))
    (real : NativePassiveForest.virtual (rank (anchor r.position))=false) :
    ∃x∈localRows n xs i.val,site (NativePassiveForest.frames ν n xs i.val) x=z ∧ NativePassiveForest.virtual (rank (anchor x))=false := by
  obtain ⟨j,x⟩ := r
  obtain ⟨eq,coords⟩ := Prod.mk.inj atZ
  change j=i.val at eq
  subst j
  exact ⟨x,NativeLaneForest.localRows_mem n xs ⟨_,x⟩ listed i.isLt,NativeFiberJobs.rank_injective _ coords,real⟩

variable {n m : Nat} {s : Fin n} {es : InputEdges n m ℝ≥0} {mask : SourceMask es s}
  (q : mask.Quotient) (p : Parameters) (D : Forest q.addresses.size)
  (δ : ℝ) (seed : Fin (slots D.count D.names)) (inside : D.fallback.tree<D.count) (dp : 0≤δ) (large : 1≤p.guard)
  (η ν : ℝ) (np : 0<ν)
local notation "T" => NativeRoles.table (geometry q p)
local notation "first" => NativeAssignedRegularExecution.family q p D δ seed inside dp large (fun _ => 0) (fun _ => 0)
local notation "sourceAt" => NativeAssignedPromotedJobs.start q p D δ seed inside dp large
local notation "wish" => NativeAssignedPromotedJobs.targets q p D δ seed inside dp large η
local notation "req" => NativeAssignedPromotedJobs.request q p D δ seed inside dp large η ν
local notation "pool" => NativeAssignedPromotedJobs.requests q p D δ seed inside dp large η ν
local notation "physical" => NativeAssignedPromotedJobs.frames q p D δ seed inside dp large η ν
local notation "Y" => NativeAssignedPromotedJobs.family q p D δ seed inside dp large η ν np
local notation "label" => NativeFiberJobs.handle Y T
local notation "stage" => NativeFiberJobs.raw q p Y δ (NativeMemoryCopies.pack seed 0)

theorem issued (i : Fin D.count) (z : Site (physical i.val).tree) (a : Handle q D) (found : label i z=some a) :
    ∃x∈localRows D.count pool i.val,site (physical i.val) x=z ∧ NativePassiveForest.virtual (rank (anchor x))=false := by
  obtain ⟨_,on,priced,point⟩ := (NativeFiberJobs.handle_iff ..).mp found
  obtain ⟨real,ticket⟩ := Bool.and_eq_true_iff.mp priced
  have listed := (orderedRoster_members q p D a).mpr ((roster_exact q p D a).mpr
    ⟨(NativeRoles.ticket_iff ..).mpr (List.contains_iff_mem.mp ticket),on⟩)
  apply emit D.count ν pool (req a) (List.mem_map_of_mem listed) i z point
  have addr := congrArg Prod.snd (NativeLaneForest.request_key ν sourceAt wish a)
  change rank (anchor (req a).position)=_ at addr
  rw [addr,NativePassiveForest.virtual_code,real]
  rfl

theorem unit (i : Fin D.count) (packet : Packet (NativeLaneAnchors.tree ν ((first).trees i.val))) (e)
    (on : e∈edges (subtree (container (physical i.val) packet)) (label i ∘ embed (container (physical i.val) packet))) :
    e.1=(host packet).height := by
  apply NativePacketUnitBills.price ν packet _ _ _ _ e on
  intro z a found
  obtain ⟨x,_,atZ,real⟩ := issued q p D δ seed inside dp large η ν np i z a found
  exact ⟨x,atZ,real⟩

variable (fare : Handle q D→Handle q D→ℝ≥0)

def weighted (i : Fin D.count) (packet : Packet (NativeLaneAnchors.tree ν ((first).trees i.val))) : ℝ :=
  let node := container (physical i.val) packet
  (span fare (names (subtree node) (label i ∘ embed node)):ℝ)/(host packet).height

theorem exact_packet (i : Fin D.count) (packet : Packet (NativeLaneAnchors.tree ν ((first).trees i.val))) :
    NativeMixedFrameBoundaries.packetCost fare (physical i.val) (label i) packet=
      weighted q p D δ seed inside dp large η ν np fare i packet := by
  let node := container (physical i.val) packet
  let tag := label i ∘ embed node
  let xs := edges (subtree node) tag
  let w := (host packet).height
  have same : xs.map (fun e => (fare e.2.1 e.2.2:ℝ)/e.1)=xs.map (fun e => (fare e.2.1 e.2.2:ℝ)/w) :=
    List.map_congr_left fun e h => by rw [unit q p D δ seed inside dp large η ν np i packet e h]
  have dist : (xs.map (fun e => (fare e.2.1 e.2.2:ℝ)/w)).sum=((xs.map (fun e => fare e.2.1 e.2.2)).sum:ℝ)/w := by
    induction xs with
    | nil => simp
    | cons e es ih => simp only [List.map_cons,List.sum_cons,NNReal.coe_add,add_div,ih]
  exact (congrArg List.sum same).trans (dist.trans (congrArg (fun d : ℝ≥0 => (d:ℝ)/w)
    (NativeAdjacentBoundaries.total fare (subtree node) tag)))

theorem bill (j : NativeCopiedForest.Job q.addresses.size (2*NativeMemoryJobs.capacity q D) D.count) (listed : j∈(stage).jobs) :
    NativeAdjacentAllowance.bill fare j.original.tree j.original.location.handle=
      NativeMixedFrameBoundaries.bridges fare (physical j.root.val) (label j.root)+
      ((NativeMixedFrameBoundaries.packets _).map (weighted q p D δ seed inside dp large η ν np fare j.root)).sum := by
  obtain ⟨i,_,read⟩ := List.mem_filterMap.mp listed
  obtain ⟨sites,h,rfl⟩ := (NativeFiberJobs.shape ..).mp read
  apply (NativeMixedFrameBoundaries.split fare (physical i.val) (label i)).trans
  congr 2
  exact List.map_congr_left fun pkt _ => exact_packet q p D δ seed inside dp large η ν np fare i pkt

end UndirectedSSSP.NativeAssignedPromotedPackets
