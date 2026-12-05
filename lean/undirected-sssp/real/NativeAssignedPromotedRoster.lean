import NativeAssignedPromotedPackets
import NativeSoftBodyPacketTraversal

/-! Inside each final assigned/promoted packet, physical names appear in
exactly the original source-certificate order, filtered by root and tick.
The proof retains the actual slot identity through both placements. -/
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1900000
namespace UndirectedSSSP.NativeAssignedPromotedRoster
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (Parameters geometry)
open NativeMemoryJobs (Forest Handle roster_exact orderedRoster_members)
open NativeMarkedFiberJobs (slots)
open NativeSoftBodyPacketSites (Packet container tick last)
open NativeLaneForest (Request localRows coordinate)
open NativeCappedForest (ClockTree)
open NativePhysicalReserveTable (subtree embed)
open NativePhysicalExtremes (Position site)
open NativeScopedPlacements (anchor)
open NativeSoftBodyPacketNames (scanned requested)
open NativeSoftBodyPortKeys (group select)
open NativeSoftBodyPacketRoster (bins read)
open OrderedCuts (original rank)
open MarkTree (Site)
local notation "virt" => fun x => NativePassiveForest.virtual (rank x)

private theorem anchor_of {trees : Nat→ClockTree} (r : Request trees) (i : Nat) (z : Site (trees i))
    (hit : read i (some ∘ anchor) r=some z) : coordinate r=(i,rank z) := by
  obtain ⟨j,p⟩ := r
  by_cases same : j=i
  · subst j
    simp only [NativeSoftBodyPacketRoster.read,dite_true,Function.comp_apply,Option.some.injEq] at hit
    cases hit;rfl
  · simp [NativeSoftBodyPacketRoster.read,same] at hit

private theorem fixed {trees : Nat→ClockTree} (r : Request trees) (i : Nat) (h : r.root=i) :
    let z : Position (trees i) := h ▸ r.position
    z.tick=r.position.tick ∧ (virt) (anchor z)=(virt) (anchor r.position) := by
  obtain ⟨j,x⟩ := r
  change j=i at h
  subst i
  exact ⟨rfl,rfl⟩

private theorem actual_point {trees : Nat→ClockTree} {c : Nat} (ν : ℝ) (xs : List (Request trees))
    (r : Request trees) (i : Fin c) (same : r.root=i.val) :
    original (NativePassiveForest.physical ν c xs r)=(i.val,rank (site (NativePassiveForest.frames ν c xs i.val) (same ▸ r.position))) := by
  obtain ⟨j,p⟩ := r
  change j=i.val at same
  subst j
  rfl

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
local notation "ordered" => NativeMemoryJobs.orderedRoster q p D
local notation "actual" => NativeMemoryJobs.physicalRoster q p D
local notation "unique" => NativeAssignedPromotedJobs.unique q p D δ seed inside dp large η ν

theorem distinct (a b : Handle q D) (ha : a∈ordered) (hb : b∈ordered) (eq : coordinate (req a)=coordinate (req b)) : a=b := by
  have ln := ((roster_exact q p D a).mp ((orderedRoster_members ..).mp ha)).2
  have rn := ((roster_exact q p D b).mp ((orderedRoster_members ..).mp hb)).2
  change coordinate (NativeLaneForest.request _ _ _ a)=coordinate (NativeLaneForest.request _ _ _ b) at eq
  rw [NativeLaneForest.request_key,NativeLaneForest.request_key] at eq
  obtain ⟨root,ids⟩ := Prod.mk.inj eq
  have l := (NativeLaneAnchors.code a).isLt
  have r := (NativeLaneAnchors.code b).isLt
  apply NativeAssignedPromotedJobs.name_unique q p D δ seed inside dp large a b ln rn
  · exact Prod.ext root (by change rank (sourceAt a).site=rank (sourceAt b).site;omega)
  · exact Fin.ext (by omega)

theorem local_anchors (i : Fin D.count) : ((localRows D.count pool i.val).map anchor).Nodup := by
  have eq := bins i pool (some ∘ anchor)
  simp only [List.filterMap_eq_map] at eq
  rw [show (localRows D.count pool i.val).map anchor=(ordered).filterMap (fun a => read i.val (some ∘ anchor) (req a)) from
    eq.trans (List.filterMap_map ..)]
  apply List.pairwise_filterMap.mpr
  apply (NativeSoftBodyLocalCopies.ordered_unique q p D).imp_of_mem
  intro x y hx hy diff a ha b hb same
  exact diff (distinct q p D δ seed inside dp large η ν x y hx hy ((anchor_of (req x) i.val a ha).trans
    ((congrArg (fun z => (i.val,rank z)) same).trans (anchor_of (req y) i.val b hb).symm)))

theorem lookup (i : Fin D.count) (a : Handle q D) (mem : a∈ordered) (home : (req a).root=i.val) :
    label i (site (physical i.val) (home ▸ (req a).position))=if a.role.role.real then some a else none := by
  let z := site (physical i.val) (home ▸ (req a).position)
  have coords := actual_point ν pool (req a) i home
  have listed := (orderedRoster_members ..).mp mem
  obtain ⟨ticket,on⟩ := (roster_exact q p D a).mp listed
  cases bit : a.role.role.real with
  | true =>
    apply (NativeFiberJobs.handle_iff Y T i z a).mpr
    refine ⟨?_,on,Bool.and_eq_true_iff.mpr ⟨bit,List.contains_iff_mem.mpr ((NativeRoles.ticket_iff ..).mp ticket)⟩,coords⟩
    apply NativeFiberNameIndex.finds
    · exact fun x hx y hy => unique x y (List.mem_filter.mp hx).1 (List.mem_filter.mp hy).1
    · exact List.mem_filter.mpr ⟨listed,bit⟩
    · exact coords
  | false =>
    change label i z=none
    cases h : label i z with
    | none => rfl
    | some b =>
      obtain ⟨_,onB,priced,atB⟩ := (NativeFiberJobs.handle_iff ..).mp h
      obtain ⟨real,ticket⟩ := Bool.and_eq_true_iff.mp priced
      have listedB := (roster_exact q p D b).mpr ⟨(NativeRoles.ticket_iff ..).mpr (List.contains_iff_mem.mp ticket),onB⟩
      have eq := unique b a listedB listed (atB.trans coords.symm)
      cases eq
      simp [bit] at real

def selected (i phase : Nat) (a : Handle q D) := decide ((req a).root=i ∧ (req a).position.tick=phase)

theorem names (i : Fin D.count) (packet : Packet (NativeLaneAnchors.tree ν ((first).trees i.val))) :
    let node := container (physical i.val) packet
    NativeReserveMetricBounds.names (subtree node) (label i ∘ embed node)=
      ((actual).filter (fun a => a.role.role.real)).filter (selected q p D δ seed inside dp large η ν i.val (tick packet)) := by
  classical
  intro node
  apply (NativeSoftBodySubtreeTape.part node (label i)).trans
  let keep := selected q p D δ seed inside dp large η ν i.val (tick packet)
  let addr := label i
  let choose := fun (z : Position _) => if group (virt) z=(tick packet,last packet) then addr (site (physical i.val) z) else none
  change scanned (physical i.val) packet (label i)=_
  apply (NativeSoftBodyPacketNames.actual ν _ _ _ packet _ (local_anchors q p D δ seed inside dp large η ν i)
    (NativeAssignedPromotedPackets.issued q p D δ seed inside dp large η ν np i)).trans
  unfold requested select
  rw [List.filterMap_filter]
  simp only [decide_eq_true_eq]
  change (localRows D.count pool i.val).filterMap choose=_
  rw [bins i pool choose]
  unfold NativeAssignedPromotedJobs.requests
  rw [List.filterMap_map,←NativeSoftBodyRosterUnique.real_stream (geometry q p) actual]
  change (ordered).filterMap _=((ordered).filter (fun a => a.role.role.real)).filter keep
  rw [List.filter_filter,←List.filterMap_eq_filter]
  apply List.filterMap_congr
  intro a member
  change read i.val choose (req a)=_
  unfold NativeSoftBodyPacketRoster.read
  by_cases home : (req a).root=i.val
  · let z := home ▸ (req a).position
    simp only [dite_eq_left home]
    obtain ⟨atTick,virtual⟩ := fixed (req a) i.val home
    change z.tick=(req a).position.tick at atTick
    have named := lookup q p D δ seed inside dp large η ν np i a member home
    change addr (site (physical i.val) z)=_ at named
    change (if group (virt) z=(tick packet,last packet) then addr (site (physical i.val) z) else none)=_
    rw [named]
    cases real : a.role.role.real with
    | false => simp [real,Option.guard]
    | true =>
      have id_ := congrArg Prod.snd (NativeLaneForest.request_key ν sourceAt wish a)
      change rank (anchor (req a).position)=_ at id_
      have role : (virt) (anchor z)=false := by
        rw [virtual]
        change NativePassiveForest.virtual (rank (anchor (req a).position))=false
        rw [id_,NativePassiveForest.virtual_code,real];rfl
      by_cases at_ : z.tick=tick packet
      · have back := (NativeSoftBodyPacketSites.bits packet z at_).2
        have on := atTick.symm.trans at_
        simp [group,role,at_,back,keep,selected,real,home,on,Option.guard]
      · have off : (req a).position.tick≠tick packet := fun h => at_ (atTick.trans h)
        simp [group,role,at_,keep,selected,real,home,off,Option.guard]
  · simp [home,keep,selected,Option.guard]

end UndirectedSSSP.NativeAssignedPromotedRoster
