import NativeSoftBodyMemoryPackets

/-! The final physical packet enumerates precisely the real copies of
its root and tick in the shared certificate's input traversal. -/
noncomputable section
namespace UndirectedSSSP.NativeSoftBodyPacketRoster
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (Parameters geometry)
open NativeMemoryJobs (Forest Handle)
open NativeSoftBodyPacketSites (Packet container tick last)
open NativeSoftBodyPacketNames (scanned requested)
open NativeSoftBodyPortKeys (group select)
open NativePhysicalExtremes (Position site)
open NativeScopedPlacements (anchor)
open NativeLaneForest (Request localRows)
open NativeCappedForest (ClockTree)
open OrderedCuts (rank original)
open MarkTree (Site)
variable {n m : Nat} {source : Fin n} {es : InputEdges n m ℝ≥0} {mask : SourceMask es source}
variable (q : mask.Quotient) (p : Parameters) (D : Forest q.addresses.size) (δ ε ν : ℝ) (np : 0<ν)
local notation "T" => NativeRoles.table (geometry q p)
local notation "X" => NativeMemoryJobs.family q p D δ ε ν np
local notation "req" => NativeMemoryJobs.request q p D δ ε ν
local notation "pool" => NativeMemoryJobs.requests q p D δ ε ν
local notation "frame" => NativeMemoryJobs.frames q p D δ ε ν
local notation "clock" => NativeMemoryJobs.clock q p D δ ε ν
local notation "ordered" => NativeMemoryJobs.orderedRoster q p D
local notation "virt" => fun x => NativePassiveForest.virtual (rank x)

def read {trees : Nat→ClockTree} (i : Nat) (f : Position (trees i)→Option A) (x : Request trees) :=
  if h : x.root=i then f (h ▸ x.position) else none

theorem bins {trees : Nat→ClockTree} {num : Nat} (i : Fin num) (xs : List (Request trees)) (f : Position (trees i.val)→Option A) :
    (localRows num xs i.val).filterMap f=xs.filterMap (read i.val f) := by
  unfold localRows
  rw [dite_eq_left i.isLt,NativeLaneForest.bins,BusinessIndex.bucketed_at,List.filterMap_filterMap,List.filterMap_filter]
  congr 1
  funext x
  obtain ⟨j,y⟩ := x
  by_cases same : j=i.val
  · subst j
    simp [read,NativeLaneForest.rootKey,i.isLt]
  · have diff : NativeLaneForest.rootKey num j≠some i := by
      unfold NativeLaneForest.rootKey
      split <;> simp_all [Fin.ext_iff]
    simp [read,same,diff]

theorem lookup (i : Fin D.count) (a : Handle q D) (ha : a∈ordered)
    (origin : ((req) a).root=i.val) :
    NativeFiberJobs.handle X T i (site ((frame) i.val) (origin ▸ ((req) a).position))=
      if a.role.role.real then some a else none := by
  have listed := (NativeMemoryJobs.orderedRoster_members ..).mp ha
  obtain ⟨ticket,active⟩ := (NativeMemoryJobs.roster_exact ..).mp listed
  let z := site ((frame) i.val) (origin ▸ ((req) a).position)
  have coordinates : original ((clock) a)=(i.val,rank z) := by
    generalize hreq : (req) a=x at origin z ⊢
    unfold NativeMemoryJobs.clock
    rw [hreq]
    obtain ⟨j,pos⟩ := x
    change j=i.val at origin
    subst j
    rfl
  cases real : a.role.role.real with
  | true =>
    simp only [ite_true]
    have yes := NativeMemoryJobs.handle q p D δ ε ν np a active (Bool.and_eq_true_iff.mpr
      ⟨real,List.contains_iff_mem.mpr ((NativeRoles.ticket_iff ..).mp ticket)⟩)
    have transport {j : Nat} {t : Nat→ClockTree} (u : Site (t j)) (jv : j<D.count) (v : Site (t i.val))
        (f : (k : Fin D.count)→Site (t k.val)→Option (Handle q D))
        (same : (j,rank u)=(i.val,rank v)) : f ⟨j,jv⟩ u=f i v := by
      obtain ⟨a,b⟩ := Prod.mk.inj same
      subst j
      cases NativeFiberJobs.rank_injective _ b
      rfl
    exact (transport _ _ z (NativeFiberJobs.handle X T) coordinates).symm.trans yes
  | false =>
    simp only [Bool.false_eq_true,ite_false]
    cases got : NativeFiberJobs.handle X T i z with
    | none => rfl
    | some b =>
      obtain ⟨_,onB,priceB,sameB⟩ := (NativeFiberJobs.handle_iff ..).mp got
      obtain ⟨realB,ticketB⟩ := Bool.and_eq_true_iff.mp priceB
      have knownB := (NativeMemoryJobs.roster_exact q p D b).mpr
        ⟨(NativeRoles.ticket_iff ..).mpr (List.contains_iff_mem.mp ticketB),onB⟩
      have eq := NativeMemoryJobs.unique q p D δ ε ν b a knownB listed (sameB.trans coordinates.symm)
      cases eq
      simp [real] at realB

private theorem tick_cast {trees : Nat→ClockTree} (x : Request trees) (i : Nat) (h : x.root=i) :
    (h ▸ x.position : Position (trees i)).tick=x.position.tick := by
  obtain ⟨j,y⟩ := x
  change j=i at h
  subst i
  rfl

private theorem virtual_cast {trees : Nat→ClockTree} (x : Request trees) (i : Nat) (h : x.root=i) :
    (virt) (anchor (h ▸ x.position : Position (trees i)))=(virt) (anchor x.position) := by
  obtain ⟨j,y⟩ := x
  change j=i at h
  subst i
  rfl

def selected (i tick_ : Nat) (a : Handle q D) : Bool :=
  decide (((req) a).root=i ∧ ((req) a).position.tick=tick_)

theorem actual (i : Fin D.count)
    (packet : Packet (NativeLaneAnchors.tree ν (NativeMemoryJobs.oldTrees q p D δ i.val))) :
    scanned ((frame) i.val) packet (NativeFiberJobs.handle X T i)=
      (((NativeMemoryJobs.physicalRoster q p D).filter (fun a => a.role.role.real)).filter
        (selected q p D δ ε ν i.val (tick packet))) := by
  classical
  let filter_ := selected q p D δ ε ν i.val (tick packet)
  let addr := NativeFiberJobs.handle X T i
  let choose := fun (z : Position _) =>
    if group (virt) z=(tick packet,last packet) then addr (site ((frame) i.val) z) else none
  rw [NativeSoftBodyMemoryPackets.actual]
  unfold requested select
  rw [List.filterMap_filter]
  simp only [decide_eq_true_eq]
  change (localRows D.count (pool) i.val).filterMap choose=_
  rw [bins i (pool) choose]
  unfold NativeMemoryJobs.requests
  rw [List.filterMap_map,←NativeSoftBodyRosterUnique.real_stream (geometry q p) (NativeMemoryJobs.physicalRoster q p D)]
  change (ordered).filterMap _=((ordered).filter (fun a => a.role.role.real)).filter filter_
  rw [List.filter_filter,←List.filterMap_eq_filter]
  apply List.filterMap_congr
  intro a mem
  change read i.val choose ((req) a)=_
  unfold read
  by_cases home : ((req) a).root=i.val
  · let z := home ▸ ((req) a).position
    simp only [dite_eq_left home]
    have atTick : z.tick=((req) a).position.tick := tick_cast _ _ home
    have nm := lookup q p D δ ε ν np i a mem home
    change addr (site ((frame) i.val) z)=_ at nm
    change (if group (virt) z=(tick packet,last packet) then addr (site ((frame) i.val) z) else none)=_
    rw [nm]
    cases real : a.role.role.real with
    | false => simp [real,Option.guard]
    | true =>
      have id_ := congrArg Prod.snd (NativeLaneForest.request_key ν (NativeMemoryJobs.start q p D δ)
        (NativeMemoryJobs.targets q p D δ ε) a)
      change rank (anchor ((req) a).position)=_ at id_
      have role : (virt) (anchor z)=false := by
        rw [show (virt) (anchor z)=(virt) (anchor ((req) a).position) from virtual_cast _ _ home]
        change NativePassiveForest.virtual (rank (anchor ((req) a).position))=false
        rw [id_,NativePassiveForest.virtual_code,real]
        rfl
      by_cases match_ : z.tick=tick packet
      · have back := (NativeSoftBodyPacketSites.bits packet z match_).2
        have on : ((req) a).position.tick=tick packet := atTick.symm.trans match_
        simp [group,role,match_,back,filter_,selected,real,home,on,Option.guard]
      · have off : ((req) a).position.tick≠tick packet := fun h => match_ (atTick.trans h)
        simp [group,role,match_,filter_,selected,real,home,off,Option.guard]
  · simp [home,filter_,selected,Option.guard]

end UndirectedSSSP.NativeSoftBodyPacketRoster
