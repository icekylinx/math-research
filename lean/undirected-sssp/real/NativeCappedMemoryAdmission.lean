import NativeCappedMemoryTrace
import NativeMemoryProgram

/-! Addressed callbacks and incoming-archive chronology for the
actual cached capped forest. Every enabled real handle has a registered
physical job and a uniquely addressed leaf in that job. -/
noncomputable section
set_option maxHeartbeats 1900000
set_option quotPrecheck false
namespace UndirectedSSSP.NativeCappedMemoryForest
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (Parameters geometry)
open NativeMemoryJobs (Forest Handle capacity)
open NativeMemoryRegistration (micro raw)
open ClosedPhysicalRoot (Book)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s}
variable {q : mask.Quotient} {p : Parameters} {D : Forest q.addresses.size} {δ ε : ℝ} {slot : Fin (capacity q D)}
local notation "H" => Handle q D
local notation "L" => raw q p D δ ε slot
local notation "T" => NativeRoles.table (geometry q p)
local notation "X" => NativeMemoryJobs.family q p D δ ε (micro q) (NativeMemoryRegistration.micro_positive q)
local notation "point" => NativeMemoryJobs.clock q p D δ ε (micro q)
local notation "J" => NativeCopiedForest.Job q.addresses.size (2*capacity q D) D.count
local notation "E" => Entry q p D δ ε slot
variable {js : List (NativeCopiedForest.Job q.addresses.size (2*capacity q D) D.count)}
  {start final_ : Book (Handle q D) (Handle q D)} {log : List (Entry q p D δ ε slot)}

theorem Trace.received (tr : Trace q p D δ ε slot js start log final_)
    (ord : js.Pairwise (fun a b => a.original.id<b.original.id)) (o : ProxyCalendar.Offer) (sent : o∈final_.offers)
    {e : E} (found : e∈log) (early : o.sourceRoot<e.job.original.id) : o∈e.before.offers := by
  induction tr with
  | nil => contradiction
  | skip j cold tail ih => exact ih ord.tail sent found
  | step head tail ih =>
    rcases List.mem_cons.mp found with rfl|later
    · rcases tail.extends.2 o sent with atHead|⟨other,seen,id⟩
      · exact ((e.segment.2.2 o atHead)).resolve_right early.ne
      · have registered := tail.sublist.subset (List.mem_map_of_mem (f:=fun a=>a.job) seen)
        have after := (List.pairwise_cons.mp ord).1 other.job registered
        omega
    · exact ih ord.tail sent later

theorem Trace.clocked_before (tr : Trace q p D δ ε slot js start log final_) (clocked : NativePatchedForest.Clocked start)
    {e : E} (in_ : e∈log) : NativePatchedForest.Clocked e.before := by
  induction tr with
  | nil => contradiction
  | skip j cold tail ih => exact ih clocked in_
  | step head tail ih =>
    rcases List.mem_cons.mp in_ with rfl|later
    · exact clocked
    · apply ih _ later
      intro o sent
      obtain ⟨added,eq,bounds⟩ := head.segment.1.appended
      rw [eq,List.mem_append] at sent
      rcases sent with new|old
      · exact (bounds o new).2.1
      · exact (clocked o old).trans_le head.segment.1.monotone

variable (q p D δ ε slot)
theorem cover_real (a : H) (on : (L).placement.live a=true) (real : NativeBaseJobs.real T a.role=true) :
    ∃j∈(L).jobs, j.original.id=(L).placement.root a ∧ NativeCappedShape.Own j.original.location.handle a := by
  let i : Fin D.count := ⟨_,NativeMemoryJobs.root_valid q p D δ a on⟩
  have named := NativeMemoryJobs.handle q p D δ ε (micro q) (NativeMemoryRegistration.micro_positive q) a on real
  obtain ⟨sites,h,_⟩ := (NativeFiberJobs.roster_iff _ (NativeFiberJobs.handle X T i) a).mpr ⟨(point a).site,named⟩
  let j := NativeFiberJobs.treeJob X T (L).source i sites h
  have reg : j∈(L).jobs := List.mem_filterMap.mpr ⟨i,List.mem_finRange _,(NativeFiberJobs.shape ..).mpr ⟨sites,h,rfl⟩⟩
  exact ⟨j,reg,rfl,⟨_,named⟩⟩

theorem seen_live (compare : DecidableLE ℝ) (a : H) (on : (L).placement.live a=true) (real : NativeBaseJobs.real T a.role=true)
    (hot : GraphForest.rootEnabled (L).seeds (run q p D δ ε slot compare).book ((L).placement.root a)=true) :
    Nonempty (Seen q p D δ ε slot compare a) := by
  obtain ⟨j,reg,home,owns⟩ := cover_real q p D δ ε slot a on real
  exact seen q p D δ ε slot compare j reg a owns (home ▸ hot)

variable {q p D δ ε slot} {compare : DecidableLE ℝ} {a : Handle q D}
abbrev Seen.record (x : Seen q p D δ ε slot compare a) := (x.sample.reading.event,x.sample.snapshot)

theorem Seen.address (x : Seen q p D δ ε slot compare a) : x.record.1.address=a.index.val := by
  change x.sample.reading.event.address=_
  rw [x.logged.template]
  change (x.root.job.original.location.ports.template x.sample.handle).address=_
  rw [(L).templates x.root.job x.root.listed _,x.handle]
  rfl

theorem Seen.root_id (x : Seen q p D δ ε slot compare a) : x.record.1.root=(L).placement.root a := by
  change x.sample.reading.event.root=_
  rw [x.logged.template]
  exact x.home

end UndirectedSSSP.NativeCappedMemoryForest
