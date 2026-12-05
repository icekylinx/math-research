import NativeOrdinaryDistributedCalls
import NativeBucketQueries

/-! Original vertex readings from the fresh archive of a real ordinary child.
Each local copy, including a copy with no exterior row, belongs to the bucket
of its installed handle. Its route from that handle has original weight zero. -/
noncomputable section
namespace UndirectedSSSP.NativeOrdinaryOriginalReadings
open scoped NNReal
local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock
open NativeSmallBranchInput (Input)
open NativeBranchPieceCalendars (Packet rows)
open NativeBranchDispatch (atom)
open NativeBranchLightGraph (input connected)
open NativeBranchAtomPrograms (start)
open NativeOrdinaryAddresses (mark)
set_option quotPrecheck false
set_option maxHeartbeats 600000
variable {n m h : Nat} (P : Input n m h) (r : Packet P) (saved : r∈rows P)
variable (i : Fin (r.2.tail.length+1))
local notation "child" => atom P ((NativeBranchPieceChildren.anchors P r).get i)
local notation "V" => NativeBranchAtomPrograms.vertices P child
local notation "home" => NativeBranchAtomPrograms.site P child
local notation "plan" => NativeBranchPieceScan.compile P r saved
local notation "local_" => input P child
local notation "conn" => connected P child
local notation "src" => start P child
local notation "pts" => NativeSubatomPositiveRoutes.anchors local_ conn src 0
local notation "point" => home ∘ (pts).site
local notation "G" => OriginalSSSP.Graph P.edges
local notation "q" => NativeOrdinaryPacketService.width P r saved
local notation "pos" => (plan).positive
local notation "span" => NativeOrdinaryPacketService.spans P r saved i
local notation "tree" => NativeClippedDiscovery.tree local_ q conn src 0 4 (by decide) pos
local notation "clock" => (tree).erase mark
local notation "K" => (NativeBareComponents.partition (NativeSubatomZeroNames.graph local_ conn src 0) (NativeSubatomZeroNames.zero local_ conn src 0)).1
local notation "sample" => NativePhysicalCalendar.Sample (Fin K) (Fin K) clock
local notation "handle" => NativeSubatomBusinessRows.handle local_ conn src 0
local notation "roads" => fun j => NativeOrdinaryPacketService.project P r i (NativeSubatomBusinessRows.issued local_ conn src 0 j)

def copies (v : Nat) := (List.finRange v).flatMap LocalCopies.copies

theorem size (v : Nat) : (copies v).length=4*v := by
  have count (xs : List (Fin v)) : (xs.flatMap LocalCopies.copies).length=4*xs.length := by
    induction xs with
    | nil => rfl
    | cons x xs ih => simp only [List.flatMap_cons,List.length_append,List.length_cons,ih]
                       change 4+4*xs.length=4*(xs.length+1)
                       omega
  simpa [copies] using count (List.finRange v)

def aliases := BusinessIndex.bucketed (fun c : LocalCopies.Copy V => some (handle c)) (copies V)

theorem located (k : Fin K) (c : LocalCopies.Copy V) :
    c∈(aliases P r i).get k ↔ handle c=k := by
  rw [aliases,BusinessIndex.bucketed_at,List.mem_filter]
  have present : c∈copies V := List.mem_flatMap.mpr ⟨c.site,List.mem_finRange _,(LocalCopies.copies_mem _ _).mpr rfl⟩
  simp [present]

def prepare : List sample→List sample→List (Fin n×ℝ≥0) :=
  let table := aliases P r i
  let name := home
  fun old next =>
    (NativeOrdinaryArchiveReceipts.fresh old next).flatMap (fun e =>
      match e.before.direct e.handle with
      | none => []
      | some p => (table.get e.handle).map (fun c => (name c.site,p)))

theorem issued (old next : List sample) (x : Fin n) (p : ℝ≥0) :
    (x,p)∈prepare P r saved i old next ↔ ∃e∈NativeOrdinaryArchiveReceipts.fresh old next,
      e.before.direct e.handle=some p ∧ ∃c : LocalCopies.Copy V,handle c=e.handle ∧ home c.site=x := by
  constructor
  · intro h
    obtain ⟨e,seen,registered⟩ := List.mem_flatMap.mp h
    refine ⟨e,seen,?_⟩
    cases read : e.before.direct e.handle with
    | none => rw [read] at registered;cases registered
    | some w =>
      rw [read] at registered
      obtain ⟨c,in_,eq⟩ := List.mem_map.mp registered
      have ew : w=p := congrArg Prod.snd eq
      exact ⟨congrArg some ew,c,(located P r i _ c).mp in_,congrArg Prod.fst eq⟩
  · rintro ⟨e,seen,read,c,target,name⟩
    apply List.mem_flatMap.mpr
    refine ⟨e,seen,?_⟩
    rw [read]
    exact List.mem_map.mpr ⟨c,(located P r i _ c).mpr target,Prod.ext name rfl⟩

local notation "Live" => NativeOrdinaryCallbackRuntime.Live P r saved i
local notation "Mail" => NativeOrdinaryCallbackRuntime.Mail P
local notation "installed" => NativeOrdinaryCallbackRuntime.install P r saved i

def readings (j : Nat) (mem : Live) (box : Mail) :=
  prepare P r saved i mem.resident.state.samples ((installed).call j mem box).1.resident.state.samples

theorem attained (j : Nat) (mem : Live) (box : Mail) (x : Fin n) (p : ℝ≥0)
    (found : (x,p)∈readings P r saved i j mem box) : OriginalOutput.OriginalWalk G P.source x p := by
  let frame := NativeOrdinaryExteriorHistory.frame P r saved j
  let ds := NativeOrdinaryMailbox.receive P r i box.bank box.law frame.slice.lower
  let out := (installed).call j mem box
  obtain ⟨e,seen,read,c,target,name⟩ := (issued P r saved i mem.resident.state.samples out.1.resident.state.samples x p).mp found
  have safe := (NativeOrdinaryArchiveReceipts.read local_ conn src 0 4 (by decide) q pos span roads
    mem.resident frame ds mem.valid mem.sound).2 e seen
  have walk := safe e.handle p read
  rw [←target] at walk
  have leg := (NativeOrdinaryPacketService.project P r i (NativeSubatomBusinessRows.approach local_ conn src 0 c)).walk
  rw [←name]
  simpa only [add_zero] using walk.append leg

end UndirectedSSSP.NativeOrdinaryOriginalReadings
