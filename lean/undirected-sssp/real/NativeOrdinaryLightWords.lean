import NativeOrdinaryTightTravel

/-! A shortest original-graph segment lying in the light packet gives the unit-protected numbered word actually emitted by its copy bank. -/
noncomputable section
namespace UndirectedSSSP.NativeOrdinaryLightWords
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
variable {n m h : Nat} (P : Input n m h) (k : Fin (rows P).length)
local notation "r" => NativeOrdinaryDistributedAgenda.entry P k
local notation "saved" => NativeOrdinaryDistributedAgenda.registered P k
variable (i : Fin ((r).2.tail.length+1))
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


local notation "session" => NativeOrdinaryService.Session local_ conn src 0 4 (by decide) q pos span
local notation "live" => NativeOrdinaryCallbackRuntime.Live P r saved i

local notation "I" => Fin (rows P).length
local notation "queue" => NativeOrdinaryTicketDispatch.stream P

local notation "wires" => NativeSubatomBusinessRows.wires local_ conn src 0
local notation "graph" => OriginalSSSP.Graph local_
local notation "root" => fun _ : Fin K => (0:Nat)
local notation "source_" => handle (LocalCopies.native src .inward)
local notation "address" => NativeOrdinaryAddresses.address tree all_
local notation "names" => some ∘ (tree).name mark
local notation "ports" => NativeOrdinaryWriters.ports root 0 source_
local notation "loc" => (⟨ports,names,address⟩ : NativePhysicalCalendar.Addressing (Fin K) (Fin K) clock)
local notation "business" => NativeOrdinaryWriters.writers graph (pts).site wires root
local notation "dist" => NativeBranchDispatch.distance P
local notation "Book" => NativeOrdinaryRetiredArchive.Archive P k i
local notation "records" => NativeOrdinaryTightRead.Records (ambient:=G) (src:=P.source) (point:=point) graph (pts).site wires root dist names

open NativeSubatomBusinessRows (Travel)
open NativeOrdinaryWireDeadlines (Due)
local notation "W" => NativeSubatomBusinessRows.wires local_ conn src 0
local notation "weight" => NativeSubatomBusinessRows.weight local_

def Reached (book : Book) (c : LocalCopies.Copy V) :=
  ∃e∈book.resident.state.samples,e.handle=handle c ∧ Due P k i book e

theorem alias_price (c : LocalCopies.Copy V) : dist (point (handle c))=dist (home c.site) := by
  let path := NativeOrdinaryPacketService.project P r i (NativeSubatomBusinessRows.approach local_ conn src 0 c)
  apply le_antisymm
  · simpa only [add_zero] using (NativeBranchDispatch.exact P _).2 _ ((NativeBranchDispatch.exact P (home c.site)).1.append path.back.walk)
  · simpa only [add_zero] using (NativeBranchDispatch.exact P _).2 _ ((NativeBranchDispatch.exact P (point (handle c))).1.append path.walk)

theorem lower {x y : Fin V} {t : ℝ} (path : PathBound.Weighted (LocalArms.physical local_) x y t) :
    (dist (home y):ℝ)≤(dist (home x):ℝ)+t := by
  induction path with
  | nil => exact le_add_of_nonneg_right le_rfl
  | @cons x y z w t one _ ih =>
    obtain ⟨j,used,rfl⟩ := one
    have route := NativeOrdinaryPacketService.incident P r i j used
    have walk := (NativeBranchDispatch.exact P (home x)).1.snoc route trivial
    have rhs := (NativeBranchDispatch.exact P (home y)).2 _ walk
    have step : (dist (home y):ℝ)≤(dist (home x):ℝ)+LocalArms.Price local_ j := by exact_mod_cast rhs
    linarith

theorem sum (id : Nat→Fin (NativeBranchLightGraph.ids P child).length) (offset count : Nat) :
    (weight (LocalWords.slice id offset count):ℝ)=RadialPaths.total (fun t => LocalArms.Price local_ (id t)) offset count := by
  induction count with
  | zero => simp [LocalWords.slice,NativeSubatomBusinessRows.weight,RadialPaths.total]
  | succ b ih =>
    simp only [LocalWords.slice,NativeSubatomBusinessRows.weight,List.map_append,List.sum_append,
      List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,NNReal.coe_add,RadialPaths.total]
    exact congrArg (fun a : ℝ => a+LocalArms.Price local_ (id (offset+b))) ih

theorem segment (book : Book) (v : Nat→Fin V) (id : Nat→Fin (NativeBranchLightGraph.ids P child).length) (N : Nat)
    (used : ∀t<N,LocalArms.Uses local_ (v t) (id t) (v (t+1)))
    (tight : dist (home (v 0))+weight (LocalWords.slice id 0 N)=dist (home (v N)))
    (entry_ : Reached P k i book (LocalCopies.native (v 0) .inward)) :
    ∃c : LocalCopies.Copy V,c.site=v N ∧ Reached P k i book c := by
  by_cases two : 2≤V
  · have realEq : (dist (home (v 0)):ℝ)+(weight (LocalWords.slice id 0 N):ℝ)=(dist (home (v N)):ℝ) := by exact_mod_cast tight
    rw [sum P k i] at realEq
    have opt (t : ℝ) (way : PathBound.Weighted (LocalArms.physical local_) (v 0) (v N) t) :
        RadialPaths.total (fun t => LocalArms.Price local_ (id t)) 0 N≤t := by
      have low := lower P k i way
      linarith
    have protected_ : LocalWords.Protected local_ v id N 1 := by
      intro start len inside g walk
      simpa only [one_mul] using LocalAdmission.shortest_parts v id N used opt start len inside g walk
    obtain ⟨c,last,_,path⟩ := NativeOrdinaryLocalWords.numbered local_ conn src two v id N used protected_
    obtain ⟨e,logged,from_,due⟩ := entry_
    refine ⟨c,last,NativeOrdinaryTightTravel.lifted P k i book path e logged from_ due ?_⟩
    rw [alias_price P k i,alias_price P k i,last]
    exact tight
  · have exactSite : v 0=v N := Fin.ext (by have left := (v 0).isLt;have right := (v N).isLt;omega)
    exact ⟨LocalCopies.native (v 0) .inward,exactSite,entry_⟩

theorem published (book : Book) (c : LocalCopies.Copy V) (reached : Reached P k i book c) :
    (NativeOrdinaryOutputAgenda.labels P).get (home c.site)=dist (home c.site) := by
  obtain ⟨e,stored,same,_,_,exact_⟩ := reached
  have at_ := book.covered e stored _ exact_ c same.symm
  rw [same,alias_price P k i] at at_
  exact NativeOrdinaryPublishedLabels.exact P _ at_

end UndirectedSSSP.NativeOrdinaryLightWords
