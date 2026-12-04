import NativeCappedPositions
import NativeCappedMemory

/-! Confinement and actual LCA frontiers. A recursive visit can finish
a previously untouched handle only at a descendant it names. In a
twice-relocated root every measured physical sample therefore has the
correct upper native barrier at each distinct original ticket address. -/

noncomputable section
set_option maxHeartbeats 1700000
set_option quotPrecheck false
namespace UndirectedSSSP.NativeCappedFootprint

open scoped NNReal
open NativeColdProgram (Program Saved Window)
open NativeColdOffers (Handles)
open NativeColdPhysical (State)
open NativeClockPhysical (Path)
open NativeClockGaps (Anchors)
open NativeSplitBlocks (Index)
open NativePhysicalCalendar (Addressing Sample)
open NativeColdValidity (Live)
open NativeSchedule (Reading Positioned)
open NativeCuts (Cut)
open MarkTree (Site)
open OriginalOutput (Graph)
open PhysicalBusiness (GraphRows)
local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock

variable {A T V I : Type} [DecidableEq A] [DecidableEq T] {G : Graph V ℝ≥0 I} {pts : Anchors A V} {point : T → V}
variable (slots : Handles A h) (leaders : Array (Index h)) (loc : Addressing A T full) (rows : GraphRows G point)

theorem confined (k : Nat) {t} (code : Program G pts h k t) (win : Window) (path : Path full t) (mem : Saved k code)
    (s : State A T full h) (src : V) (base : Nat) (valid : Live slots loc rows src base s) (a : A) (fresh : s.store.machine.finished a=false) :
    let out := (NativeCappedProgram.run slots leaders loc rows k code win path mem s).1
    out.store.machine.finished a=true → ∃x : Site t,loc.handle (path.embed x)=some a := by
  intro out marked
  let known (r : Reading full) := (∃x∈s.samples,x.reading=r) ∨ ∃x : Site t,r.address=path.embed x
  have stored := NativeCappedPositions.run slots leaders loc rows known k code win path
    (fun r _ => .inr ⟨r.address,rfl⟩) mem s (fun x hx => .inl ⟨x,hx,rfl⟩)
  have final_ := NativeCappedValidity.run slots leaders loc rows src base k code win path mem s valid
  obtain ⟨sample,hit,eq⟩ := List.mem_map.mp ((final_.archive.marked a).mp marked)
  have assigned := (final_.archive.logged sample hit).assigned
  rw [eq] at assigned
  rcases stored sample hit with ⟨past,in_,old⟩|⟨x,there_⟩
  · have named := (valid.archive.logged past in_).assigned
    rw [old,assigned] at named
    have was := (valid.archive.marked a).mpr (List.mem_map.mpr ⟨past,in_,(Option.some.inj named).symm⟩)
    change s.store.machine.finished a=true at was
    rw [fresh] at was;contradiction
  · exact ⟨x,there_ ▸ assigned⟩

theorem bound {g : MarkTree.Tree ℝ} {lo : ℝ} {hi : Cut ℝ} (r : Reading g) (placed : Positioned lo hi r)
    (b : Site g) (distinct : r.address≠b) : (r.cut b).endpoint≤r.event.key+ProxyCalendar.ObservedForest.barrier r.address b := by
  obtain ⟨_,_,_,cur,_,_,same,_,site⟩ := placed
  rw [same b,←site]
  exact NativeSchedule.encounter_floor cur b (site.symm ▸ distinct)

open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (Parameters prepared)
open NativeMemoryJobs (Forest Handle capacity)
variable {n m : Nat} {start : Fin n} {es : InputEdges n m ℝ≥0} {mask : SourceMask es start}
variable (q : mask.Quotient) (p : Parameters) (D : Forest q.addresses.size) (δ ε : ℝ)
    (slot : Fin (capacity q D))
local notation "graph" => OriginalRows.graph (HardeningPipeline.edges q.numerical)
local notation "anchors" => NativeCappedMemory.anchors q p D
local notation "L" => NativeMemoryRegistration.raw q p D δ ε slot
local notation "H" => Handle q D

theorem actual (j : NativeCopiedForest.Job q.addresses.size (2*capacity q D) D.count) (listed : j∈(L).jobs)
    (reserve : Nat → ℝ) (book : ClosedPhysicalRoot.Book H H)
    (code : NativeColdBuild.Prepared graph anchors (NativeColdLeaves.width j.original.tree) j.original.tree) :
    let job := (NativeClockMemory.attach q p D reserve (NativeCopiedCalibration.upper (prepared q p)) j
      (NativeClockMemory.positive q p D δ ε slot j listed)).original
    let out := (NativeCappedMemory.execute q p D δ ε slot j listed reserve book code).1
    ∀sample∈out.samples,Positioned (job.opening book) (job.cap book) sample.reading :=
  NativeCappedPositions.begun _ _ _ _ _ _ _ _ rfl

theorem barrier (j : NativeCopiedForest.Job q.addresses.size (2*capacity q D) D.count) (listed : j∈(L).jobs)
    (reserve : Nat → ℝ) (book : ClosedPhysicalRoot.Book H H)
    (code : NativeColdBuild.Prepared graph anchors (NativeColdLeaves.width j.original.tree) j.original.tree)
    (sample : Sample H H j.original.tree) (seen : sample∈(NativeCappedMemory.execute q p D δ ε slot j listed reserve book code).1.samples)
    (ticket : H) (apart : sample.reading.address≠j.original.location.address ticket) :
    (sample.reading.cut (j.original.location.address ticket)).endpoint≤sample.reading.event.key+
      ProxyCalendar.ObservedForest.barrier sample.reading.address (j.original.location.address ticket) :=
  bound _ (actual q p D δ ε slot j listed reserve book code sample seen) _ apart

end UndirectedSSSP.NativeCappedFootprint
