import NativeCappedMemoryCross
import NativeCappedForestOrder
import NativeCappedMemoryChronology

/-! Carry an archived physical scalar to a real receiver through the
actual capped agenda. In a shared root the payer may be later than the
original writer; the proof uses the earlier writer's exact native cut. -/
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 2300000
namespace UndirectedSSSP.NativeCappedMemoryScalarFlow
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (Parameters geometry)
open NativeMemoryJobs (Forest Handle capacity)
open NativeCappedMemoryForest (Entry Seen run)
open NativeMemoryRegistration (micro raw)
open NativeOldRegistration (test)
open ProxyCalendar.ObservedForest (barrier)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s}
  (q : mask.Quotient) (p : Parameters) (D : Forest q.addresses.size) (δ ε : ℝ) (slot : Fin (capacity q D))
local notation "H" => Handle q D
local notation "L" => raw q p D δ ε slot
local notation "T" => NativeRoles.table (geometry q p)
local notation "point" => NativeMemoryJobs.clock q p D δ ε (micro q)
local notation "E" => Entry q p D δ ε slot
local notation "J" => NativeCopiedForest.Job q.addresses.size (2*capacity q D) D.count

theorem paid_at (j : J) (listed : j∈(L).jobs) (a b : H) (atA : (point a).tree=j.original.id)
    (atB : (point b).tree=j.original.id) (fee : ℝ) (nn : 0≤fee) (paid : test fee (point a) (point b)=true) :
    barrier (j.original.location.address a) (j.original.location.address b)≤fee := by
  let cal := NativeCopiedCalibration.gridJob L j (NativeClockMemory.positive q p D δ ε slot j listed)
  have reg : cal∈(NativeMemoryProgram.program q p D δ ε slot).jobs :=
    List.mem_map.mpr ⟨⟨j,listed⟩,List.mem_attach _ _,rfl⟩
  exact NativeMemoryProgram.paid_at q p D δ ε slot cal.original (List.mem_map_of_mem (f:=IndexedRootForest.Job.original) reg)
    a b atA atB fee nn paid

variable (compare : DecidableLE ℝ)
local notation "O" => Seen q p D δ ε slot compare
local notation "result" => run q p D δ ε slot compare
local notation "fire" => NativeCopiedRows.fire T (L).placement

theorem actual {a : H} (x : O a) (b : H) (apart : a≠b) (live : (L).placement.live b=true) (real : NativeBaseJobs.real T b.role=true)
    (past : NativePhysicalCalendar.Sample H H x.root.job.original.tree) (first : past∈x.root.samples)
    (order : past.reading.event.serial≤x.record.1.serial) (home : past.reading.event.root=(L).placement.root a)
    (price : ℝ) (stored : ProxyCalendar.emit past.reading.event (fire b) price (fun _ => past.reading.cut
      (x.root.job.original.location.address (x.root.job.original.location.ports.destination (fire b))))∈x.root.after.offers)
    (fee : ℝ) (nn : 0≤fee) (clock : test fee (point a) (point b)=true) (limit : ℝ) (value : price≤limit)
    (paid : x.record.1.key+fee≤limit) : ∃y : O b,y.record.1.key≤limit := by
  by_cases same : (point a).tree=(point b).tree
  · let ext := ((result).trace.contains x.root x.opened).2
    have hot := GraphActivation.enabled_keeps (x.root.segment.2.1.trans ext) (L).seeds _ x.root.active
    have atB : (L).placement.root b=x.root.job.original.id := same.symm.trans x.home.symm
    obtain ⟨y⟩ := NativeCappedMemoryForest.seen_live q p D δ ε slot compare b live real (atB ▸ hot)
    have equal := x.unique_root y (x.home.trans (same.trans y.home.symm))
    obtain ⟨e,in_,read,used,logged,named,coord⟩ := y
    change x.root=e at equal
    subst e
    let y : O b := ⟨x.root,in_,read,used,logged,named,coord⟩
    have atX := NativeColdMount.inverse q p D δ ε slot x.root.job x.root.listed x.sample.reading.address a
      (x.logged.assigned.trans (congrArg some x.handle))
    have atY := NativeColdMount.inverse q p D δ ε slot x.root.job x.root.listed read.reading.address b
      (logged.assigned.trans (congrArg some named))
    have feeBound := paid_at q p D δ ε slot x.root.job x.root.listed a b x.home.symm atB fee nn clock
    rw [atX,atY] at feeBound
    have diff : x.sample.reading.address≠read.reading.address := by
      intro equality
      have ha := x.logged.assigned.trans (congrArg some x.handle)
      rw [equality,logged.assigned,named] at ha
      exact apart (Option.some.inj ha).symm
    have target : x.root.job.original.location.ports.destination (fire b)=b := by
      let j := x.root.job
      have reg := x.root.listed
      change j∈(L).jobs at reg
      change j.original.location.ports.destination (fire b)=b
      obtain ⟨i,_,found⟩ := List.mem_filterMap.mp reg
      obtain ⟨sites,has,eq⟩ := (NativeFiberJobs.shape ..).mp found
      rw [eq]
      exact NativeCopiedRows.Copy.decode_index _ b
    rw [target,atY] at stored
    have law := NativeCappedMemoryChronology.deadline q p D δ ε slot x.root.job x.root.listed x.root.before x.root.before_sound
      (past:=past) (ideal:=x.sample) (y:=read)
    dsimp only at law
    rw [←x.root.entered] at law
    exact ⟨y,law first x.archived used order diff (fire b) atB y.address.symm price limit value
      ((add_le_add_right feeBound _).trans paid) stored⟩
  · have forward : (point a).tree<(point b).tree := by simpa only [test,dite_eq_right same,decide_eq_true_eq] using clock
    let o := ProxyCalendar.emit past.reading.event (fire b) price (fun _ => past.reading.cut
      (x.root.job.original.location.address (x.root.job.original.location.ports.destination (fire b))))
    obtain ⟨y,bound⟩ := NativeCappedMemoryCross.actual q p D δ ε slot compare x.root x.opened o stored b live real rfl rfl (home.trans_lt forward)
    have scalar : o.scalar=price := by
      change (if past.reading.event.root=(L).placement.root b then _ else _)=price
      have diff : past.reading.event.root≠(L).placement.root b := home.trans_ne forward.ne
      rw [ite_eq_right diff]
    exact ⟨y,(bound.trans_eq scalar).trans value⟩

end UndirectedSSSP.NativeCappedMemoryScalarFlow
