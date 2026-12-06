import NativePreparedQuotedObservations
import NativeMemoryVolume

/-! Count actual body-local observations over the entire opened forest.
The configured physical copy appears in only one root. Within its root it fires
at most once, even when its passive price has already retired. -/
noncomputable section
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 1600000
namespace UndirectedSSSP.NativePreparedQuotedPopulation
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (Parameters geometry)
open NativeMemoryJobs (Forest Handle capacity)
open NativePhysicalCalendar (Sample)
open NativeCappedShape (Own)
open NativeCopiedRows (Copy)
open ClosedPhysicalRoot (Book)
variable {n m : Nat} {source : Fin n} {es : InputEdges n m ℝ≥0} {mask : SourceMask es source}
variable (q : mask.Quotient) (p : Parameters) (D : Forest q.addresses.size)
  (cfg : NativePreparedQuotedLayout.Configuration q p D)
  (routing : NativePreparedQuotedRouting.Family q p D cfg)
local notation "G" => OriginalRows.graph (HardeningPipeline.edges q.numerical)
local notation "T" => NativeRoles.table (geometry q p)
local notation "H" => Handle q D
local notation "L" => NativePreparedQuotedLayout.raw q p D cfg
local notation "rows" => NativeCopiedReceipts.compiled (L)
local notation "J" => NativeCopiedForest.Job q.addresses.size (2*capacity q D) D.count


local notation "roots" => NativeCopiedForest.rootTable (L).source (L).placement

open NativePreparedQuotedEntries (Entry)
open NativePreparedQuotedAgenda (run spec)
local notation "E" => Entry q p D cfg routing
variable (compare : DecidableLE ℝ)

def handles (e : E) := e.samples.map Sample.handle
theorem placed {e : E} {a : H} (inside : a∈handles q p D cfg routing e) :
    e.job.original.id=(L).placement.root a := by
  obtain ⟨x,mem,rfl⟩ := List.mem_map.mp inside
  exact NativePreparedQuotedLayout.routed q p D cfg e.job e.listed _ ⟨_,(e.records.1.logged x mem).assigned⟩

def observed := (run q p D cfg routing compare).opened.flatMap (handles q p D cfg routing)

theorem unique : (observed q p D cfg routing compare).Nodup := by
  let collect := handles q p D cfg routing
  have prove {js : List (J)} {first last_ : Book H H} {log : List (E)}
      (tr : NativeCappedRootAgenda.Trace (spec q p D cfg routing) (L).seeds js first log last_)
      (sorted : js.Pairwise (fun x y => x.original.id<y.original.id)) : (log.flatMap collect).Nodup := by
    induction tr with
    | nil => exact .nil
    | skip _ _ _ ih => exact ih sorted.tail
    | step e next ih =>
      apply List.nodup_append.mpr
      refine ⟨e.records.1.unique,ih sorted.tail,?_⟩
      intro a ha b hb equal
      subst b
      obtain ⟨late,found,uses⟩ := List.mem_flatMap.mp hb
      have home := placed q p D cfg routing ha
      have afterHome := placed q p D cfg routing uses
      have listed := (NativeCappedObserverTrace.sublist next).subset
        (List.mem_map_of_mem (f:=(spec q p D cfg routing).declared) found)
      have order := (List.pairwise_cons.mp sorted).1 late.job listed
      exact (order.ne (home.trans afterHome.symm))
  exact prove (run q p D cfg routing compare).trace (NativePreparedQuotedLayout.registered_order q p D cfg)


theorem total : (observed q p D cfg routing compare).length≤8*q.addresses.size*(2*capacity q D) := by
  have once := (unique q p D cfg routing compare).map Copy.index_injective
  simpa only [List.length_map,Fintype.card_fin] using once.length_le_card

theorem tickets : (NativeCopiedReceipts.compiled (L)).tickets.length≤7*q.addresses.size*(2*capacity q D) :=
  NativeMemoryVolume.tickets (T) (L).placement

def queries (j : Fin (geometry q p).bodyCount) :=
  (observed q p D cfg routing compare).filter (fun a => decide ((geometry q p).owner.get a.site=some j))

private def allRoles : List NativeRoles.Role := [.hard,.entry,.receipt,.sentinel,.early,.late,.earlyClone,.lateClone]
private theorem role_present (r : NativeRoles.Role) : r∈allRoles := by cases r <;> decide

private def copies (site : Fin N) (c : Nat) : List (Copy N c) :=
  allRoles.flatMap fun role => (List.finRange c).map (Copy.mk ⟨site,role⟩)

private theorem count (site : Fin N) (c : Nat) : (copies site c).length=8*c := by
  simp [copies,allRoles,List.flatMap_cons];omega

theorem bound (body : Fin (geometry q p).bodyCount) :
    (queries q p D cfg routing compare body).length≤
      ((List.finRange q.addresses.size).filter (fun v => decide ((geometry q p).owner.get v=some body))).length*(8*(2*capacity q D)) := by
  let hosts := (List.finRange q.addresses.size).filter (fun v => decide ((geometry q p).owner.get v=some body))
  have within : ∀x∈queries q p D cfg routing compare body,x∈hosts.flatMap (fun v => copies v (2*capacity q D)) := by
    intro x use
    have own := (List.mem_filter.mp use).2
    apply List.mem_flatMap.mpr
    refine ⟨x.site,List.mem_filter.mpr ⟨List.mem_finRange _,own⟩,?_⟩
    exact List.mem_flatMap.mpr ⟨x.role.role,role_present _,List.mem_map.mpr ⟨x.slot,List.mem_finRange _,rfl⟩⟩
  have size (vs : List (Fin q.addresses.size)) :
      (vs.flatMap (fun v => copies v (2*capacity q D))).length=vs.length*(8*(2*capacity q D)) := by
    induction vs with
    | nil => simp
    | cons v rest ih => simp [List.flatMap_cons,count,ih,Nat.succ_mul,Nat.add_comm]
  exact ((unique q p D cfg routing compare).filter _).length_le_of_subset within |>.trans_eq (size hosts)

end UndirectedSSSP.NativePreparedQuotedPopulation
