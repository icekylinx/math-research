import NativeQuotedMemoryService

/-! Root execution interfaces for an explicitly constructed physical family.
The family, registration book, numeric callback slots and body index are
shared by the compiler and the runtime. Positivity, hierarchy and inverse
lookup are derived from the actual family constructor. -/
noncomputable section
set_option quotPrecheck false
namespace UndirectedSSSP.NativePreparedQuotedLayout
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (Parameters geometry prepared)
open NativeMemoryJobs (Forest Handle capacity)
open MarkTree (Site)
variable {n m : Nat} {source : Fin n} {es : InputEdges n m ℝ≥0}
  {mask : SourceMask es source}

structure Configuration (q : mask.Quotient) (p : Parameters) (D : Forest q.addresses.size) where
  family : NativeFiberJobs.Family q.addresses.size (2*capacity q D) D.count
  hierarchy : ∀i : Fin D.count, OrderedCuts.Hierarchy (family.trees i.val)
  complete : ∀a : Handle q D, family.live a=true →
    NativeBaseJobs.real (NativeRoles.table (geometry q p)) a.role=true →
    ∃i : Fin D.count, ∃x : Site (family.trees i.val),
      NativeFiberJobs.handle family (NativeRoles.table (geometry q p)) i x=some a
  delta : ℝ
  sourceSlot : Fin (2*capacity q D)

variable (q : mask.Quotient) (p : Parameters) (D : Forest q.addresses.size)
  (cfg : Configuration q p D)
local notation "H" => Handle q D
local notation "J" => NativeCopiedForest.Job q.addresses.size (2*capacity q D) D.count
local notation "T" => NativeRoles.table (geometry q p)

abbrev raw := NativeFiberJobs.raw q p cfg.family cfg.delta cfg.sourceSlot
abbrev program := NativeFiberJobs.layout q p cfg.family cfg.delta cfg.sourceSlot
local notation "L" => raw q p D cfg
local notation "R" => NativeCopiedReceipts.compiled (L)

theorem positive (j : J) (listed : j∈(L).jobs) :
    CompleteNativeGrid.PositiveWidths j.original.tree :=
  NativeFiberJobs.positive q p cfg.family cfg.delta cfg.sourceSlot j listed

theorem hierarchy (j : J) (listed : j∈(L).jobs) :
    OrderedCuts.Hierarchy j.original.tree := by
  obtain ⟨i,_,hit⟩ := List.mem_filterMap.mp listed
  obtain ⟨sites,live,rfl⟩ := (NativeFiberJobs.shape ..).mp hit
  exact cfg.hierarchy i

theorem inverse (j : J) (listed : j∈(L).jobs) :
    ∀x a,j.original.location.handle x=some a → j.original.location.address a=x := by
  obtain ⟨i,_,hit⟩ := List.mem_filterMap.mp listed
  obtain ⟨sites,live,rfl⟩ := (NativeFiberJobs.shape ..).mp hit
  exact fun x a h => NativeFiberJobs.inverse cfg.family (T) i x a h

def slots (j : J) (listed : j∈(L).jobs) :
    NativeColdOffers.Handles H (NativeColdLeaves.width j.original.tree) :=
  NativeColdLeaves.handles _ j.original.location (inverse q p D cfg j listed)

def task (j : J) (listed : j∈(L).jobs) (reserve : Nat→ℝ) :=
  (NativeClockMemory.attach q p D reserve (NativeCopiedCalibration.upper (prepared q p))
    j (positive q p D cfg j listed)).original

def mount (reserve : Nat→ℝ) (j : J) (listed : j∈(L).jobs)
    (before : ClosedPhysicalRoot.Book H H) :=
  NativeColdPhysical.mount (slots q p D cfg j listed)
    ((task q p D cfg j listed reserve).initial before)

theorem mounted (reserve : Nat→ℝ) (j : J) (listed : j∈(L).jobs)
    (before : ClosedPhysicalRoot.Book H H) :
    let state := mount q p D cfg reserve j listed before
    let job := task q p D cfg j listed reserve
    NativeColdPhysical.physical state=job.initial before ∧
      NativeColdOffers.Synced (slots q p D cfg j listed) state.store ∧
      NativeSplitInvariant.Correct 3 _ state.store.bank (fun _ => False) :=
  NativeColdPhysical.first ..

def bank := NativeSoftBodyBusiness.build (R) (NativeSoftBodyMemory.owner (T))

def selected (j : J) := NativeSoftBodyBusiness.atSite j.original.location (R)
  (NativePreparedQuotedLayout.bank q p D cfg) (NativeSoftBodyMemory.owner (T))

theorem member (body : Fin (geometry q p).bodyCount) (a : H) :
    a∈(bank q p D cfg).bank.get body ↔
      a∈(R).tickets ∧ (geometry q p).owner.get a.site=some body := by
  rw [(bank q p D cfg).order]
  simp only [List.mem_filter,decide_eq_true_eq,NativeSoftBodyMemory.owner,NativeRoles.table_read]

theorem registered_order : (L).jobs.Pairwise (fun a b => a.original.id<b.original.id) := by
  apply (List.pairwise_filterMap
    (f:=NativeFiberJobs.rootJob cfg.family (T) (L).source)).mpr
  apply (List.pairwise_lt_finRange D.count).imp
  intro i j lt x atX y atY
  obtain ⟨sx,hx,rfl⟩ := (NativeFiberJobs.shape ..).mp atX
  obtain ⟨sy,hy,rfl⟩ := (NativeFiberJobs.shape ..).mp atY
  exact lt

theorem routed (j : J) (listed : j∈(L).jobs) (a : H)
    (owned : NativeCappedShape.Own j.original.location.handle a) :
    j.original.id=(L).placement.root a := by
  obtain ⟨i,_,hit⟩ := List.mem_filterMap.mp listed
  obtain ⟨sites,live,rfl⟩ := (NativeFiberJobs.shape ..).mp hit
  obtain ⟨x,named⟩ := owned
  exact (congrArg Prod.fst
    ((NativeFiberJobs.handle_iff cfg.family (T) i x a).mp named).2.2.2).symm

theorem cover_real (a : H) (on : (L).placement.live a=true)
    (real : NativeBaseJobs.real (T) a.role=true) :
    ∃j∈(L).jobs, j.original.id=(L).placement.root a ∧
      NativeCappedShape.Own j.original.location.handle a := by
  obtain ⟨i,x,named⟩ := cfg.complete a on real
  obtain ⟨sites,h,_⟩ := (NativeFiberJobs.roster_iff _
    (NativeFiberJobs.handle cfg.family (T) i) a).mpr ⟨x,named⟩
  let j := NativeFiberJobs.treeJob cfg.family (T) (L).source i sites h
  have listed : j∈(L).jobs :=
    List.mem_filterMap.mpr ⟨i,List.mem_finRange _,(NativeFiberJobs.shape ..).mpr ⟨sites,h,rfl⟩⟩
  exact ⟨j,listed,routed q p D cfg j listed a ⟨x,named⟩,⟨x,named⟩⟩

theorem program_ordered : NativeCopiedAdmission.Ordered (program q p D cfg) :=
  NativeFiberJobs.ordered q p cfg.family cfg.delta cfg.sourceSlot

theorem covered (a : H) (i : Fin D.count) (x : Site (cfg.family.trees i.val))
    (named : NativeFiberJobs.handle cfg.family (T) i x=some a) :
    NativeCopiedAdmission.Covers (program q p D cfg) a :=
  NativeFiberJobs.covers q p cfg.family cfg.delta cfg.sourceSlot a i x named

theorem root_count : (program q p D cfg).jobs.length≤D.count :=
  NativeFiberJobs.root_count q p cfg.family cfg.delta cfg.sourceSlot

end UndirectedSSSP.NativePreparedQuotedLayout
