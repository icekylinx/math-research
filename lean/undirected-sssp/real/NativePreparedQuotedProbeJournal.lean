import NativePreparedQuotedMixedProbes
import NativePreparedQuotedAgenda

/-! Charge the recursive failed probes at each entered job's own incoming
physical book. The agenda trace retains skipped jobs and repeated entries. -/
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 2000000
namespace UndirectedSSSP.NativePreparedQuotedProbeJournal
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (Parameters)
open NativeMemoryJobs (Forest Handle capacity)
open NativeRetimeMixedService (Offer adjacent buckets)
open OrderedCuts (rank)

private theorem account {A T P J E : Type} [DecidableEq T] {r : Nat}
    (spec : NativeCappedRootAgenda.Spec A T P J E r) (seeds : List Nat)
    (count : E→Nat) (charge : J→ℝ) (entry : ∀e,(count e:ℝ)≤charge (spec.declared e))
    {xs : List J} {opened : List E} {start finish : ClosedPhysicalRoot.Book A T}
    (trace : NativeCappedRootAgenda.Trace spec seeds xs start opened finish) :
    (∀j∈xs,0≤charge j) → (((opened.map count).sum:Nat):ℝ)≤(xs.map charge).sum := by
  induction trace with
  | nil =>
    intro _
    simp
  | skip j _ _ ih =>
    intro pos
    have tail := ih (fun a ha => pos a (List.mem_cons_of_mem _ ha))
    exact tail.trans (by simpa only [List.map_cons,List.sum_cons] using le_add_of_nonneg_left (pos j (by simp)))
  | step e _ ih =>
    intro pos
    have tail := ih (fun a ha => pos a (List.mem_cons_of_mem _ ha))
    simpa only [List.map_cons,List.sum_cons,Nat.cast_add] using add_le_add (entry e) tail

variable {n m : Nat} {source : Fin n} {es : InputEdges n m ℝ≥0} {mask : SourceMask es source}
  (q : mask.Quotient) (p : Parameters) (D : Forest q.addresses.size) (cfg : NativePreparedQuotedLayout.Configuration q p D)
local notation "H" => Handle q D
local notation "G" => OriginalRows.graph (HardeningPipeline.edges q.numerical)
local notation "pts" => NativeCappedMemory.anchors q p D
local notation "L" => NativePreparedQuotedLayout.raw q p D cfg
local notation "J" => NativeCopiedForest.Job q.addresses.size (2*capacity q D) D.count

def count (routing : NativePreparedQuotedRouting.Family q p D cfg) (e : NativePreparedQuotedEntries.Entry q p D cfg routing) :=
  NativePreparedQuotedProbeBound.failed q p D cfg (routing e.job e.listed) e.job e.listed e.before

theorem physical (routing : NativePreparedQuotedRouting.Family q p D cfg) (e : NativePreparedQuotedEntries.Entry q p D cfg routing) :
    e.state=NativeRetimeProjection.state (NativePreparedQuotedService.payment q p D cfg (routing e.job e.listed) e.job e.listed)
      (NativePreparedQuotedService.execute q p D cfg (routing e.job e.listed) e.job e.listed e.before).1 :=
  e.executed

variable (base : ∀a b : Handle q D,NativeCertificateRouter.Quote
    (OriginalRows.graph (HardeningPipeline.edges q.numerical)) (NativeCappedMemory.anchors q p D) a b)
  (offers : List (Offer (OriginalRows.graph (HardeningPipeline.edges q.numerical)) (NativeCappedMemory.anchors q p D)))
local notation "route" => NativePreparedQuotedMixedProbes.family q p D cfg base offers
local notation "meter" => count q p D cfg (route)
local notation "debit" => NativePreparedQuotedMixedProbes.debit q p D base offers
local notation "cost" => fun a b=>(adjacent base (buckets offers) a b).amount

def gaps (j : J) := NativeAdjacentAllowance.bill (cost) j.original.tree j.original.location.handle

theorem priced (xs : List J) :
    (xs.map (debit)).sum=70*(xs.map (fun j=>(rank.lpack j.original.tree:ℝ))).sum+
      48*(xs.map (gaps q p D base offers)).sum := by
  induction xs with
  | nil => simp
  | cons j xs ih =>
    simp only [List.map_cons,List.sum_cons]
    rw [ih]
    unfold NativePreparedQuotedMixedProbes.debit gaps
    ring

theorem opened (compare : DecidableLE ℝ) :
    let run := NativePreparedQuotedAgenda.run q p D cfg (route) compare
    (((run.opened.map (meter)).sum:Nat):ℝ)≤70*((L).jobs.map (fun j=>(rank.lpack j.original.tree:ℝ))).sum+
      48*((L).jobs.map (gaps q p D base offers)).sum := by
  let out := NativePreparedQuotedAgenda.run q p D cfg (route) compare
  have paid := account (NativePreparedQuotedAgenda.spec q p D cfg (route)) (L).seeds (meter) (debit)
    (fun e => NativePreparedQuotedMixedProbes.failed q p D cfg base offers e.job e.listed e.before) out.trace
  rw [←priced q p D base offers (L).jobs]
  apply paid
  intro j hj
  exact (Nat.cast_nonneg _).trans (NativePreparedQuotedMixedProbes.failed q p D cfg base offers j hj
    (GraphForest.initial (A:=H) (L).source))

end UndirectedSSSP.NativePreparedQuotedProbeJournal
