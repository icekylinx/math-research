import NativeBufferedForest
import NativePricedDiscovery
import NativeCertificateMetricCache

/-! Shared numeric inputs for sparse priced discovery. Each compact
parent reads disjoint child buckets and materialized root seeds. -/
noncomputable section
set_option quotPrecheck false
namespace UndirectedSSSP.NativeDiscoveryDirectory
open scoped NNReal BigOperators
open NativeRosterDirectory (Parent)
open NativeGroupProjection (address)
open NativePricedDiscovery (Arc)
open NativeMergeHierarchy (Link)
variable {k v w b : Nat} {I Ht : Type*} [LinearOrder Ht]
variable (rs : List (Link k I (Fin b))) (embed : Fin v→Fin k) (scale : Fin (b+1)→Ht)
  (planning : Vector (ShadowCompiler.Row (Fin v) Ht) w) (price : Fin w→ℝ≥0) (fee : Link k I Nat→ℝ≥0)
local notation "st" => NativeIntegerRouting.state rs

structure Cache where
  ready : NativeBufferedForest.Ready rs embed scale planning
  label : NativeRootDispatch.Label (fun p => (ready.idx.data.get p).size) → Fin k
  place : Fin w → Fin k × Fin k × ℝ≥0
  dist : Fin k → Fin k → ℝ≥0
  names : label=NativeBufferedForest.initial rs ready.idx
  tagged : ∀i,place i=(embed (planning.get i).tail,embed (planning.get i).head,price i)
  metric : dist=NativeCertificateMetricCache.query st (NativeIntegerRouting.good rs) fee

variable (cache : Cache rs embed scale planning price fee)
local notation "idx" => cache.ready.idx
local notation "volume" => fun p => ((idx).data.get p).size
local notation "arc" => NativeSharedPlanning.Retained rs embed scale planning
def payload (p : Parent rs) (a : arc) : Option (Arc ((idx).data.get p).size (Fin k)) :=
  (NativeRosterFinish.lookup rs idx p a.val.head).map (fun target =>
    let x := cache.place a.val.id
    ⟨x.1,target,x.2.1,x.2.2⟩)

def outgoing (p : Parent rs) :=
  let children := (idx).kids p
  Vector.ofFn (fun i => (cache.ready.edges.get (address rs (children.get i))).filterMap (payload rs embed scale planning price fee cache p))

def roots (p : Parent rs) : List (Arc ((idx).data.get p).size (Fin k)) :=
  (NativeRootDispatch.read volume cache.ready.seeds p).map (fun i =>
    let x := cache.label ⟨p,i⟩
    ⟨x,i,x,0⟩)

def run (p : Parent rs) (start : Fin k) :=
  NativePricedDiscovery.run (outgoing rs embed scale planning price fee cache p) cache.dist start (roots rs embed scale planning price fee cache p)

theorem row_count (p : Parent rs) (i : Fin ((idx).data.get p).size) :
    ((outgoing rs embed scale planning price fee cache p).get i).length≤(cache.ready.edges.get (address rs (((idx).kids p).get i))).length := by
  unfold outgoing
  rw [show (Vector.ofFn _).get i=_ from Vector.getElem_ofFn i.isLt]
  exact List.length_filterMap_le ..

theorem seeds (p : Parent rs) : (roots rs embed scale planning price fee cache p).map Arc.target=NativeRootDispatch.read volume cache.ready.seeds p := by
  simp [roots,List.map_map,Function.comp_def]

end UndirectedSSSP.NativeDiscoveryDirectory
