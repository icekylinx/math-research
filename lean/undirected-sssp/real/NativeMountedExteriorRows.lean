import NativeOrdinaryGraftedMetric
import NativeGraftMixedBoundaries
import NativeMetricRealization

/-! Exterior rows for the mounted strict-cap ordinary service. A crossing starts
at the last surviving original port of its child and arrives at the first
surviving port of the next child. These two ends may differ within a child.
The actual quoted scalar uses two child reserves and a difference of finish stamps. -/
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1800000
namespace UndirectedSSSP.NativeMountedExteriorRows
open scoped NNReal BigOperators
open ExecutableFrontend (InputEdges SourceMask)
open NativeClockGaps (Leg)
open NativeCertificateTrace (join)
open NativeCertificateRouter (Quote)
open NativeClippedBoundaryTape (Row)
open NativeWideDefining (Vertex)
open NativeGroupProjection (address)
open NativeShadowGroups (embed)
open NativeGraftMixedBoundaries (fare)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s} {q : mask.Quotient}
    {limit : Nat}
variable (idx : NativeRosterDirectory.Compiled (NativeShadowMerge.records q limit))
  (a : NativeGroupKeys.Member (NativeShadowMerge.records q limit))
  (l r : NativeRecordLegs.Outer q) (e : NativeGraftCombinedForest.Edge q) (fork : a.val.tree=.join l e r)
local notation "rows" => NativeShadowMerge.records q limit
local notation "layout" => NativeRosterFinish.directory rows idx a l r e fork
local notation "clock" => NativeShadowFinish.build q limit idx a l r e fork
local notation "count" => (idx.data.get (address rows a)).size
local notation "limit_" => NativeShadowFinish.price q limit e.height
local notation "cert" => (NativeCatalogTours.localData q limit a).cert
local notation "physical" => NativeOrdinaryGraftedMetric.points q
local notation "G" => NativeSelectedPaths.graph q.numerical
local notation "plan" => NativePlanningLegs.points q
local notation "rank" => Fin (count-1+1)
local notation "child" => fun i : rank => ((layout).children ((clock).order.get i).1).tree.leaves

structure Ends where
  index : Fin ((idx.data.get (address (NativeShadowMerge.records q limit) a)).size-1+1)
  first : Vertex q
  last : Vertex q
  enter : embed q first∈child index
  leave : embed q last∈child index

local notation "End" => Ends idx a l r e fork

private noncomputable def lower (x y : Vertex q) (walk : Leg G plan (embed q x) (embed q y)) : Leg G physical x y where
  horizontal := walk.horizontal
  path := by
    change NativeClockGaps.Route G (NativePlanningLegs.host q x) (NativePlanningLegs.host q y) walk.horizontal
    rw [←(NativePlanningLegs.at_target q x).1,←(NativePlanningLegs.at_target q y).1]
    exact walk.path
  vertical := walk.vertical
  shift := by
    change |NativePlanningMetric.sigma q (NativeWideDefining.role q y)-NativePlanningMetric.sigma q (NativeWideDefining.role q x)|≤_
    rw [←(NativePlanningLegs.at_target q x).2,←(NativePlanningLegs.at_target q y).2]
    exact walk.shift

noncomputable def across (xs ys : End) (forward : xs.index≤ys.index) : Quote G physical xs.last ys.first where
  amount := (fare (clock) xs.index ys.index).toNNReal
  realized := by
    obtain ⟨ll,lp⟩ := NativeShadowFinish.access q limit idx a l r e fork xs.index _ xs.leave
    obtain ⟨rr,rp⟩ := NativeShadowFinish.access q limit idx a l r e fork ys.index _ ys.enter
    obtain ⟨mid,mp⟩ := NativeDiscoveryReanchor.interval (clock).clock (clock).stamps.get (clock).quoted _ _ forward
    let trace := join (join ll mid) rr.back
    have cost : trace.cost≤fare (clock) xs.index ys.index := by
      simp only [trace,NativeCertificateTrace.join_cost,show rr.back.cost=rr.cost from rfl,mp,fare]
      linarith only [lp,rp]
    let leaf := lower xs.last ys.first trace
    let amt := (fare (clock) xs.index ys.index).toNNReal
    have paid : leaf.cost≤(amt:ℝ) := cost.trans (Real.le_coe_toNNReal _)
    exact ⟨NativeMetricRealization.pad leaf amt paid,NativeMetricRealization.cost leaf amt paid⟩

theorem budget {k : Nat} (xs : Vector End (k+1)) (sorted : StrictMono (fun i => (xs.get i).index)) :
    (∑i : Fin k,((across idx a l r e fork (xs.get i.castSucc) (xs.get i.succ)
      (sorted.monotone (Fin.castSucc_le_succ i))).amount:ℝ))≤8*(cert).mass+2*(limit_:ℝ)*count := by
  let keep (i : Fin (k+1)) := (xs.get i).index
  let booked := NativeShadowFinish.reserve q limit idx a l r e fork
  let vs := xs.map (fun x => embed q x.first)
  have atV (i) : vs.get i=embed q (xs.get i).first := Vector.getElem_map ..
  have separate := NativeRosterFinish.budgets rows idx a l r e fork (cert) _ (NativeCatalogTours.localData q limit a).priced
  change (∑j,4*booked j)≤4*(cert).mass at separate
  rw [←Finset.mul_sum] at separate
  have total : (∑j,booked j)≤(cert).mass := by linarith only [separate]
  have funded (i : Fin count) : 0≤booked i := (((layout).children i).certificate (cert)).mass_nonnegative
  obtain ⟨walk,cost,paid⟩ := NativeGraftMixedBoundaries.reanchor (clock) funded total keep sorted vs (fun i => by
    rw [atV]
    exact NativeShadowFinish.access q limit idx a l r e fork _ _ (xs.get i).enter)
  apply (Finset.sum_congr rfl (fun i _ => ?_)).le.trans paid
  change ((fare (clock) (keep i.castSucc) (keep i.succ)).toNNReal:ℝ)=(walk i).cost
  exact (Real.coe_toNNReal _ ((cost i) ▸ NativeCertificateTrace.nonneg (walk i))).trans (cost i).symm

noncomputable def issue {k : Nat} (xs : Vector End (k+1)) (sorted : StrictMono (fun i => (xs.get i).index)) :
    List (Row G physical) := (List.finRange k).map (fun i =>
      ⟨(xs.get i.castSucc).last,(xs.get i.succ).first,limit_,
        across idx a l r e fork _ _ (sorted.monotone (Fin.castSucc_le_succ i))⟩)

end UndirectedSSSP.NativeMountedExteriorRows
