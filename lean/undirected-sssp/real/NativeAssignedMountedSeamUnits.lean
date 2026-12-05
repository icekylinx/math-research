import NativeAssignedMountedSeamCarriers
import NativeMountedCopyCalendar

/-! Pull each nonstationary expanded transition through the actual mounted
calendar retiming. Its original copy-tree LCA gives a denominator within
a factor two of the charged final unit. Distinct request occurrences retain
their own original numerical rank pair. -/
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 2400000
namespace UndirectedSSSP.NativeAssignedMountedSeamUnits
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeMemoryGraft (Fees)
open NativeGraftedClocks (Forest)
open NativeGraftInnerSources (old)
open NativeRetimeMixedService (adjacent buckets)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s} {q : mask.Quotient}
  {limit : Nat} {ε : ℝ≥0}
variable (fees : Fees q ε) (f : Forest (NativeGraftPhysicalRouter.canonical q limit ε)) (eps : 0<ε) (η : ℝ)
local notation "N" => q.addresses.size
local notation "P" => NativeRadialCompiler.parameters N
local notation "D" => NativeMountedCopyMemory.forest fees f eps
local notation "H" => NativeMemoryJobs.Handle q D
local notation "good" => NativeAssignedMountedRows.mounted_root fees f eps
local notation "guard" => NativeAssignedCalibratedJobs.guard_ok N
local notation "micro" => NativeMemoryRegistration.micro q
local notation "mp" => NativeMemoryRegistration.micro_positive q
local notation "Y" => (NativeAssignedMountedService.configuration fees f eps η).family
local notation "page" => NativeAssignedInertAnchors.expanded q P D ε 0 good ε.coe_nonneg guard η micro mp
local notation "key" => fun a : H => old q (NativeAssignedMountedOrigins.origin fees f eps a)

local notation "atOld" => NativeAssignedMountedOrigins.location fees f eps

open OrderedCuts (rank original)
open MarkTree (Site)
open AffordablePlacement (Container)
local notation "edge" => NativeAdjacentBoundaries.edges

open NativeCappedForest (ClockTree)
open NativeVirtualRosters (lca)
open NativeRetimePayment (Fits backward)
open BarrierOrder (HeightOrdered)
open CompleteNativeGrid (PositiveWidths)

private theorem inside {t : ClockTree} (d : Container t) (sorted : HeightOrdered t)
    (a b : Site t) (ha : d.Holds a) (hb : d.Holds b) : (lca a b).height≤d.height := by
  induction d with
  | here => exact (lca a b).height_le sorted
  | left d ih => cases a <;> cases b <;> first | contradiction | exact ih sorted.2.2.1 _ _ ha hb
  | right d ih => cases a <;> cases b <;> first | contradiction | exact ih sorted.2.2.2 _ _ ha hb

private theorem lower {t u : ClockTree} (fit : Fits t u) (a b : Site u) (apart : a≠b) :
    (lca (backward fit a) (backward fit b)).height<2*(lca a b).height := by
  induction fit with
  | leaf => cases a;cases b;exact False.elim (apart rfl)
  | join _ strict _ _ il ir =>
    cases a with
    | left x =>
      cases b with
      | left y => exact il x y (fun eq => apart (congrArg Site.left eq))
      | right _ => exact strict
    | right x =>
      cases b with
      | left _ => exact strict
      | right y => exact ir x y (fun eq => apart (congrArg Site.right eq))

private theorem positive {t : ClockTree} (goodT : PositiveWidths t) (a b : Site t) (apart : a≠b) :
    0<(lca a b).height := by
  induction t with
  | vertex => cases a;cases b;exact False.elim (apart rfl)
  | join l w r il ir =>
    cases a with
    | left x =>
      cases b with
      | left y => exact il goodT.2.1 x y (fun eq => apart (congrArg Site.left eq))
      | right _ => exact goodT.1
    | right x =>
      cases b with
      | left _ => exact goodT.1
      | right y => exact ir goodT.2.2 x y (fun eq => apart (congrArg Site.right eq))

local notation "rt" => fun i : Fin f.roots.size => f.roots[i]
local notation "tape" => NativeMountedExteriorInstall.install f eps
local notation "before" => fun i : Fin f.roots.size => NativeMountedCopyFibers.tree fees (tape (rt i))
local notation "calendar" => fun i : Fin f.roots.size => NativeMountedCopyCalendar.tree fees f eps (rt i) (f.member i)
local notation "payment" => fun i : Fin f.roots.size => NativeMountedCopyCalendar.payment fees f eps (rt i) (f.member i)

theorem root (i : Fin f.roots.size) : (D).trees i.val=calendar i :=
  congrArg NativeMountedCopyMemory.Piece.tree (NativeMountedCopyMemory.root fees f eps i)

def beforeAt (i : Fin f.roots.size) (x : Site ((D).trees i.val)) : Site (before i) :=
  backward (payment i) ((root fees f eps i) ▸ x)

private theorem moved {t u v : ClockTree} (eq : v=u) (fit : Fits t u) (widths : PositiveWidths t)
    (a b : Site v) (apart : a≠b) :
    let x := backward fit (eq ▸ a)
    let y := backward fit (eq ▸ b)
    0<(lca x y).height ∧ (lca x y).height<2*(lca a b).height := by
  cases eq
  exact ⟨positive widths _ _ (fun same => apart ((NativeRetimePayment.onto fit a).symm.trans
    ((congrArg (NativeRetimePayment.forward fit) same).trans (NativeRetimePayment.onto fit b)))),lower fit a b apart⟩

theorem actual (i : Fin f.roots.size) (e) (seen : e∈edge ((Y).trees i.val) (page i)) (across : key e.2.1≠key e.2.2) :
    ∃x y : Site ((D).trees i.val),OrderedCuts.original (atOld e.2.1)=(i.val,rank x) ∧
      OrderedCuts.original (atOld e.2.2)=(i.val,rank y) ∧
      0<(lca (beforeAt fees f eps i x) (beforeAt fees f eps i y)).height ∧
      (lca (beforeAt fees f eps i x) (beforeAt fees f eps i y)).height<2*e.1 := by
  obtain ⟨c,unit,⟨x,left,one⟩,⟨y,right,two⟩⟩ :=
    (NativeAssignedMountedSeamCarriers.original fees f eps η i e seen).resolve_left across
  have apart : x≠y := by
    intro same
    have equal := one.trans ((congrArg (fun z : Site ((D).trees i.val) => (i.val,rank z)) same).trans two.symm)
    let decode := fun z : OrderedCuts.Location (D).trees => old q (NativeShadowGroups.embed q
      (((NativeMountedMemorySlotBounds.label fees f eps z).map Prod.fst).getD (NativeMemoryCertificateOrigins.defaultVertex (q:=q))))
    exact across (congrArg decode (NativeMarkedFiberJobs.key_inj (D).trees equal))
  have bound := inside c (NativeBodyExtremes.ordered ((D).shapes i) ((D).positive i)) x y left right
  obtain ⟨pos,less⟩ := moved (root fees f eps i) (payment i)
    (NativeMountedCopyFibers.widths fees (tape (rt i)) eps (f.member i)) x y apart
  exact ⟨x,y,one,two,pos,less.trans_le (mul_le_mul_of_nonneg_left (bound.trans_eq unit) (by norm_num))⟩

theorem normalized (i : Fin f.roots.size) (e) (seen : e∈edge ((Y).trees i.val) (page i)) (across : key e.2.1≠key e.2.2)
    (charge : ℝ≥0) :
    ∃x y : Site ((D).trees i.val),OrderedCuts.original (atOld e.2.1)=(i.val,rank x) ∧
      OrderedCuts.original (atOld e.2.2)=(i.val,rank y) ∧
      (charge:ℝ)/e.1≤2*(charge:ℝ)/(lca (beforeAt fees f eps i x) (beforeAt fees f eps i y)).height := by
  obtain ⟨x,y,a,b,pos,scale⟩ := actual fees f eps η i e seen across
  refine ⟨x,y,a,b,(div_le_div_iff₀ (by linarith only [scale,pos]) pos).mpr ?_⟩
  nlinarith only [mul_le_mul_of_nonneg_left scale.le charge.coe_nonneg]

def slot (i : Fin f.roots.size) (a : H) : Site ((D).trees i.val) :=
  let j := rank (atOld a).site
  if bounded : j<rank.lpack ((D).trees i.val) then NativeColdLeaves.decode _ ⟨j,bounded⟩ else NativeGraftedNames.first _

theorem readSlot (i : Fin f.roots.size) (a : H) (x : Site ((D).trees i.val))
    (found : OrderedCuts.original (atOld a)=(i.val,rank x)) : slot fees f eps i a=x := by
  have read : rank (atOld a).site=rank x := congrArg Prod.snd found
  have valid := read.trans_lt (OrderedCuts.rank_lt x)
  apply NativeFiberJobs.rank_injective _
  simp only [slot,dite_eq_left valid,NativeColdLeaves.numbered,read]

theorem homeSlot (i : Fin f.roots.size) (a : H) (home : (atOld a).tree=i.val) :
    OrderedCuts.original (atOld a)=(i.val,rank (slot fees f eps i a)) := by
  have lift (z : OrderedCuts.Location (D).trees) (h : z.tree=i.val) :
      ∃x : Site ((D).trees i.val),OrderedCuts.original z=(i.val,rank x) := by
    rcases z with ⟨j,x⟩
    change j=i.val at h
    subst j
    exact ⟨x,rfl⟩
  obtain ⟨x,found⟩ := lift (atOld a) home
  rw [readSlot fees f eps i a x found]
  exact found

def unit (i : Fin f.roots.size) (a b : H) : ℝ :=
  (lca (beforeAt fees f eps i (slot fees f eps i a)) (beforeAt fees f eps i (slot fees f eps i b))).height

local notation "cross" => NativeAssignedMountedBridgeSources.crossing fees f eps η
local notation "fare" => NativeAssignedMountedBridgeSources.allowance fees f eps
local notation "oldStock" => NativeMountedMixedOffers.inventory fees f eps
local notation "purchased" => fun a b : H => (adjacent (NativePreparedSiteRoutes.base q P D) (buckets oldStock) a b).amount

def total (i : Fin f.roots.size) := ((cross i).map
  (fun e => 2*(fare e.2.1 e.2.2:ℝ)/unit fees f eps i e.2.1 e.2.2)).sum

theorem scaled (i : Fin f.roots.size) :
    (NativeAssignedAnchorShortcuts.cost purchased ((Y).trees i.val) (page i):ℝ)≤total fees f eps η i := by
  apply (NNReal.coe_le_coe.mpr (NativeAssignedMountedBridgeSources.outlay fees f eps η i)).trans
  simp only [NNReal.coe_list_sum,List.map_map,Function.comp_def,NNReal.coe_div,total]
  apply List.sum_le_sum
  intro e present
  have saved := (List.mem_filter.mp present).1
  have across : key e.2.1≠key e.2.2 := (of_decide_eq_true (List.mem_filter.mp present).2).1
  obtain ⟨_,_,_,_,pos,scale⟩ := actual fees f eps η i e saved across
  obtain ⟨x,y,readA,readB,paid⟩ := normalized fees f eps η i e saved across (fare e.2.1 e.2.2)
  rw [Real.coe_toNNReal _ (by linarith only [pos,scale]),unit,readSlot fees f eps i _ x readA,readSlot fees f eps i _ y readB]
  exact paid

end UndirectedSSSP.NativeAssignedMountedSeamUnits

