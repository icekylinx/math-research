import NativeAssignedIndexedAnchorRoads
import NativeAssignedExteriorStockLinear

/-! Regroup all genuine purchases on the completed positional pages. Every
exterior occurrence requests its two physical reserves and the intervening
finish gaps. Only excess load above each paid native slot and the exact
cost of purchases without an exterior receipt remain in the bound. -/
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1400000
namespace UndirectedSSSP.NativeAssignedIndexedExteriorDebits
open scoped NNReal BigOperators
open NativeGroupKeys (Member)
open NativeAssignedOuterStock (arity fee debit)
open NativeAdjacentBoundaries (edges)
open ExecutableFrontend (InputEdges SourceMask)
open NativeGraftedClocks (Forest)
open NativeGraftedNames (Directory)
open NativeMemoryGraft (Fees)
open NativeMemoryJobs (Handle capacity)
open NativeRetimeMixedService (adjacent buckets)
open NativeAssignedAnchorShortcuts (cost)
open NativeAdjacentAllowance (bill)
open OrderedCuts (rank)
variable {n m : Nat} {s : Fin n} {es : InputEdges n m ℝ≥0} {mask : SourceMask es s} {q : mask.Quotient}
  {limit : Nat} {ε : ℝ≥0} {f : Forest (NativeGraftPhysicalRouter.canonical q limit ε)}
  {d : Directory _ f} {fees : Fees q ε} (out : NativeMemoryGraft.Output f d fees) (eps : 0<ε) (C : Nat) (cp : 0<C)
  (δ : ℝ≥0) (η : ℝ)
local notation "D" => NativePreplacementGraft.build C cp out eps
local notation "P" => NativeRadialCompiler.parameters q.addresses.size
local notation "T" => NativeRoles.table (NativeGroupedSolve.geometry q P)
local notation "micro" => NativeMemoryRegistration.micro q
local notation "np" => NativeMemoryRegistration.micro_positive q
local notation "good" => NativeAssignedCalibratedJobs.roots out eps C cp
local notation "large" => NativeAssignedCalibratedJobs.guard_ok q.addresses.size
local notation "seed" => (0 : Fin (capacity q D))
local notation "Y" => NativeAssignedPromotedJobs.family q P D δ seed good δ.coe_nonneg large η micro np
local notation "label" => NativeFiberJobs.handle Y T
local notation "page" => NativeAssignedInertAnchors.expanded q P D δ seed good δ.coe_nonneg large η micro np
local notation "dist" => fun a b => (NativeAssignedBatchRoads.reference out eps C cp a b).amount
local notation "routed" => NativeAssignedPhysicalOffers.routed out eps C cp δ η
local notation "roots" => NativeRetimeItineraryIndex.roots Y T
local notation "address" => fun a : Handle q D => (NativeRetimeItineraryIndex.book roots).get a.index
local notation "base" => NativeAssignedPromotedSourceBills.quote out eps C cp
local notation "store" => NativeAssignedPhysicalOffers.inventory out eps C cp δ η
local notation "paid" => fun a b => (adjacent base (buckets store) a b).amount
local notation "source" => (NativeAssignedCalibratedJobs.program out eps C cp δ η).source
local notation "pool" => List.finRange f.roots.size
local notation "rows" => NativeShadowMerge.records q limit
local notation "catalog" => NativeCatalogBoundaries.catalog rows
local notation "idx" => NativeRosterDirectory.build rows
local notation "receipt" => NativePhysicalOuterOffers.Receipt q limit idx
local notation "cell" => NativeAssignedWeightedSlots.Slot (arity q limit)
local notation "H" => Handle q D
local notation "event" => ℝ×H×H
local notation "rd" => NativeAssignedOuterPurchases.read out eps C cp
local notation "capacityAt" => NativeAssignedExteriorStockLinear.rate (q:=q) (limit:=limit) ε

local instance : DecidableEq (Member (NativeShadowMerge.records q limit)) := Classical.decEq _
local instance : Fintype (Member (NativeShadowMerge.records q limit)) :=
  Fintype.ofList (catalog).entries.attach (fun _ => List.mem_attach ..)

def events := (pool).flatMap (fun i => edges ((Y).trees i.val) (page i))
def debitRows := (events out eps C cp δ η).filterMap
  (fun e => (rd e.2.1 e.2.2).map (fun r => (r,e.1⁻¹)))
def missing := (((events out eps C cp δ η).filter (fun e => (rd e.2.1 e.2.2).isNone)).map
  (fun e => (dist e.2.1 e.2.2:ℝ)/e.1)).sum
def visits := NativeAssignedOuterPurchases.ledger (debitRows out eps C cp δ η)
def excess := ∑g : Member rows,∑k : Fin (arity q limit g),
  max 0 (NativeAssignedWeightedSlots.load (arity q limit) (visits out eps C cp δ η) ⟨g,k⟩-capacityAt g)*fee q limit g k

private theorem widths {A : Type} (t : NativeCappedForest.ClockTree) (pos : CompleteNativeGrid.PositiveWidths t)
    (name : MarkTree.Site t→Option A) (e : ℝ×A×A) (occurs : e∈edges t name) : 0<e.1 := by
  induction t with
  | vertex => contradiction
  | join l w r il ir =>
    rcases List.mem_append.mp occurs with earlier|last
    · rcases List.mem_append.mp earlier with first|middle
      · exact il pos.2.1 _ first
      · obtain ⟨p,_,rfl⟩ := List.mem_map.mp middle
        exact pos.1
    · exact ir pos.2.2 _ last

private theorem positive (e : event) (found : e∈events out eps C cp δ η) : 0<e.1 := by
  obtain ⟨i,_,here⟩ := List.mem_flatMap.mp found
  exact widths ((Y).trees i.val) ((Y).widths i) (page i) e here

theorem real_cost : (NativeAssignedIndexedAnchorRoads.total out eps C cp δ η:ℝ)=
    ((events out eps C cp δ η).map (fun e => (dist e.2.1 e.2.2:ℝ)/e.1)).sum := by
  let due := fun e : event => (dist e.2.1 e.2.2:ℝ)/e.1
  have one (i : Fin f.roots.size) : (NativeAssignedIndexedAnchorRoads.anchored out eps C cp δ η i:ℝ)=
      ((edges ((Y).trees i.val) (page i)).map due).sum := by
    simp only [NativeAssignedIndexedAnchorRoads.anchored,cost,NNReal.coe_list_sum,List.map_map,Function.comp_def,NNReal.coe_div]
    apply congrArg List.sum
    apply List.map_congr_left
    intro e found
    change _ / (e.1.toNNReal:ℝ)=_ / e.1
    rw [Real.coe_toNNReal _ (widths _ ((Y).widths i) _ e found).le]
  have add (xs : List (Fin f.roots.size)) : ((xs.map (NativeAssignedIndexedAnchorRoads.anchored out eps C cp δ η)).sum:ℝ)=
      ((xs.flatMap (fun i => edges ((Y).trees i.val) (page i))).map due).sum := by
    induction xs with
    | nil => simp
    | cons i xs ih => simp only [List.map_cons,List.sum_cons,NNReal.coe_add,List.flatMap_cons,List.map_append,List.sum_append,one,ih]
  exact add pool

theorem split : (NativeAssignedIndexedAnchorRoads.total out eps C cp δ η:ℝ)≤
    ((debitRows out eps C cp δ η).map (fun p => p.2*(p.1.fee idx:ℝ))).sum+missing out eps C cp δ η := by
  rw [real_cost]
  let due := fun e : event => (dist e.2.1 e.2.2:ℝ)/e.1
  have all (xs : List event) (valid : ∀e∈xs,0<e.1) :
      (xs.map due).sum≤((xs.filterMap (fun e => (rd e.2.1 e.2.2).map (fun r => (r,e.1⁻¹)))).map
        (fun p => p.2*(p.1.fee idx:ℝ))).sum+
      ((xs.filter (fun e => (rd e.2.1 e.2.2).isNone)).map due).sum := by
    induction xs with
    | nil => simp
    | cons e xs ih =>
      have rest := ih (fun u h => valid u (List.mem_cons_of_mem _ h))
      cases h : rd e.2.1 e.2.2 with
      | none =>
        simp only [List.filterMap_cons,h,Option.map_none,List.filter_cons,Option.isNone_none,ite_true,List.map_cons,List.sum_cons]
        linarith only [rest]
      | some r =>
        have bid : dist e.2.1 e.2.2≤r.fee idx := NativeAssignedOuterPurchases.quote out eps C cp _ _ r h
        have one : due e≤e.1⁻¹*(r.fee idx:ℝ) := by
          change _ / e.1≤_
          rw [div_eq_mul_inv,mul_comm]
          exact mul_le_mul_of_nonneg_left (by exact_mod_cast bid) (inv_nonneg.mpr (valid e List.mem_cons_self).le)
        simp only [List.filterMap_cons,h,Option.map_some,List.filter_cons,Option.isNone_some,Bool.false_eq_true,ite_false,List.map_cons,List.sum_cons]
        linarith only [one,rest]
  exact all _ (positive out eps C cp δ η)

theorem accounted :
    (NativeAssignedIndexedAnchorRoads.total out eps C cp δ η:ℝ) ≤
      ((catalog).entries.attach.map (NativeAssignedExteriorStockLinear.supply (q:=q) (limit:=limit) ε)).sum+
      (excess out eps C cp δ η+missing out eps C cp δ η) := by
  let price := fun k : cell => fee q limit k.1 k.2
  let loads := NativeAssignedWeightedSlots.load (arity q limit) (visits out eps C cp δ η)
  have sumcell (ks : List cell) (w : ℝ) :
      ((ks.map (fun k => (k,w))).map (fun p => p.2*price p.1)).sum=w*(ks.map price).sum := by
    induction ks with
    | nil => simp
    | cons k ks ih => simp only [List.map_cons,List.sum_cons,mul_add,ih]
  have receipt_cost (xs : List (receipt × ℝ)) :
      (xs.map (fun p => p.2*(p.1.fee idx:ℝ))).sum=
        ((NativeAssignedOuterPurchases.ledger xs).map (fun p => p.2*price p.1)).sum := by
    induction xs with
    | nil => rfl
    | cons u us ih =>
      simp only [NativeAssignedOuterPurchases.ledger,List.flatMap_cons,List.map_append,List.map_cons,List.sum_append,List.sum_cons] at ih ⊢
      rw [sumcell,←ih,NativeAssignedOuterStock.priced]
  have counted := NativeAssignedWeightedSlots.exact_cost (arity q limit) price (visits out eps C cp δ η)
  have separate (g : Member rows) (k : Fin (arity q limit g)) :
      loads ⟨g,k⟩*fee q limit g k≤capacityAt g*fee q limit g k+
        max 0 (loads ⟨g,k⟩-capacityAt g)*fee q limit g k := by
    rw [←add_mul]
    apply mul_le_mul_of_nonneg_right _ (NativeAssignedOuterStock.positive q limit g k)
    linarith only [le_max_right 0 (loads ⟨g,k⟩-capacityAt g)]
  have charges : (∑g : Member rows,∑k : Fin (arity q limit g),loads ⟨g,k⟩*fee q limit g k)≤
      (∑g : Member rows,NativeAssignedExteriorStockLinear.supply (q:=q) (limit:=limit) ε g)+excess out eps C cp δ η := by
    unfold excess
    rw [←Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro g _
    simp only [NativeAssignedExteriorStockLinear.supply,Finset.mul_sum,←Finset.sum_add_distrib]
    exact Finset.sum_le_sum (fun k _ => separate g k)
  let as := (catalog).entries.attach
  have uniq : as.Nodup := List.nodup_attach.mpr (List.Nodup.of_map NativeGroupRosters.Entry.node (catalog).unique)
  have all : as.toFinset=Finset.univ := by ext; simp [as]
  have budget : (as.map (NativeAssignedExteriorStockLinear.supply (q:=q) (limit:=limit) ε)).sum=
      ∑g : Member rows, NativeAssignedExteriorStockLinear.supply (q:=q) (limit:=limit) ε g := by
    rw [←List.sum_toFinset _ uniq,all]
  rw [←budget] at charges
  have paid := split out eps C cp δ η
  rw [receipt_cost] at paid
  change (NativeAssignedIndexedAnchorRoads.total out eps C cp δ η:ℝ) ≤
    ((visits out eps C cp δ η).map (fun p => p.2*price p.1)).sum+missing out eps C cp δ η at paid
  rw [counted] at paid
  change (NativeAssignedIndexedAnchorRoads.total out eps C cp δ η:ℝ) ≤
    (∑g : Member rows,∑k : Fin (arity q limit g),loads ⟨g,k⟩*fee q limit g k)+missing out eps C cp δ η at paid
  linarith only [charges,paid]

theorem input : (ε:ℝ)*(NativeAssignedIndexedAnchorRoads.total out eps C cp δ η:ℝ)≤
    249600*(q.addresses.size:ℝ)+(ε:ℝ)*(excess out eps C cp δ η+missing out eps C cp δ η) := by
  have stock := NativeAssignedExteriorStockLinear.input (NativeGraftPhysicalRouter.canonical q limit ε) eps
  have actual := mul_le_mul_of_nonneg_left (accounted out eps C cp δ η) ε.coe_nonneg
  rw [mul_add] at actual
  exact actual.trans (add_le_add_right stock _)

end UndirectedSSSP.NativeAssignedIndexedExteriorDebits
