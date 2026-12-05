import NativeAssignedPhysicalOffers
import NativeAssignedOuterStock

/-! Aggregate the exterior quotations returned for the actual adjacent
requests, retaining both the endpoint reserves and the crossed DFS gaps.
Multiplicity is the observed sum of inverse widths at each catalogue slot. -/
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1800000
namespace UndirectedSSSP.NativeAssignedOuterPurchases
open scoped NNReal BigOperators
open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupKeys (Member)
open NativeGraftedClocks (Forest)
open NativeGraftedNames (Directory)
open NativeMemoryGraft (Fees)
open NativeMemoryJobs (Handle capacity)
open NativeCertificateRouter (Quote)
open NativeRetimeMixedService (Offer adjacent buckets)
open NativeAssignedOuterStock (arity budget fee debit)
open NativeAssignedPhysicalOffers (winner candidates inventory)
open NativeAdjacentBoundaries (edges)
variable {n m : Nat} {s : Fin n} {es : InputEdges n m ℝ≥0} {mask : SourceMask es s} {q : mask.Quotient}
  {limit : Nat} {ε : ℝ≥0}
  {f : Forest (NativeGraftPhysicalRouter.canonical q limit ε)} {d : Directory _ f} {fees : Fees q ε}
  (out : NativeMemoryGraft.Output f d fees) (eps : 0<ε) (C : Nat) (cp : 0<C)
local notation "D" => out.forest eps
local notation "fresh" => NativePreplacementGraft.build C cp out eps
local notation "P" => NativeRadialCompiler.parameters q.addresses.size
local notation "T" => NativeRoles.table (NativeGroupedSolve.geometry q P)
local notation "clocks" => NativePreplacementGraft.trees out C cp
local notation "fit" => NativePreplacementGraft.fits C cp out eps
local notation "copy" => NativePreplacementRoster.copy q D clocks fit (fresh).shapes (fresh).positive
local notation "rows" => NativeShadowMerge.records q limit
local notation "idx" => NativeRosterDirectory.build rows
local notation "receipt" => NativePhysicalOuterOffers.Receipt q limit idx
local notation "cell" => NativeAssignedWeightedSlots.Slot (arity q limit)
local notation "base" => NativeAssignedPromotedSourceBills.quote out eps C cp
local notation "H" => Handle q fresh

local instance : DecidableEq (Member (NativeShadowMerge.records q limit)) := Classical.decEq _
local instance : Fintype (Member (NativeShadowMerge.records q limit)) :=
  Fintype.ofList (NativeCatalogBoundaries.catalog rows).entries.attach (fun _ => List.mem_attach ..)

def read (a b : H) : Option receipt :=
  match h : NativePhysicalOuterOffers.readQuote out eps (copy a) (copy b) with
  | none => none
  | some z => some (Classical.choose (NativePhysicalOuterOffers.receipt out eps _ _ z h))

theorem quote (a b : H) (r : receipt) (found : read out eps C cp a b=some r) :
    (winner out eps C cp a b).road.amount≤r.fee idx := by
  unfold read at found
  split at found
  · contradiction
  · rename_i z eq
    obtain rfl := Option.some.inj found
    rw [(Classical.choose_spec (NativePhysicalOuterOffers.receipt out eps _ _ z eq)).1]
    let row : Offer _ _ := ⟨copy a,copy b,z⟩
    apply NativeAssignedPhysicalOffers.cheaper out eps C cp a b row _ rfl rfl
    apply List.mem_append_left
    apply List.mem_append_left
    simp [NativePhysicalOuterOffers.reader,eq,row]

variable (δ : ℝ≥0) (η : ℝ)
local notation "micro" => NativeMemoryRegistration.micro q
local notation "np" => NativeMemoryRegistration.micro_positive q
local notation "good" => NativeAssignedCalibratedJobs.roots out eps C cp
local notation "large" => NativeAssignedCalibratedJobs.guard_ok q.addresses.size
local notation "seed" => (0 : Fin (capacity q fresh))
local notation "Y" => NativeAssignedPromotedJobs.family q P fresh δ seed good δ.coe_nonneg large η micro np
local notation "label" => NativeFiberJobs.handle Y T
local notation "store" => inventory out eps C cp δ η
local notation "paid" => adjacent base (buckets store)

def word (i : Fin f.roots.size) := edges ((Y).trees i.val) (label i)
def assigned (i : Fin f.roots.size) : List (receipt × ℝ) :=
  (word out eps C cp δ η i).filterMap fun e =>
    (read out eps C cp e.2.1 e.2.2).map (fun r => (r,e.1⁻¹))

def residual (i : Fin f.roots.size) : ℝ :=
  (((word out eps C cp δ η i).filter (fun e => (read out eps C cp e.2.1 e.2.2).isNone)).map
    fun e => ((paid e.2.1 e.2.2).amount:ℝ)/e.1).sum

def ledger (xs : List (NativePhysicalOuterOffers.Receipt q limit (NativeRosterDirectory.build (NativeShadowMerge.records q limit)) × ℝ)) :
    List (cell × ℝ) :=
  xs.flatMap fun p => (debit q limit p.1).map (fun k => (k,p.2))

theorem charged (xs : List (receipt × ℝ)) :
    (xs.map (fun p => p.2*(p.1.fee idx:ℝ))).sum≤
      ∑g : Member rows,NativeAssignedWeightedSlots.peak (arity q limit) (ledger xs) g*budget q limit g := by
  let price := fun k : cell => fee q limit k.1 k.2
  have split (ls : List cell) (w : ℝ) :
      ((ls.map (fun k => (k,w))).map (fun p => p.2*price p.1)).sum=w*(ls.map price).sum := by
    induction ls with
    | nil => simp
    | cons k ls ih => simp only [List.map_cons,List.sum_cons,mul_add,ih]
  have eq : (xs.map (fun p => p.2*(p.1.fee idx:ℝ))).sum=((ledger xs).map (fun p => p.2*price p.1)).sum := by
    induction xs with
    | nil => rfl
    | cons u us ih =>
      simp only [ledger,List.flatMap_cons,List.map_append,List.map_cons,List.sum_append,List.sum_cons] at ih ⊢
      rw [split,←ih,NativeAssignedOuterStock.priced]
  rw [eq]
  exact NativeAssignedWeightedSlots.bounded _ price _ (fun k => NativeAssignedOuterStock.positive q limit k.1 k.2)
    _ (NativeAssignedOuterStock.funded q limit)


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

theorem width (i : Fin f.roots.size) (e : ℝ×H×H) (actual : e∈word out eps C cp δ η i) : 0<e.1 :=
  widths ((Y).trees i.val) ((Y).widths i) (label i) e actual

theorem purchase (i : Fin f.roots.size) (e : ℝ×H×H) (actual : e∈word out eps C cp δ η i) :
    (paid e.2.1 e.2.2).amount≤(winner out eps C cp e.2.1 e.2.2).road.amount := by
  have appears : let xs := ((NativeRetimeItineraryIndex.roots Y T).get i).filterMap id
                 e.2∈xs.zip xs.tail := by
    let ix : Fin (fresh).count := i
    let raw := (NativeRetimeItineraryIndex.roots Y T).get ix
    have order : raw.filterMap id=NativeReserveMetricBounds.names ((Y).trees ix.val) (label ix) :=
      congrArg (List.filterMap id) (NativeRetimeItineraryIndex.atRoot Y T ix)
    have recorded := List.mem_map_of_mem (f:=Prod.snd) actual
    change e.2∈(raw.filterMap id).zip (raw.filterMap id).tail
    rw [order,←NativeAdjacentBoundaries.partition]
    exact recorded
  have offered := NativeAssignedPhysicalOffers.issued out eps C cp δ η i _ _ appears
  exact NativeRetimeMixedService.purchased base store _ offered

private theorem compareOne (i : Fin f.roots.size) (e : ℝ×H×H) (actual : e∈word out eps C cp δ η i)
    (r : receipt) (found : read out eps C cp e.2.1 e.2.2=some r) :
    ((paid e.2.1 e.2.2).amount:ℝ)/e.1≤e.1⁻¹*(r.fee idx:ℝ) := by
  have cheaper := (purchase out eps C cp δ η i e actual).trans (quote out eps C cp _ _ r found)
  have pos := width out eps C cp δ η i e actual
  rw [div_eq_mul_inv,mul_comm]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast cheaper) (inv_nonneg.mpr pos.le)

theorem split (i : Fin f.roots.size) :
    NativeAdjacentAllowance.bill (fun a b => (paid a b).amount) ((Y).trees i.val) (label i)≤
      ((assigned out eps C cp δ η i).map (fun p => p.2*(p.1.fee idx:ℝ))).sum+residual out eps C cp δ η i := by
  let rd := read out eps C cp
  let due := fun e : ℝ×H×H => ((paid e.2.1 e.2.2).amount:ℝ)/e.1
  have all (xs : List (ℝ×H×H)) (valid : ∀e∈xs,e∈word out eps C cp δ η i) :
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
        have one : due e≤e.1⁻¹*(r.fee idx:ℝ) := compareOne out eps C cp δ η i e (valid e List.mem_cons_self) r h
        simp only [List.filterMap_cons,h,Option.map_some,List.filter_cons,Option.isNone_some,Bool.false_eq_true,ite_false,List.map_cons,List.sum_cons]
        linarith only [one,rest]
  exact all _ (fun _ h => h)

theorem rawProgram (i : Fin f.roots.size) :
    let code := NativeAssignedPhysicalOffers.compile out eps C cp δ η i
    NativeCappedRecursiveCredit.budget code.depth code.program≤70*(OrderedCuts.rank.lpack ((Y).trees i.val):ℝ)+
      48*(((assigned out eps C cp δ η i).map (fun p => p.2*(p.1.fee idx:ℝ))).sum+residual out eps C cp δ η i) := by
  intro code
  let Q := NativeAssignedMixedRouting.quotes Y T (NativeAssignedCalibratedJobs.program out eps C cp δ η).source base store
  let quoteAt := fun a b => (Q i a b).amount
  have affordable := NativeAdjacentAllowance.actual quoteAt ((Y).trees i.val) ((Y).widths i)
    (NativeAssignedMixedProgram.hierarchy out eps C cp δ η i) (label i)
  change NativeAssignedMixedProgram.allowance out eps C cp δ η store i≤
    11*(OrderedCuts.rank.lpack ((Y).trees i.val):ℝ)+8*NativeAdjacentAllowance.bill quoteAt _ _ at affordable
  rw [NativeAssignedMixedRouting.bill Y T (NativeAssignedCalibratedJobs.program out eps C cp δ η).source base store i] at affordable
  have funds := NativeAssignedMixedProgram.credit out eps C cp δ η store i
  have localBill := split out eps C cp δ η i
  change NativeCappedRecursiveCredit.budget (NativeAssignedMixedProgram.compile out eps C cp δ η store i).depth
    (NativeAssignedMixedProgram.compile out eps C cp δ η store i).program≤_
  linarith only [affordable,funds,localBill]

theorem program (i : Fin f.roots.size) :
    let code := NativeAssignedPhysicalOffers.compile out eps C cp δ η i
    NativeCappedRecursiveCredit.budget code.depth code.program≤70*(OrderedCuts.rank.lpack ((Y).trees i.val):ℝ)+
      48*((∑g : Member rows,NativeAssignedWeightedSlots.peak (arity q limit)
        (ledger (assigned out eps C cp δ η i)) g*budget q limit g)+residual out eps C cp δ η i) := by
  have funded := rawProgram out eps C cp δ η i
  have groups := charged (q:=q) (limit:=limit) (assigned out eps C cp δ η i)
  exact funded.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add groups le_rfl) (by norm_num : (0:ℝ)≤48)))

end UndirectedSSSP.NativeAssignedOuterPurchases
