import NativeAssignedPaintedGates
import NativeAssignedExteriorStockLinear

/-! Sum actual physical fares over all exterior catalogue entries.
The two parity sums telescope on the painted tree, whose inner-pocket
links retain their full fares and number of occurrences. -/
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1800000
namespace UndirectedSSSP.NativeAssignedPaintedBudget
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeShadowSeeds (seed back)
open NativeMergeHierarchy (Tree Link)
open NativeRecordLegs (Outer)
open NativePreplacementClocks (weight)
open NativeGroupRosters (Entry walk)
open NativeAssignedPaintedGates (blank paint scale fee)
open NativeExteriorMassRatios (bill live)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s} {q : mask.Quotient}
  {limit : Nat} {p : NativeVariableCenters.Prepared q (seed q limit) (back q limit)}
  {idx : NativeAtomCapIndex.Compiled q limit} {ε : ℝ≥0} (b : NativeAtomBank.Bank q limit p idx ε)
local notation "rows" => NativeShadowMerge.records q limit
local notation "roots" => NativeCatalogBoundaries.trees rows
local notation "cat" => NativeCatalogBoundaries.catalog rows
local notation "source" => NativeGraftCombinedForest.tree b
local notation "price" => (scale (q:=q) (limit:=limit))
local notation "fare" => fun h : Nat=>(NativeShadowFinish.price q limit h:ℝ)
local notation "O" => NativeGraftSourceProgram.oldCount q
local notation "J" => NativeShadowMerge.Id q

def raw (k : Nat) : Outer q→Option Nat→ℝ
  | .leaf _,_ => 0
  | .join l e r,p =>
    (if live k p e.height then weight (source (.join l e r))/price e.height else 0)+
      raw k l (some e.height)+raw k r (some e.height)

def ratio (k : Nat) (a : Entry O J) : ℝ :=
  match a.tree with
  | .leaf _ => 0
  | .join l e r => if 0<e.height ∧ e.height%2=k then weight (source (.join l e r))/price e.height else 0

private theorem walked (k : Nat) (t : Outer q) (p : Option NativeGroupRosters.Parent) (start : Nat)
    (tail : List (Entry O J)) :
    ((walk t p start tail).entries.map (ratio b k)).sum=raw b k t (p.map Prod.snd)+(tail.map (ratio b k)).sum := by
  induction t generalizing p start tail with
  | leaf => simp [walk,ratio,raw]
  | join l e r il ir =>
    simp only [walk,ir,il,Option.map_some,NativeHeightRosters.owner_height,raw,NativeHeightRosters.shared_height]
    by_cases shared : p.map Prod.snd=some e.height
    · simp [shared,live] <;> ring
    · by_cases qualify : 0<e.height ∧ e.height%2=k
      · simp [shared,qualify,ratio,live] <;> ring
      · simp [shared,qualify,ratio,live] <;> ring

private theorem inventory (k : Nat) (ts : List (Outer q)) (start : Nat) (tail : List (Entry O J)) :
    ((NativeForestCatalog.run ts start tail).entries.map (ratio b k)).sum=
      (ts.map (fun t=>raw b k t none)).sum+(tail.map (ratio b k)).sum := by
  induction ts generalizing start tail with
  | nil => simp [NativeForestCatalog.run]
  | cons t ts ih => simp only [NativeForestCatalog.run,ih,walked,List.map_cons,List.sum_cons,Option.map_none] <;> ring

private theorem blank_bill {N : Nat} (t : NativeAssignedPaintedGates.RealTree N) (k : Nat) (p : Option Nat) :
    bill NativeAssignedPaintedGates.fee price k (blank t) p=0 := by
  induction t generalizing p with
  | leaf => rfl
  | join l e r il ir =>
    change (if live k p 0 then _ else 0)+bill _ _ _ (blank l) (some 0)+bill _ _ _ (blank r) (some 0)=0
    simp [live,il,ir]

private theorem inactive (k : Nat) (t : Outer q) (none_ : ∀e∈t.links,e.height=0) (p : Option Nat) :
    raw b k t p=0 := by
  induction t generalizing p with
  | leaf => rfl
  | join l e r il ir =>
    have self := none_ e List.mem_cons_self
    have left := il (fun z h=>none_ z (List.mem_cons_of_mem _ (List.mem_append_left _ h))) (some e.height)
    have right := ir (fun z h=>none_ z (List.mem_cons_of_mem _ (List.mem_append_right _ h))) (some e.height)
    rw [self] at left right
    simp only [raw,self,live,Nat.lt_irrefl,false_and,ite_false,left,right,add_zero]

theorem painted (k : Nat) (t : Outer q) (ord : t.Ordered) (p : Option Nat) :
    raw b k t p=bill fee price k (paint b t) p := by
  induction t generalizing p with
  | leaf => exact (blank_bill _ _ _).symm
  | join l e r il ir =>
    by_cases zero : e.height=0
    · have empty := inactive b k (.join l e r) (fun a ha=>Nat.eq_zero_of_le_zero
        ((NativeGraftSourceHierarchy.under ord ha).trans_eq zero)) p
      rw [empty,paint,if_pos zero,blank_bill]
    · have mass := (NativeAssignedPaintedGates.mass (paint b (.join l e r))).trans
        (congrArg weight (NativeAssignedPaintedGates.exact_tree b (.join l e r)))
      rw [paint,if_neg zero] at mass ⊢
      rw [raw,bill,mass,il ord.1,ir ord.2.1] <;> rfl

theorem parity (eps : 0<ε) (k : Nat) :
    ((cat).entries.map (ratio b k)).sum≤4*(129*(q.addresses.size:ℝ)) := by
  let ts := roots
  have count (rs : List (Outer q)) (listed : rs⊆ts) :
      (rs.map (fun t=>raw b k t none)).sum≤4*(((rs.map source).flatMap Tree.links).length:ℝ) := by
    induction rs with
    | nil => simp
    | cons t rs ih =>
      have atT := listed List.mem_cons_self
      have single := NativeAssignedPaintedGates.parity b eps t atT k
      rw [←painted b k t (NativeIntegerRouting.ordered rows t atT)] at single
      have rest := ih (fun x hx=>listed (List.mem_cons_of_mem _ hx))
      simp only [List.map_cons,List.flatMap_cons,List.sum_cons,List.length_append,Nat.cast_add,mul_add]
      exact add_le_add single rest
  have full := (NativeGraftCombinedRoster.partition b eps).length_eq
  rw [NativeGraftCombinedRoster.flat,List.length_append,List.length_finRange] at full
  have names : NativeGraftCombinedNames.Count q≤129*q.addresses.size := by
    have v := (NativeRadialCompiler.referenceGraph q).reference.index.size_le
    unfold NativeGraftCombinedNames.Count NativeGraftSourceProgram.oldCount
    omega
  have linkCount := NativeSubatomScaleSource.volume (ts.map source)
  change ((ts.map source).flatMap Tree.leaves).length+_=NativeGraftCombinedNames.Count q at full
  have size : (((ts.map source).flatMap Tree.links).length:ℝ)≤129*(q.addresses.size:ℝ) := by
    exact_mod_cast (show ((ts.map source).flatMap Tree.links).length≤129*q.addresses.size by omega)
  have all := inventory b k ts 0 []
  change ((cat).entries.map (ratio b k)).sum=_ at all
  rw [all,List.map_nil,List.sum_nil,add_zero]
  exact (count ts (fun _ h=>h)).trans (mul_le_mul_of_nonneg_left size (by norm_num))

variable (C : Nat) (cp : 0<C)
local notation "unitAt" => NativeBufferedScaleSlots.unit (NativeBufferedScaleSlots.slots b C cp) (NativeBufferedWidths.width idx ε)

def calibrated (a : NativeForestCatalog.Member cat) : ℝ :=
  match a.val.tree with
  | .leaf _ => 0
  | .join l e r => if 0<e.height then weight (source (.join l e r))/(unitAt e.height a.val.node) else 0

private theorem positive_mass (t : Outer q) : 0≤weight (source t) :=
  List.sum_nonneg (fun x hx=>by obtain ⟨e,_,rfl⟩ := List.mem_map.mp hx;exact e.id.coe_nonneg)

theorem local_bound (eps : 0<ε) (a : NativeForestCatalog.Member cat) :
    (ε:ℝ)*calibrated b C cp a≤670*(ratio b 0 a.val+ratio b 1 a.val) := by
  cases tree_ : a.val.tree with
  | leaf => simp [calibrated,ratio,tree_]
  | join l e r =>
    by_cases high : 0<e.height
    swap
    · simp [calibrated,ratio,tree_,high]
    have floor := NativeAssignedExteriorStockLinear.at_native b C cp eps a tree_ high
    let u := unitAt e.height a.val.node
    let M := weight (source (.join l e r))
    have pm : 0≤M := positive_mass b _
    have small : 0<(ε:ℝ) := by exact_mod_cast eps
    have bounds := NativeShadowFinish.bound q limit (NativeRosterDirectory.build rows) a l r e tree_
      ⟨0,NativeRosterFinish.size_positive rows _ a l r e tree_⟩
    have real : 0<fare e.height := by exact_mod_cast NativeOuterMetric.positive q limit _ bounds high
    have inUnit : 1/u≤64/((ε:ℝ)*fare e.height) := by
      simpa only [NativeAssignedExteriorStockLinear.rate,tree_,if_pos high] using floor.2
    have total : ratio b 0 a.val+ratio b 1 a.val=M/price e.height := by
      rcases Nat.mod_two_eq_zero_or_one e.height with h|h <;> simp [ratio,tree_,high,h,M]
    simp only [calibrated,tree_,ite_eq_left high,total]
    change (ε:ℝ)*(M/u)≤670*(M/((335/32:ℝ)*fare e.height))
    calc
      (ε:ℝ)*(M/u)=(ε:ℝ)*(M*(1/u)) := by ring
      _≤(ε:ℝ)*(M*(64/((ε:ℝ)*fare e.height))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left inUnit pm) small.le
      _=_ := by field_simp [small.ne',real.ne'] <;> ring

theorem input (eps : 0<ε) (C : Nat) (cp : 0<C) :
    (ε:ℝ)*((cat).entries.attach.map (calibrated b C cp)).sum≤691440*(q.addresses.size:ℝ) := by
  have list (xs : List (NativeForestCatalog.Member cat)) :
      (ε:ℝ)*(xs.map (calibrated b C cp)).sum≤670*((xs.map (fun a=>ratio b 0 a.val)).sum+(xs.map (fun a=>ratio b 1 a.val)).sum) := by
    induction xs with
    | nil => simp
    | cons a xs ih =>
      have one := local_bound b C cp eps a
      simp only [List.map_cons,List.sum_cons,mul_add]
      linarith only [one,ih]
  have paid := list (cat).entries.attach
  simp only [List.attach_map_val] at paid
  linarith only [paid,parity b eps 0,parity b eps 1]

end UndirectedSSSP.NativeAssignedPaintedBudget
