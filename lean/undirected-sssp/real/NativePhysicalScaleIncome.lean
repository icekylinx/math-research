import NativePhysicalIncomeFunding
import NativeAdjacentPhysicalPlan

/-! Transfer the actual packet-income bound to the same normalized
scale allowance. The four units of flat credit per physical leaf pay
all child headers; the remaining credit is charged only at owned clocks. -/
noncomputable section
set_option maxHeartbeats 2200000
set_option quotPrecheck false
namespace UndirectedSSSP.NativePhysicalScaleIncome
open scoped NNReal
open NativeColdGeometry (Tree View)
open NativeColdRegistration (Valid)
open NativePhysicalPacketStreams (words)
open NativePhysicalViewBudget (potential)
open NativeReserveMetricBounds (span names)
open NativeScaleRoots (Metric Header Level prepare assign select compute)
open NativePhysicalRetime (T original flag metricMass)
open NativeScaleClocks (clocks allowance owns)
open MarkTree (Site)
open OrderedCuts (rank)
variable {A : Type}

def raw (dist : A→A→ℝ≥0) (read : Nat→Option A) : Option ℝ→Nat→Tree→ℝ
  | _,_,.vertex _ => 4
  | p,lo,.join l w r =>
    (if p=some w then 0 else 6+6*(span dist (names (.join l w r) (fun x => read (lo+rank x))):ℝ)/w)+
      raw dist read (some w) lo l+raw dist read (some w) (lo+rank.lpack l) r

theorem raw_nonnegative (dist : A→A→ℝ≥0) (read : Nat→Option A) (p : Option ℝ) (lo : Nat)
    (t : Tree) (positive : CompleteNativeGrid.PositiveWidths t) : 0≤raw dist read p lo t := by
  induction t generalizing p lo with
  | vertex => norm_num [raw]
  | join l w r il ir =>
    have left := il (some w) lo positive.2.1
    have right := ir (some w) (lo+rank.lpack l) positive.2.2
    have pos := positive.1
    simp only [raw]
    split <;> positivity

theorem view (dist : A→A→ℝ≥0) (read : Nat→Option A) (reserve : Nat→ℝ)
    {p : Option ℝ} {t : Tree} (v : View A p t) (id lo : Nat)
    (positive : CompleteNativeGrid.PositiveWidths t) (valid : Valid read reserve id lo v) :
    potential dist v≤raw dist read p lo t := by
  induction t generalizing p id lo with
  | vertex b =>
    cases v with
    | quiet => norm_num [potential,raw]
    | real => exact le_rfl
  | join l w r il ir =>
    cases v with
    | quiet => exact raw_nonnegative dist read p lo _ positive
    | share w j band left right =>
      have a := il left _ _ positive.2.1 valid.2.2.1
      have b := ir right _ _ positive.2.2 valid.2.2.2
      simpa only [potential,raw,ite_true,zero_add] using add_le_add a b
    | clock w pos rad j band left right =>
      have a := il left _ _ positive.2.1 valid.2.2.2.2.1
      have b := ir right _ _ positive.2.2 valid.2.2.2.2.2
      have actual := NativePhysicalPacketStreams.actual read reserve (.clock w pos rad j band left right) id lo valid
      change names (.join l w r) (fun x => read (lo+rank x))=words left++words right at actual
      simp only [potential,raw,ite_eq_right valid.2.2.1,actual]
      exact add_le_add (add_le_add le_rfl a) b

theorem read_names {t u : Tree} (fit : NativeRetimePayment.Fits t u) (read : Nat→Option A) (lo : Nat) :
    names u (fun x => read (lo+rank x))=names t (fun x => read (lo+rank x)) := by
  induction fit generalizing lo with
  | leaf => rfl
  | @join l r L R h u lower upper left right il ir =>
    simp only [names,NativeColdLeaves.listed,List.filterMap_append,Function.comp_def,rank]
    have a := il lo
    have b := ir (lo+rank.lpack l)
    simp only [names,Function.comp_def,Nat.add_assoc,NativeRetimePayment.size left] at a b ⊢
    exact congrArg₂ List.append a b

def Fits (dist : A→A→ℝ≥0) (read : Nat→Option A) : Nat→T→Prop
  | _,.leaf _ => True
  | lo,.join l e r =>
    (span dist (names (original (.join l e r)) (fun x => read (lo+rank x))):ℝ)≤metricMass (.join l e r) ∧
      Fits dist read lo l ∧ Fits dist read (lo+rank.lpack (original l)) r

theorem source (quote dist : A→A→ℝ≥0) (read : Nat→Option A) (lo : Nat)
    (t : Tree) (positive : CompleteNativeGrid.PositiveWidths t) (name : Site t→Option A)
    (numbered : ∀x,read (lo+rank x)=name x)
    (agrees : NativeAdjacentPhysicalPlan.Agrees quote dist t name) :
    Fits dist read lo (NativeAdjacentRetime.metric quote t positive name) := by
  induction t generalizing lo with
  | vertex => trivial
  | join l w r il ir =>
    obtain ⟨left,right⟩ := NativeAdjacentPhysicalPlan.split quote dist name agrees
    refine ⟨?_,il lo positive.2.1 (name ∘ Site.left) (fun x => numbered (.left x)) left,?_⟩
    · have same : (fun x => read (lo+rank x))=name := funext numbered
      change (span dist (names (original (NativeAdjacentRetime.metric quote (.join l w r) positive name))
        (fun x => read (lo+rank x))):ℝ)≤metricMass (NativeAdjacentRetime.metric quote (.join l w r) positive name)
      rw [show original (NativeAdjacentRetime.metric quote (.join l w r) positive name)=.join l w r from
        NativeAdjacentRetime.shape quote (.join l w r) positive name,same,
        NativeAdjacentRetimeMass.exact,NativeAdjacentRetimeMass.congruent quote dist agrees]
    · change Fits dist read (lo+rank.lpack (original (NativeAdjacentRetime.metric quote l positive.2.1 (name ∘ Site.left)))) _
      rw [show original (NativeAdjacentRetime.metric quote l positive.2.1 (name ∘ Site.left))=l from
        NativeAdjacentRetime.shape quote l positive.2.1 (name ∘ Site.left)]
      exact ir (lo+rank.lpack l) positive.2.2 (name ∘ Site.right)
        (fun x => by simpa only [Function.comp_def,rank,Nat.add_assoc] using numbered (.right x)) right

theorem assigned (dist : A→A→ℝ≥0) (read : Nat→Option A) (p : Option Header) (lo : Nat) (t : T)
    (safe : NativeScaleMass.Safe 2 p (assign p (prepare 2 (by decide) t)))
    (fits : Fits dist read lo t) :
    raw dist read (p.map (fun h => h.tape.unit)) lo ((clocks (assign p (prepare 2 (by decide) t))).erase flag)≤
      4*rank.lpack (original t)+6*allowance p (assign p (prepare 2 (by decide) t)) := by
  induction t generalizing p lo with
  | leaf => norm_num [raw,prepare,assign,clocks,NativeMergeHierarchy.Tree.erase,original,rank.lpack,allowance]
  | join l e r il ir =>
    let d := compute 2 (by decide) e.height (prepare 2 (by decide) l) (prepare 2 (by decide) r)
    let v := select d p
    let left := (clocks (assign (some v.now) (prepare 2 (by decide) l))).erase flag
    let right := (clocks (assign (some v.now) (prepare 2 (by decide) r))).erase flag
    have leftFit := NativeRetimePayment.aligned (NativeScaleDivergence.calibrated 2 (by decide) l (some v.now) safe.2.2.2.2.2.1)
    have sameSize : rank.lpack left=rank.lpack (original l) := NativeRetimePayment.size leftFit
    have a := il (some v.now) lo safe.2.2.2.2.2.1 fits.2.1
    have b := ir (some v.now) (lo+rank.lpack (original l)) safe.2.2.2.2.2.2 fits.2.2
    change raw dist read (some v.now.tape.unit) lo left≤_ at a
    change raw dist read (some v.now.tape.unit) (lo+rank.lpack (original l)) right≤_ at b
    have node : v.node=d := NativeScaleDivergence.node_selected d p
    have pos : 0<v.now.tape.unit := safe.1.positive.trans_le (safe.1.ladder.at_least safe.1.positive)
    have align := NativeRetimePayment.aligned (NativeScaleDivergence.calibrated 2 (by decide) (.join l e r) p safe)
    have same := read_names align read lo
    have spans : (span dist (names (.join left v.now.tape.unit right) (fun x => read (lo+rank x))):ℝ)≤v.node.span := by
      have cost := NativeRetimeScaleSafety.fitsNode (t:=.join l e r) (by decide)
      have nn := NNReal.coe_nonneg (span dist (names (original (.join l e r)) (fun x => read (lo+rank x))))
      have paid := fits.1
      change 2*metricMass (.join l e r)≤d.span at cost
      change names (.join left v.now.tape.unit right) (fun x => read (lo+rank x))=_ at same
      rw [same,node]
      linarith
    have amount : 6+6*(span dist (names (.join left v.now.tape.unit right) (fun x => read (lo+rank x))):ℝ)/v.now.tape.unit≤
        6*(3+v.node.span/v.now.tape.unit) := by
      have paid := div_le_div_of_nonneg_right spans pos.le
      calc
        _=6+6*((span dist (names (.join left v.now.tape.unit right) (fun x => read (lo+rank x))):ℝ)/v.now.tape.unit) := by ring
        _≤6+6*(v.node.span/v.now.tape.unit) := add_le_add le_rfl (mul_le_mul_of_nonneg_left paid (by norm_num))
        _≤_ := by linarith
    change (if p.map (fun h => h.tape.unit)=some v.now.tape.unit then 0 else
        6+6*(span dist (names (.join left v.now.tape.unit right) (fun x => read (lo+rank x))):ℝ)/v.now.tape.unit)+
      raw dist read (some v.now.tape.unit) lo left+raw dist read (some v.now.tape.unit) (lo+rank.lpack left) right≤
      4*(rank.lpack (original l)+rank.lpack (original r):Nat)+6*((if owns p v then 3+v.node.span/v.now.tape.unit else 0)+
        allowance (some v.now) (assign (some v.now) (prepare 2 (by decide) l))+
        allowance (some v.now) (assign (some v.now) (prepare 2 (by decide) r)))
    rw [sameSize]
    by_cases shared : p.map (fun h => h.tape.unit)=some v.now.tape.unit
    · have no : owns p v=false := by cases p <;> simp_all [owns]
      simp only [shared,ite_true,no,Bool.false_eq_true,ite_false,Nat.cast_add]
      linarith
    · have yes : owns p v=true := by cases p <;> simp_all [owns]
      simp only [shared,ite_false,yes,ite_true,Nat.cast_add]
      linarith

end UndirectedSSSP.NativePhysicalScaleIncome
