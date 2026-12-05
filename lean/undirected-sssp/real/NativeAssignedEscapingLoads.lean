import NativeAssignedRootResidents
import NativeAssignedIndexedSeamBills
import NativeAssignedNativeZero

/-! Partition each original subtree's crossings on the actual paid journal.
Crossings touching the retained physical image draw at most two inverse
native units in total. Every other crossing has both endpoint occurrences
outside that image and one original endpoint inside. -/
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1600000
namespace UndirectedSSSP.NativeAssignedEscapingLoads
open scoped NNReal
open NativeAdjacentBoundaries (edges)
open NativeAssignedAnchorShortcuts (dated)
open ExecutableFrontend (InputEdges SourceMask)
open NativeGraftedClocks (Forest)
open NativeGraftedNames (Directory)
open NativeMemoryGraft (Fees)
open NativeMemoryJobs (Handle capacity)
open AffordablePlacement (Container)
open MarkTree (Site)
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
local notation "H" => Handle q D
local notation "pool" => List.finRange f.roots.size
local notation "treeAt" => (Y).trees


local notation "R" => NativeAssignedIndexedSeamBills.Row out eps C cp δ η
local notation "events" => NativeAssignedIndexedSeamBills.localRows out eps C cp δ η
local notation "zone" => NativeAssignedRootResidents.region q P D δ seed good δ.coe_nonneg large η micro
local notation "home" => NativeAssignedNativeZero.sourceKey out eps C cp
open NativeAssignedPacketSeams (bit)
open NativeAssignedWeightedSeams (crossing)
open NativeAssignedResidentContainers (atKey)

def sourceBit (i : Fin f.roots.size) (c : Container ((D).trees i.val)) (a : H) : Bool := by
  classical exact decide (atKey i.val c (home a))
local notation "marked" => sourceBit out eps C cp

def crosses (i : Fin f.roots.size) (c : Container ((D).trees i.val)) (e : R i) := marked i c e.2.1.2!=marked i c e.2.2.2
local notation "cross" => crosses out eps C cp δ η

private theorem reads {t : NativeCappedForest.ClockTree} {A : Type} (label : Site t→Option A)
    (e : ℝ×(Site t×A)×(Site t×A)) (inside : e∈edges t (dated label)) :
    label e.2.1.1=some e.2.1.2 ∧ label e.2.2.1=some e.2.2.2 := by
  obtain ⟨x,y,l,r,_⟩:=NativeAssignedAnchorShortcuts.edge_sites t (dated label) e inside
  have aux (x : Site t) (z : Site t×A) (h : dated label x=some z) : label z.1=some z.2 := by
    obtain ⟨a,found,eq⟩:=Option.map_eq_some_iff.mp h
    change (x,a)=z at eq
    cases eq
    exact found
  exact ⟨aux x _ l,aux y _ r⟩

theorem resident (i : Fin f.roots.size) (c : Container ((D).trees i.val)) (e : R i) (posted : e∈events i) :
    (bit (zone i.val c) e.2.1.1=true → marked i c e.2.1.2=true) ∧
    (bit (zone i.val c) e.2.2.1=true → marked i c e.2.2.2=true) := by
  obtain ⟨left,right⟩:=reads (page i) e posted
  have one (x : Site (treeAt i.val)) (a : H) (hit : page i x=some a) (inside : bit (zone i.val c) x=true) :
      marked i c a=true := by
    classical
    have belongs : (zone i.val c).Holds x := of_decide_eq_true inside
    exact decide_eq_true (NativeAssignedRootResidents.actual q P D δ seed good δ.coe_nonneg large η micro np i c x a hit belongs)
  exact ⟨one _ _ left,one _ _ right⟩

def escaped (i : Fin f.roots.size) (c : Container ((D).trees i.val)) (e : R i) :=
  cross i c e && !(crossing (zone i.val c) e)
local notation "lost" => escaped out eps C cp δ η

theorem outside (i : Fin f.roots.size) (c : Container ((D).trees i.val)) (e : R i)
    (posted : e∈events i) (exits : lost i c e=true) :
    bit (zone i.val c) e.2.1.1=false ∧ bit (zone i.val c) e.2.2.1=false ∧
      marked i c e.2.1.2≠marked i c e.2.2.2 := by
  have h:=resident out eps C cp δ η i c e posted
  cases a : bit (zone i.val c) e.2.1.1 <;> cases b : bit (zone i.val c) e.2.2.1 <;>
    cases l : marked i c e.2.1.2 <;> cases r : marked i c e.2.2.2 <;>
    simp_all [escaped,crosses,crossing]

def load {A : Type} (width : A→ℝ) (xs : List A) (p : A→Bool) :=
  ((xs.filter p).map (fun e=>(width e)⁻¹)).sum

private theorem split {A : Type} (xs : List A) (width : A→ℝ) (p q : A→Bool)
    (nonnegative : ∀e∈xs,q e=true→0≤width e) :
    load width xs p≤load width xs q+load width xs (fun e=>p e && !(q e)) := by
  induction xs with
  | nil => simp [load]
  | cons e xs ih =>
    have tail:=ih (fun z hz=>nonnegative z (List.mem_cons_of_mem _ hz))
    cases a : p e <;> cases b : q e
    all_goals
      simp [load,List.filter_cons,a,b] at tail ⊢
    all_goals first | linarith only [tail] | linarith only [tail,inv_nonneg.mpr (nonnegative e List.mem_cons_self b)]

theorem charged (i : Fin f.roots.size) (c : Container ((D).trees i.val)) (positive : 0<c.height) :
    load Prod.fst (events i) (cross i c)≤2*c.height⁻¹+load Prod.fst (events i) (lost i c) := by
  let j:=zone i.val c
  have height : j.height=c.height := NativeAssignedRootResidents.height q P D δ seed good δ.coe_nonneg large η micro i.val c positive
  have shape:=NativeBodyExtremes.ordered (NativeAssignedMixedProgram.hierarchy out eps C cp δ η i) ((Y).widths i)
  have each (e : R i) (issued : e∈events i) (touch : crossing j e=true) : 0≤e.1 :=
    (positive.le.trans_eq height.symm).trans (NativeAssignedWeightedSeams.floor shape j (page i) e issued touch)
  have first : load Prod.fst (events i) (crossing j)≤2*c.height⁻¹ := by
    rw [←height]
    exact NativeAssignedIndexedSeamBills.load out eps C cp δ η i j (height.symm ▸ positive)
  exact (split (events i) Prod.fst (cross i c) (crossing j) each).trans (add_le_add first le_rfl)

end UndirectedSSSP.NativeAssignedEscapingLoads
