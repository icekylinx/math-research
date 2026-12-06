import NativeAssignedRegularForest
import NativeBodyExtremes

/-! Every positive first-adjustment port actually supplied to the root
builder belongs to a surviving normalized container. Its emitted address
is that container's front or rear tick. -/
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1600000
namespace UndirectedSSSP.NativeAssignedFirstHostPorts
open NativeCappedForest (ClockTree)
open NativeRegularExtremes (Side)
open NativePhysicalExtremes (Position)
open NativeAssignedRegularPlacement (chosen motion)
open NativeAssignedRegularRows (Directory Input generated)
open NativeAssignedRegularScan (run)
open NativeSoftBodyEulerWords (Word name)
open NativePlateauHosts (promote)
open AffordablePlacement (Container front rear)
open OrderedCuts (Location)
open MarkTree (Site)
variable {t : ClockTree}

private theorem name_injective : Function.Injective (name (g:=t) 0 0) := by
  intro a b same
  have left := congrArg Word.enter same
  have right := congrArg Word.leave same
  simp only [name,Nat.zero_add] at left right
  rcases AffordablePlacement.laminar a b with lower|higher|apart|apart
  · by_contra different
    have strict := (AffordablePlacement.nested_strict lower different).1
    omega
  · by_contra different
    have strict := (AffordablePlacement.nested_strict higher (Ne.symm different)).1
    omega
  · have bounds := AffordablePlacement.slots a;omega
  · have bounds := AffordablePlacement.slots b;omega

private theorem leaf_height (x : Site t) : (Container.leaf x).height=0 := by
  induction x with
  | vertex => rfl
  | left _ ih | right _ ih => exact ih

variable {d count : Nat} {trees : Nat→ClockTree}
  (whereAt : Fin d→Location trees) (allowance : Fin d→ℝ) (direction : Fin d→Side)
  (entries : Directory whereAt count) (rows : List (Input (count:=count) whereAt allowance direction))
local notation "items" => generated whereAt allowance direction entries rows
local notation "scan" => run whereAt allowance items
local notation "valid" => NativeAssignedRegularScan.valid whereAt allowance items
local notation "port" => chosen whereAt allowance scan valid
variable (shape : ∀i : Fin count,BarrierOrder.HeightOrdered (trees i.val))

include shape in
theorem retained (k : Fin d) (w : Word) (hit : (scan).words.get k=some w) : promote (port k)=port k := by
  obtain ⟨r,listed,same,which,atWord⟩ := NativeAssignedRegularRows.issuer whereAt allowance direction entries shape rows k w hit
  let pair := NativeAssignedRegularRows.localRow whereAt allowance direction entries r same
  have owner : (whereAt k).tree=pair.root := by
    rcases which with left|right
    · rw [left];exact congrArg Location.tree pair.tail_at
    · have hh := congrArg (fun z : Location trees => z.tree) pair.head_at
      exact (congrArg (fun j => (whereAt j).tree) right).trans hh
  let known := fun j : Nat => ∃c : Container (trees j),w=name 0 0 c ∧ promote c=c
  have actual : known pair.root := by
    let u := NativeAssignedFlatLCA.joint (shape ⟨pair.root,r.root_bound⟩) pair.first pair.last
    exact ⟨u.val,atWord,u.property⟩
  have transferred : known (whereAt k).tree := owner.symm ▸ actual
  obtain ⟨c,written,normalized⟩ := transferred
  have chosenWord := NativeAssignedRegularPlacement.chosen_word whereAt allowance scan valid k w hit
  have key : port k=c := name_injective (chosenWord.trans written)
  rw [key]
  exact normalized

include shape in
theorem selected (k : Fin d) : (port k).height=0 ∨ promote (port k)=port k := by
  cases saved : (scan).words.get k with
  | none =>
    left
    unfold chosen
    split
    · exact leaf_height _
    · rename_i w recorded
      rw [saved] at recorded
      contradiction
  | some w => exact .inr (retained whereAt allowance direction entries rows shape k w saved)

def Supported (p : Position t) : Prop := p.container.height=0 ∨
  (promote p.container=p.container ∧ (p.tick=front p.container ∨ p.tick=rear p.container))

variable (positive : ∀i,0≤allowance i)
local notation "moved" => motion whereAt allowance direction scan valid positive

include shape in
theorem actual (k : Fin d) : Supported (moved k).position := by
  let c := port k
  let x := (whereAt k).site
  have on : c.Holds x := (NativeAssignedRegularPlacement.chosen_spec whereAt allowance scan valid positive k).1
  have side (first : Bool) : Supported (NativePhysicalExtremes.extreme first c x on) := by
    obtain ⟨container,tick⟩ := NativePhysicalExtremes.extreme_coords first c x on
    unfold Supported
    rw [container,tick]
    rcases selected whereAt allowance direction entries rows shape k with zero|native
    · exact .inl zero
    · exact .inr ⟨native,by cases first <;> simp⟩
  by_cases first : direction k=.front
  · simpa only [motion,first,dite_true] using side true
  by_cases rearward : direction k=.rear
  · simpa only [motion,rearward,reduceCtorEq,dite_false,dite_true] using side false
  · unfold motion
    simp only [dite_eq_right first,dite_eq_right rearward]
    exact .inl ((congrArg Container.height (NativePhysicalExtremes.fixed_coords _).1).trans (leaf_height _))

private theorem transport {j i : Nat} (atRoot : j=i) (p : Position (trees j)) (actual : Supported p) :
    Supported (atRoot ▸ p : Position (trees i)) := by
  cases atRoot
  exact actual

include shape in
theorem staged {i : Nat} (r : NativeAssignedRegularWords.Entry whereAt i) :
    Supported (NativeAssignedRegularWords.position whereAt allowance direction scan valid positive r) :=
  transport r.root_eq _ (actual whereAt allowance direction entries rows shape positive r.key)

open scoped NNReal
open NativeMemoryJobs (Forest)
open NativeMarkedFiberJobs (slots)
open NativeCopiedRows (Copy)
open NativeAssignedRegularRegistration (key directory)
variable {n m k : Nat} {src : Fin n} {es : OriginalMarks.Original n m} {prep : OriginalMarks.Prepared es src k}
  (D : Forest n) (missing : Copy n (slots D.count D.names))
  (g : HardeningPipeline.Geometry es prep) (ε : ℝ) (factor : ℝ≥0)
  (inside : D.fallback.tree<D.count) (ep : 0≤ε) (large : 1≤factor)
local notation "loc" => NativeAssignedRegularRegistration.whereAt D.names D.fallback missing
local notation "dir" => NativeAssignedRegularRegistration.direction D.names missing
local notation "book" => directory D.names D.fallback missing
local notation "price" => NativeAssignedRegularRegistration.allowance D.names missing (NativeRoles.table g) ε
local notation "loop" => NativeAssignedRegularHooks.compile D.names D.fallback missing g ε factor inside ep large
local notation "good" => NativeAssignedRegularHooks.valid D.names D.fallback missing g ε factor inside ep large
local notation "pos" => NativeAssignedRegularPayments.nonnegative D.names missing g ε ep
local notation "place" => NativeAssignedRegularWords.position loc price dir loop good pos

theorem registered (i : Fin D.count) (p : Position (D.trees i.val))
    (present : p∈(NativeAssignedRegularForest.localRows D missing i).map place) : Supported p := by
  obtain ⟨r,_,rfl⟩ := List.mem_map.mp present
  exact staged loc price dir book (NativeAssignedRegularHooks.allInputs D.names D.fallback missing g ε factor inside ep large)
    (fun j => NativeBodyExtremes.ordered (D.shapes j) (D.positive j)) pos r

/-- The distinct charged addresses at a fixed positive unit above a given
old leaf are a subset of one physical front/rear pair. Multiple callbacks
at either address use the same entry in this ledger. -/
def ticks (i : Fin D.count) (height : ℝ) (x : Site (D.trees i.val)) : Finset Nat := by
  classical
  let positions := (NativeAssignedRegularForest.localRows D missing i).map place
  exact ((positions.filter (fun p => decide (p.container.height=height ∧ p.container.Holds x))).map
    NativePhysicalExtremes.Position.tick).toFinset

theorem tick_pair (i : Fin D.count) (height : ℝ) (positiveHeight : 0<height)
    (x : Site (D.trees i.val)) :
    let c := AffordablePlacement.highest height x
    ticks D missing g ε factor inside ep large i height x⊆{front c,rear c} := by
  classical
  intro c j hj
  unfold ticks at hj
  obtain ⟨p,selected,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hj)
  obtain ⟨member,filtered⟩ := List.mem_filter.mp selected
  obtain ⟨unit,below⟩ := of_decide_eq_true filtered
  rcases registered D missing g ε factor inside ep large i p member with zero|⟨retained,side⟩
  · exact False.elim ((ne_of_gt positiveHeight) (unit.symm.trans zero))
  · have same : p.container=c := by
      calc
        p.container=promote p.container := retained.symm
        _=AffordablePlacement.highest p.container.height x :=
          NativePlateauHosts.highest_at (NativeBodyExtremes.ordered (D.shapes i) (D.positive i)) p.container x below
        _=c := congrArg (fun h => AffordablePlacement.highest h x) unit
    rcases side with first|last
    · simp [first,same]
    · simp [last,same]

theorem multiplicity (i : Fin D.count) (height : ℝ) (positiveHeight : 0<height)
    (x : Site (D.trees i.val)) :
    (ticks D missing g ε factor inside ep large i height x).card≤2 := by
  classical
  let c := AffordablePlacement.highest height x
  have cover := tick_pair D missing g ε factor inside ep large i height positiveHeight x
  calc
    _≤({front c,rear c}:Finset Nat).card := Finset.card_le_card cover
    _≤({rear c}:Finset Nat).card+1 := Finset.card_insert_le _ _
    _=2 := by simp

end UndirectedSSSP.NativeAssignedFirstHostPorts
