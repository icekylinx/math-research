import NativeAssignedExpandedPackets
import NativeAssignedAnchorShortcuts
import NativeAssignedResidentContainers

/-! Recover a genuine prior fork for every adjacent paid pair in a framed
tree. The external joins use their original fork directly. Internal packet
edges use the host unit proved by the actual packet emitter. -/
noncomputable section
set_option maxHeartbeats 1700000
namespace UndirectedSSSP.NativeAssignedFrameSeamOrigins
open NativeCappedForest (ClockTree)
open NativeRegularExtremes (Frame)
open NativePlateauFrameHosts (lift)
open AffordablePlacement (Container)
open NativeSoftBodyPacketSites (Packet container)
open NativePhysicalReserveTable (subtree embed)
open NativeGraftPacketHosts (host)
open NativeAdjacentBoundaries (edges)
open MarkTree (Site)
variable {A : Type}

private theorem split {l r : ClockTree} {w : ℝ} (label : Site (.join l w r)→Option A) (e : ℝ×A×A)
    (seen : e∈edges (.join l w r) label) :
    e.1=w ∨ e∈edges l (label ∘ Site.left) ∨ e∈edges r (label ∘ Site.right) := by
  rcases List.mem_append.mp seen with inner|right
  · rcases List.mem_append.mp inner with left|middle
    · exact .inr (.inl left)
    · obtain ⟨z,_,rfl⟩ := List.mem_map.mp middle
      exact .inl rfl
  · exact .inr (.inr right)

def Priced {t : ClockTree} (f : Frame t) (label : Site f.tree→Option A) :=
  ∀k : Packet t,∀e∈edges (subtree (container f k)) (label ∘ embed (container f k)),e.1=(host k).height

theorem frame {t : ClockTree} (f : Frame t) (label : Site f.tree→Option A) (priced : Priced f label)
    (e : ℝ×A×A) (seen : e∈edges f.tree label) :
    ∃c : Container t,e.1=c.height ∧ ∃x y : Site f.tree,label x=some e.2.1 ∧ label y=some e.2.2 ∧
      (lift f c).Holds x ∧ (lift f c).Holds y := by
  induction f with
  | leaf => cases seen
  | @fork l r w first last low high il ir =>
    let f := Frame.fork w first last low high
    let lo := fun x : Site low.tree => label (.right (.left (.left x)))
    let hi := fun x : Site high.tree => label (.right (.left (.right x)))
    have top (same : e.1=w) :
        ∃c : Container (.join l w r),e.1=c.height ∧ ∃x y : Site f.tree,label x=some e.2.1 ∧ label y=some e.2.2 ∧
          (lift f c).Holds x ∧ (lift f c).Holds y := by
      obtain ⟨x,y,a,b,_⟩ := NativeAssignedAnchorShortcuts.edge_sites _ label e seen
      exact ⟨.here,same,x,y,a,b,trivial,trivial⟩
    rcases split label e seen with same|atF|rest
    · exact top same
    · exact top (priced .first e atF)
    · rcases split (label ∘ Site.right) e rest with same|middle|atR
      · exact top same
      · rcases split (label ∘ Site.right ∘ Site.left) e middle with same|inside|inside
        · exact top same
        · have smaller : Priced low lo := fun k edge member => priced (.left k) edge member
          obtain ⟨c,amount,x,y,left,right,oldX,oldY⟩ := il lo smaller inside
          exact ⟨.left c,amount,.right (.left (.left x)),.right (.left (.left y)),left,right,oldX,oldY⟩
        · have smaller : Priced high hi := fun k edge member => priced (.right k) edge member
          obtain ⟨c,amount,x,y,left,right,oldX,oldY⟩ := ir hi smaller inside
          exact ⟨.right c,amount,.right (.left (.right x)),.right (.left (.right y)),left,right,oldX,oldY⟩
      · exact top (priced .last e atR)

open NativeGraftPacketHosts (unlane)
open NativeLaneAnchors (point)
open NativeVirtualRosters (lca)
open OrderedCuts (Location rank original)
open NativeAssignedResidentContainers (atKey)

theorem laneKey {trees : Nat→ClockTree} (ν : ℝ) (i : Nat) (c : Container (NativeLaneAnchors.tree ν (trees i)))
    (a : Location trees) (k : Fin 16)
    (h : atKey i c (original (NativeAssignedAnchorCoordinates.along ν a k))) :
    atKey i (unlane ν (trees i) c) (original a) := by
  rcases a with ⟨j,x⟩
  have same : j=i := NativeAssignedResidentContainers.at_root h
  subst i
  apply (NativeAssignedResidentContainers.at_site j _ x).mpr
  exact NativeGraftPacketHosts.lane ν c x k ((NativeAssignedResidentContainers.at_site j c (point ν x k)).mp h)

theorem laneHeight (t : ClockTree) (ν : ℝ) (c : Container (NativeLaneAnchors.tree ν t))
    (positive : 0<(unlane ν t c).height) : (unlane ν t c).height=c.height := by
  induction t generalizing ν with
  | vertex b => exact False.elim ((lt_irrefl 0) positive)
  | join l w r il ir =>
    cases c with
    | here => rfl
    | left c => exact il _ _ positive
    | right c => exact ir _ _ positive

theorem leafKey {t : ClockTree} (pw : CompleteNativeGrid.PositiveWidths t) (c : Container t) (off : ¬0<c.height)
    (i : Nat) (x y : Nat×Nat) (first : atKey i c x) (last : atKey i c y) : x=y := by
  obtain ⟨a,ha,rfl⟩ := first
  obtain ⟨b,hb,rfl⟩ := last
  have single {s : ClockTree} (d : Container s) (good : CompleteNativeGrid.PositiveWidths s)
      (zero : ¬0<d.height) (a b : Site s) (ra : d.Holds a) (rb : d.Holds b) : a=b := by
    induction d with
    | @here s => cases s with
      | vertex b_ => cases a;cases b;rfl
      | join l w r => exact False.elim (zero good.1)
    | left d ih => cases a <;> cases b <;> first | contradiction | exact congrArg Site.left (ih good.2.1 zero _ _ ra rb)
    | right d ih => cases a <;> cases b <;> first | contradiction | exact congrArg Site.right (ih good.2.2 zero _ _ ra rb)
  rw [single c pw off a b ha hb]

end UndirectedSSSP.NativeAssignedFrameSeamOrigins

