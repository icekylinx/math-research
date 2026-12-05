import NativePreplacementForkSupport
import NativeGraftPocketSources

/-! Read a source from its stored callback occurrence, including collisions at
one old ordinal. Every named stored port contributes a genuine registration
to the container that holds its retimed location. -/
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 900000
namespace UndirectedSSSP.NativePreplacementPortCopies
open NativeCappedForest (ClockTree cap capSite)
open NativeZeroGraft (Shell put port plain item clip point)
open NativeCallbackLeaves (Slot number anchor)
open NativeRetimePayment (forward)
open NativePlateauHosts (promote)
open AffordablePlacement (Container)
open MarkTree (Site)

private theorem uncapped (w : ℝ) (t : ClockTree) (x : Site (cap w t)) : ∃ y : Site t, capSite w y=x := by
  induction t with
  | vertex => cases x; exact ⟨.vertex _,rfl⟩
  | join l h r il ir =>
    cases x with
    | left x => obtain ⟨y,h⟩ := il x; exact ⟨.left y,congrArg Site.left h⟩
    | right x => obtain ⟨y,h⟩ := ir x; exact ⟨.right y,congrArg Site.right h⟩

private theorem unclipped (b : Option ℝ) (t : ClockTree) (x : Site (clip b t)) : ∃y : Site t, point b y=x := by
  cases b with
  | none => exact ⟨x,rfl⟩
  | some w => exact uncapped w t x

theorem unpack {n : Nat} (row : Nat→Slot n) (t : ClockTree) (lo : Nat) (b : Option ℝ)
    (u : Site (put Slot.tree (number row t lo).2 b)) :
    ∃x : Site t, ∃y : Site (item (number row t lo).2 (anchor row t lo x)).tree,
      port Slot.tree (number row t lo).2 b (anchor row t lo x) y=u := by
  induction t generalizing lo b with
  | vertex m => obtain ⟨y,h⟩ := unclipped b (row lo).tree u; exact ⟨.vertex m,y,h⟩
  | join l w r il ir =>
    cases u with
    | left u =>
      obtain ⟨x,y,h⟩ := il lo (some (NativeZeroGraft.roof b w)) u
      exact ⟨.left x,y,congrArg Site.left h⟩
    | right u =>
      obtain ⟨x,y,h⟩ := ir (number row l lo).1 (some (NativeZeroGraft.roof b w)) u
      exact ⟨.right x,y,congrArg Site.right h⟩

open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeShadowSeeds (seed back)
open NativeGraftedNames (Book)
open NativeMemoryGraft (install Fees)
open NativeBufferedHostOwners (Tagged erase)
open NativePreplacementGraft (shell patch clock)
open NativeWideDefining (Vertex)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s} {q : mask.Quotient}
  {limit : Nat} {prep : NativeVariableCenters.Prepared q (seed q limit) (back q limit)} {idx : NativeAtomCapIndex.Compiled q limit}
  {ε : ℝ≥0} (b : NativeAtomBank.Bank q limit prep idx ε) (eps : 0<ε) (C : Nat) (cp : 0<C)
  (fees : Fees q ε) (one : Book b) (t : Tagged (NativeGraftSourceProgram.oldCount q))
  (raw : erase t=one.root.raw) (listed : one.root.raw ∈ NativeBufferedForest.run q limit)
local notation "field" => NativeBufferedScaleSlots.slots b C cp
local notation "dir" => NativeInnerScaleSlots.directory b C cp
local notation "grown" => install fees one
local notation "row" => NativeMemoryGraft.row fees one
local notation "realized" => NativePreplacementGraft.piece b C cp grown eps t raw listed

theorem physical (c : Container (clock b grown field dir t)) (u : Site (grown).tree) (v : Vertex q)
    (found : (grown).source u=some v) (held : c.Holds (forward realized u)) :
    ∃ x : Site (plain one.root.shell), NativeShadowGroups.embed q v∈(item one.root.shell x).raw.leaves ∧
      NativePreplacementPortOwners.Held b eps C cp fees one t raw listed c x v := by
  obtain ⟨old,y,eq⟩ := unpack row one.root.tree 0 none u
  change port Slot.tree (number row one.root.tree 0).2 none (anchor row one.root.tree 0 old) y=u at eq
  subst u
  obtain ⟨x,inside,original⟩ := NativeGraftPocketSources.physical fees one _ v found
  rw [NativePocketOrigin.exact] at original
  change one.root.site x v=NativeCallbackOrigins.old row one.root.tree 0 (anchor row one.root.tree 0 old) at original
  rw [NativeCallbackOrigins.anchor] at original
  subst old
  exact ⟨x,inside,y,NativePlateauHosts.holds _ _ held⟩

end UndirectedSSSP.NativePreplacementPortCopies
