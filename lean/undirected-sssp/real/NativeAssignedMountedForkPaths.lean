import NativePreplacementPortOwners
import NativeAssignedCallbackForkPaths

/-! An actual mounted callback port either lies over one old site or recovers the unique intrinsic source fork at its entire physical address. -/
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1600000
namespace UndirectedSSSP.NativeAssignedMountedForkPaths
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeShadowSeeds (seed back)
open NativeGraftedClocks (Zone Root)
open NativeGraftedNames (Book)
open NativeMemoryGraft (Fees install row)
open NativeCallbackLeaves (Slot number anchor)
open NativeGraftPlateauOrigins (Fork Contains width)
open NativePreplacementGraft (patch shell clock inner_fit root_matches)
open NativePreplacementPortPaths (shape label carried packet)
open NativeRetimePayment (Fits forward)
open NativeZeroGraft (put port item plain)
open AffordablePlacement (Container)
open NativePlateauHosts (promote)
open MarkTree (Site)
open OrderedCuts (rank)

variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s} {q : mask.Quotient}
  {limit : Nat} {prep : NativeVariableCenters.Prepared q (seed q limit) (back q limit)} {idx : NativeAtomCapIndex.Compiled q limit}
  {ε : ℝ≥0} (b : NativeAtomBank.Bank q limit prep idx ε) (eps : 0 < ε) (C : Nat) (cp : 0 < C)
  (fees : Fees q ε) (one : Book b)
  (t : NativeBufferedHostOwners.Tagged (NativeGraftSourceProgram.oldCount q))
  (raw : NativeBufferedHostOwners.erase t = one.root.raw)
  (listed : one.root.raw ∈ NativeBufferedForest.run q limit)
local notation "field" => NativeBufferedScaleSlots.slots b C cp
local notation "zoneTree" => patch b (NativeInnerScaleSlots.directory b C cp)
local notation "outer" => shell b field t
local notation "base" => put zoneTree outer none
local notation "data" => row fees one
local notation "grown" => install fees one
local notation "matched" => root_matches b C cp eps one.root t raw listed
local notation "inner" => inner_fit b C cp grown eps t raw listed
local notation "installed" => NativePreplacementGraft.piece b C cp grown eps t raw listed

local notation "holds" => NativePreplacementPortOwners.Held b eps C cp fees one t raw listed

theorem support (c : Container (clock b grown field (NativeInnerScaleSlots.directory b C cp) t))
    (live : 0 < c.height) (normal : promote c=c) :
    (∃ u : Site base, ∀ x v, holds c x v → forward inner (one.root.site x v) = u) ∨
    (∃ f : Fork zoneTree outer, NativeAssignedStableForks.Stable f ∧ width f=c.height ∧
      NativeGraftContainerOrigins.address (NativeGraftPlateauOrigins.whereAt f none)=NativeGraftContainerOrigins.address c ∧
      ∀ x v, holds c x v → ∃ z : Site (zoneTree (item outer (forward (shape matched) x))),
        rank z = rank ((item one.root.shell x).site v) ∧
        Contains f (forward (shape matched) x) z) := by
  have packetAt (x v) (on : holds c x v) :
      NativePreplacementForkOwners.InPacket zoneTree outer data c (forward inner (one.root.site x v)) := by
    obtain ⟨y, held⟩ := on
    obtain ⟨z, _, atPort⟩ := packet data inner 0 installed (one.root.site x v) y
    exact ⟨z, atPort ▸ held⟩
  rcases NativeAssignedCallbackForkPaths.original data zoneTree outer c live normal with ⟨u,all⟩ | ⟨f,stays,fee,loc,all⟩
  · exact .inl ⟨u,fun x v on => all _ (packetAt x v on)⟩
  · refine .inr ⟨f,stays,fee,loc,?_⟩
    intro x v on
    obtain ⟨z, ord, atPort⟩ := NativePreplacementPortOwners.zone_port b eps C cp fees one t raw listed x v
    exact ⟨z, ord, all _ z (atPort ▸ packetAt x v on)⟩

end UndirectedSSSP.NativeAssignedMountedForkPaths
