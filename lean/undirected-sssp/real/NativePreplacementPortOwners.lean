import NativePreplacementPortPaths
import NativePreplacementForkOwners

/-! For a positive container on an installed root, transport every callback
copy back to the zone and local leaf that produced it. The fork is chosen
once for the whole container and covers all its registered occurrences. -/
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1600000
namespace UndirectedSSSP.NativePreplacementPortOwners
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

private theorem bridge {T U V : NativeCappedForest.ClockTree} (eq : T=U)
    (f : Fits T V) (x : Site U) :
    forward f (eq.symm ▸ x) = forward (eq ▸ f : Fits U V) x := by cases eq; rfl

theorem zone_port (x : Site (plain one.root.shell)) (v : NativeWideDefining.Vertex q) :
    ∃ z : Site (zoneTree (item outer (forward (shape matched) x))),
      rank z = rank ((item one.root.shell x).site v) ∧
      forward inner (one.root.site x v) = port zoneTree outer none (forward (shape matched) x) z := by
  let h : Fits (put Zone.tree one.root.shell none) base := one.root.built ▸ inner
  obtain ⟨z, ord, atPort⟩ := carried Zone.tree zoneTree matched
    (fun z _ => NativePreplacementGraft.patch_fit b C cp eps z) none none h x ((item one.root.shell x).site v)
  exact ⟨z, ord, (bridge one.root.built inner _).trans atPort⟩

def Held (c : Container (clock b grown field (NativeInnerScaleSlots.directory b C cp) t))
    (x : Site (plain one.root.shell)) (v : NativeWideDefining.Vertex q) : Prop :=
  ∃ y : Site (item (number data one.root.tree 0).2 (anchor data one.root.tree 0 (one.root.site x v))).tree,
    (promote c).Holds (forward installed (port Slot.tree (number data one.root.tree 0).2 none
      (anchor data one.root.tree 0 (one.root.site x v)) y))

local notation "holds" => Held b eps C cp fees one t raw listed

theorem support (c : Container (clock b grown field (NativeInnerScaleSlots.directory b C cp) t))
    (live : 0 < c.height) :
    (∃ u : Site base, c.height = (data (rank u)).price ∧
      ∀ x v, holds c x v → forward inner (one.root.site x v) = u) ∨
    (∃ f : Fork zoneTree outer, width f = c.height ∧
      ∀ x v, holds c x v → ∃ z : Site (zoneTree (item outer (forward (shape matched) x))),
        rank z = rank ((item one.root.shell x).site v) ∧
        Contains f (forward (shape matched) x) z) := by
  have packetAt (x v) (on : holds c x v) :
      NativePreplacementForkOwners.InPacket zoneTree outer data c (forward inner (one.root.site x v)) := by
    obtain ⟨y, held⟩ := on
    obtain ⟨z, _, atPort⟩ := packet data inner 0 installed (one.root.site x v) y
    exact ⟨z, atPort ▸ held⟩
  rcases NativePreplacementForkOwners.nested zoneTree outer data c live with ⟨u, fee, all⟩ | ⟨f, fee, all⟩
  · exact .inl ⟨u, fee, fun x v on => all _ (packetAt x v on)⟩
  · refine .inr ⟨f, fee, ?_⟩
    intro x v on
    obtain ⟨z, ord, atPort⟩ := zone_port b eps C cp fees one t raw listed x v
    exact ⟨z, ord, all _ z (atPort ▸ packetAt x v on)⟩

end UndirectedSSSP.NativePreplacementPortOwners
