import NativePreplacementShellOwners
import NativePromotedSourceTicks

/-! The positive targets actually issued by the promoted memory jobs
on the calibrated old forest either have an original source-budget
host at exactly their unit, or belong to the callback expansion of
one old physical leaf. A fixed old container has at most two ticks
in the full ordered roster on that same calibrated forest. -/
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1800000
namespace UndirectedSSSP.NativePreplacementTargetOwners
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeShadowSeeds (seed back)
open NativeVariableCenters (Prepared)
open NativeAtomBank (Bank)
open NativeGraftedClocks (Forest)
open NativeGraftedNames (Directory)
open NativeMemoryGraft (Fees Piece)
open NativeBufferedHostOwners (Tagged erase)
open NativeZeroGraft (put)
open NativePreplacementGraft (patch shell clock)
open NativePreplacementShellOwners (Paid)
open NativePreplacementForkOwners (InPacket)
open AffordablePlacement (Container)
open NativeCappedForest (ClockTree)
open MarkTree (Site)
open OrderedCuts (rank)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s} {q : mask.Quotient}
  {limit : Nat} {prep : Prepared q (seed q limit) (back q limit)} {idx : NativeAtomCapIndex.Compiled q limit}
  {ε : ℝ≥0} {b : Bank q limit prep idx ε} {f : Forest b} {d : Directory b f} {fees : Fees q ε}
  (out : NativeMemoryGraft.Output f d fees) (eps : 0<ε) (C : Nat) (cp : 0<C)
local notation "N" => NativeGraftSourceProgram.oldCount q
local notation "outer" => NativeBufferedScaleSlots.slots b C cp
local notation "units" => NativeInnerScaleSlots.directory b C cp
local notation "fresh" => patch b units
local notation "shape" => shell b outer
local notation "tagged" => NativeBufferedHostOwners.run q limit
local notation "D" => NativePreplacementGraft.build C cp out eps
local notation "P" => NativeRadialCompiler.parameters q.addresses.size
local notation "rows" => NativeMemoryJobs.orderedRoster q P D

def Single (i : Fin f.roots.size) (w : ℝ) : Prop :=
  let z := NativeMemoryGraft.install fees (NativeGraftedNames.book f.roots[i])
  let data := NativeMemoryGraft.row fees z.book
  ∃t∈tagged,erase t=f.roots[i].raw ∧
    ∃c : Container (clock b z outer units t),c.height=w ∧
      ∃u : Site (put fresh (shape t) none),w=(data (rank u)).price ∧
        ∀x,InPacket fresh (shape t) data c x→x=u

private theorem height_cast {t v : ClockTree} (eq : t=v) (c : Container t) :
    (eq ▸ c : Container v).height=c.height := by cases eq;rfl

theorem preplacement (i : Fin f.roots.size) (c : Container ((D).trees i.val)) (pos : 0<c.height) :
    Single (f:=f) (fees:=fees) C cp i c.height ∨ Paid b C cp c.height := by
  obtain ⟨t,kept,raw,tree⟩ := NativePreplacementGraft.root_clock C cp out i
  let z := NativeMemoryGraft.install fees (NativeGraftedNames.book f.roots[i])
  let data := NativeMemoryGraft.row fees z.book
  have eq : (D).trees i.val=clock b z outer units t := tree
  let v : Container (clock b z outer units t) := eq ▸ c
  have fee : v.height=c.height := height_cast eq c
  obtain only|fork := NativePreplacementForkOwners.nested fresh (shape t) data v (fee ▸ pos)
  · obtain ⟨u,atU,all⟩ := only
    exact .inl ⟨t,kept,raw,v,fee,u,fee.symm.trans atU,all⟩
  · obtain ⟨f,unit,_⟩ := fork
    have amount := unit.trans fee
    exact .inr (amount ▸ NativePreplacementShellOwners.actual b eps C cp t kept f (amount ▸ pos))

theorem actual (δ η ν : ℝ) (a : NativeMemoryJobs.Handle q D) (listed : a∈rows)
    (pos : 0<(NativeMemoryJobs.targets q P D δ η a).position.container.height)
    (moved : (NativePromotedMemoryPlan.side (NativeMemoryJobs.targets q P D δ η a).position).isSome=true) :
    let w := (NativeMemoryJobs.targets q P D δ η a).position.container.height
    ∃i : Fin f.roots.size,∃c : Container ((D).trees i.val),c.height=w ∧
      NativePromotedSourceTicks.Owns q P D δ η i.val c a ∧
      (NativePromotedSourceTicks.ticks q P D δ η ν i.val c).card≤2 ∧
      (Single (f:=f) (fees:=fees) C cp i w ∨ Paid b C cp w) := by
  intro w
  let home := (NativeMemoryJobs.start q P D δ a).tree
  obtain ⟨c,price,owner⟩ := NativePromotedSourceTicks.origin q P D δ η a pos moved
  have live := ((NativeMemoryJobs.roster_exact q P D a).mp ((NativeMemoryJobs.orderedRoster_members ..).mp listed)).2
  let i : Fin f.roots.size := ⟨home,NativeMemoryJobs.root_valid q P D δ a live⟩
  refine ⟨i,c,price,owner,NativePromotedSourceTicks.multiplicity q P D δ η ν i.val c,?_⟩
  have same : c.height=w := price
  rw [←same]
  exact preplacement out eps C cp i c (price ▸ pos)

end UndirectedSSSP.NativePreplacementTargetOwners
