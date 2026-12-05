import NativeAssignedAtomClassOrigins
import NativePreplacementInnerPortSupport

/-! Trace each normalized physical atom port to its intrinsic directory
receipt. Both the pocket and the path are recoverable from the receipt;
different physical ports in the installed cut partition cannot reuse it. -/
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1800000
namespace UndirectedSSSP.NativeAssignedZoneReceipts
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeShadowSeeds (seed back)
open NativeCappedForest (ClockTree)
open NativeGraftedClocks (Zone)
open NativeGraftContainerOrigins (address)
open NativePlateauHosts (promote)
open NativeCertificateRestrictions (Node)
open NativeMergeHierarchy (Tree)
open AffordablePlacement (Container)
open NativeRetimePayment (forward)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s} {q : mask.Quotient}
  {limit : Nat} {p : NativeVariableCenters.Prepared q (seed q limit) (back q limit)}
  {idx : NativeAtomCapIndex.Compiled q limit} {ε : ℝ≥0}
  (b : NativeAtomBank.Bank q limit p idx ε) (C : Nat) (cp : 0<C)
local notation "dir" => NativeInnerScaleSlots.directory b C cp
local notation "patch" => NativePreplacementGraft.patch b dir
local notation "book" => NativeAssignedAtomReceipts.book b C cp
local notation "R" => NativeAssignedAtomReceipts.Receipt q p idx ε
local notation "cuts" => NativeCutComponents.cuts (NativeBufferedForest.run q limit) 1
local notation "mark" => NativeAssignedAtomClassCatalogue.path
local notation "embed" => NativeShadowGroups.embed q

private theorem samePath {k : Nat} {I W : Type*} {t : Tree k I W} (u : Node t) :
    mark u=NativeGraftContainerOrigins.path u := by
  induction u with
  | root => rfl
  | left u ih => exact congrArg (false :: ·) ih
  | right u ih => exact congrArg (true :: ·) ih

private theorem uniquePath {k : Nat} {I W : Type*} (t : Tree k I W) :
    Function.Injective (@NativeAssignedAtomClassCatalogue.path k I W t) := by
  induction t with
  | leaf => intro x y _;cases x;cases y;rfl
  | join l e r il ir =>
    intro x y h
    cases x <;> cases y <;> simp only [NativeAssignedAtomClassCatalogue.path,List.cons.injEq,reduceCtorEq,true_and,false_and] at h <;>
      first | rfl | contradiction | exact congrArg Node.left (il h) | exact congrArg Node.right (ir h)

private theorem transfer {t u : ClockTree} (e : t=u) (c : Container t) :
    address (e ▸ c : Container u)=address c ∧ (e ▸ c : Container u).height=c.height ∧
    (promote c=c → promote (e ▸ c : Container u)=e ▸ c) := by
  cases e
  exact ⟨rfl,rfl,id⟩

def Names (z : Zone b) (c : Container (patch z)) (r : R) : Prop :=
  z.cell=some r.slot.1 ∧ mark r.entry.node=address c

theorem actual (eps : 0<ε) (z : Zone b) (kept : z.raw∈cuts) (c : Container (patch z))
    (positive : 0<c.height) (normal : promote c=c) :
    ∃r∈book,Names b C cp z c r ∧ r.entry.unit=c.height ∧ NativeInnerScaleSlots.read b C cp r.slot.1=some r.slot.2 ∧
      ∀v : NativeWideDefining.Vertex q,embed v∈z.raw.leaves →
        (c.Holds (forward (NativePreplacementGraft.patch_fit b C cp eps z) (z.site v)) ↔
          NativeGraftInnerSources.old q (embed v)∈r.entry.node.tree.leaves) := by
  obtain ⟨d,mapped,held⟩ := NativePreplacementInnerPortSupport.traced
    (NativePreplacementGraft.patch_fit b C cp eps z) c
  rcases z with ⟨z,cell,stored⟩
  cases cell with
  | none =>
    have flat (k : Container (.vertex false : ClockTree)) : k.height=0 := by cases k;rfl
    exact (lt_irrefl 0 ((flat c) ▸ positive)).elim
  | some a =>
    obtain ⟨T,read,align⟩ := NativeInnerScaleSlots.occupied b C cp eps z kept a stored.symm
    let zone : Zone b := ⟨z,some a,stored⟩
    have eq : patch zone=T.erase (fun _=>false) := by
      change NativeInnerScaleSlots.lookup dir a=some T at read
      simp only [zone,NativePreplacementGraft.patch,read]
    let k : Container (T.erase (fun _=>false)) := eq ▸ c
    obtain ⟨atC,fee,stable⟩ := transfer eq c
    obtain ⟨row,inRows,unit,location⟩ := NativeAssignedAtomClassOrigins.named T align k
      (fee ▸ positive) (stable normal)
    obtain ⟨j,hj,hit⟩ := List.mem_iff_getElem.mp (NativeInnerScaleSlots.selected b C cp a T read)
    have saved : (NativeInnerScaleSlots.pool b C cp)[j]?=some (a,T) := by simp [hj,hit]
    let receipt := NativeAssignedAtomReceipts.ticket (0+j) (a,T) row
    refine ⟨receipt,NativeAssignedAtomReceipts.listed 0 j _ _ saved row inRows,
      ⟨rfl,location.trans atC⟩,unit.trans fee,read,?_⟩
    obtain ⟨u,pathU,contains⟩ := NativeGraftInnerSources.traced a d
    have pathEq : mark u=mark row.node := (samePath u).trans
      (pathU.trans (mapped.trans (location.trans atC).symm))
    have same : u=row.node := uniquePath _ pathEq
    intro v member
    have law := contains v (NativeAtomPockets.contains b z kept stored.symm v member)
    rw [same] at law
    exact (held _).trans law

theorem pocket (z y : Zone b) (hz : z.raw∈cuts) (hy : y.raw∈cuts)
    (a : NativeAtomBank.Entry q limit p idx ε) (left : z.cell=some a) (right : y.cell=some a) : z=y := by
  have l := z.stored.symm.trans left
  have r := y.stored.symm.trans right
  obtain ⟨v,atZ,warm,own⟩ := NativeAtomPockets.picked b z.raw l
  obtain ⟨w,atY,pay,mem⟩ := NativeAtomPockets.picked b y.raw r
  have real := NativeVariableCenters.actual_read q p a.stored
  have shared : embed v∈y.raw.leaves :=
    (NativeBufferedCuts.closed real y.raw hy mem atY pay (.inr v)).mpr ⟨v,own,rfl⟩
  have clean : ((cuts).flatMap Tree.leaves).Nodup := by
    rw [NativeCutComponents.names]
    exact (NativeBufferedForest.partition q limit).nodup_iff.mpr (List.nodup_finRange _)
  have same := NativeCutComponents.unique cuts clean z.raw y.raw hz hy _ atZ shared
  cases z with
  | mk raw cell stored =>
    cases y with
    | mk raw' cell' stored' =>
      change raw=raw' at same
      subst raw'
      change cell=some a at left
      change cell'=some a at right
      have hcell : cell=cell' := left.trans right.symm
      cases hcell
      rfl

theorem distinct {z y : Zone b} (hz : z.raw∈cuts) (hy : y.raw∈cuts) (c : Container (patch z))
    (d : Container (patch y)) (r : R) (first : Names b C cp z c r) (last : Names b C cp y d r) :
    (⟨z,c⟩ : (x : Zone b) × Container (patch x))=⟨y,d⟩ := by
  obtain rfl := pocket b z y hz hy r.slot.1 first.1 last.1
  have same := NativeAssignedAtomClassOrigins.path_injective _ (first.2.symm.trans last.2)
  cases same
  rfl

end UndirectedSSSP.NativeAssignedZoneReceipts
