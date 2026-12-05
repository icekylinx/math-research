import NativeAssignedZoneReceipts
import NativeAssignedOwnedProgram

/-! The whole intrinsic tariff over normalized atom positions in the
installed cut partition is bounded by the actual directory inventory.
The injection remembers both the saved atom and the physical fork path. -/
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1800000
namespace UndirectedSSSP.NativeAssignedZoneBudget
open scoped NNReal BigOperators
open ExecutableFrontend (InputEdges SourceMask)
open NativeShadowSeeds (seed back)
open NativeGraftedClocks (Zone zone)
open NativePlateauHosts (promote)
open NativeAssignedOwnedProgram (owners)
open AffordablePlacement (Container)
open NativeAssignedAtomReceipts (Receipt price)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s} {q : mask.Quotient}
  {limit : Nat} {p : NativeVariableCenters.Prepared q (seed q limit) (back q limit)}
  {idx : NativeAtomCapIndex.Compiled q limit} {ε : ℝ≥0}
  (b : NativeAtomBank.Bank q limit p idx ε) (C : Nat) (cp : 0<C)
local notation "patch" => NativePreplacementGraft.patch b (NativeInnerScaleSlots.directory b C cp)
local notation "cuts" => NativeCutComponents.cuts (NativeBufferedForest.run q limit) 1
local notation "stock" => NativeAssignedAtomReceipts.book b C cp
local notation "R" => Receipt q p idx ε
abbrev Port := (z : Zone b) × Container (patch z)
local notation "K" => Port b C cp

def ports : Finset K := by
  classical
  exact ((cuts).flatMap fun raw =>
    let z := zone b raw
    (((owners (patch z)).filter (fun c=>promote c=c)).toList.map (Sigma.mk z))).toFinset

theorem listed (k : K) : k∈ports b C cp ↔ k.1.raw∈cuts ∧ 0<k.2.height ∧ promote k.2=k.2 := by
  classical
  constructor
  · intro mem
    obtain ⟨raw,inside,entry⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp mem)
    obtain ⟨c,stored,same⟩ := List.mem_map.mp entry
    subst k
    obtain ⟨high,normal⟩:=Finset.mem_filter.mp (Finset.mem_toList.mp stored)
    exact ⟨inside,(NativeAssignedOwnedProgram.in_owners c).mp high,normal⟩
  · rcases k with ⟨⟨raw,cell,chosen⟩,c⟩
    subst cell
    intro h
    apply List.mem_toFinset.mpr
    refine List.mem_flatMap.mpr ⟨raw,h.1,?_⟩
    apply List.mem_map.mpr
    exact ⟨c,Finset.mem_toList.mpr (Finset.mem_filter.mpr
      ⟨(NativeAssignedOwnedProgram.in_owners c).mpr h.2.1,h.2.2⟩),rfl⟩

variable (eps : 0<ε)
local notation "P" => ports b C cp

def Supports (k : K) (r : R) : Prop := ∀v : NativeWideDefining.Vertex q,
  NativeShadowGroups.embed q v∈k.1.raw.leaves →
    (k.2.Holds (NativeRetimePayment.forward (NativePreplacementGraft.patch_fit b C cp eps k.1) (k.1.site v)) ↔
      NativeGraftInnerSources.old q (NativeShadowGroups.embed q v)∈r.entry.node.tree.leaves)

private theorem bought (k : {k // k∈P}) : ∃r∈stock,
    NativeAssignedZoneReceipts.Names b C cp k.val.1 k.val.2 r ∧ r.entry.unit=k.val.2.height ∧
    NativeInnerScaleSlots.read b C cp r.slot.1=some r.slot.2 ∧ Supports b C cp eps k.val r := by
  obtain ⟨real,positive,stable⟩ := (listed b C cp k.val).mp k.property
  exact NativeAssignedZoneReceipts.actual b C cp eps k.val.1 real k.val.2 positive stable

def issue (k : {k // k∈P}) : R := Classical.choose (bought b C cp eps k)
local notation "claim" => issue b C cp eps

theorem recorded (k : {k // k∈P}) : claim k∈stock ∧
    NativeAssignedZoneReceipts.Names b C cp k.val.1 k.val.2 (claim k) ∧ (claim k).entry.unit=k.val.2.height ∧
    NativeInnerScaleSlots.read b C cp (claim k).slot.1=some (claim k).slot.2 ∧ Supports b C cp eps k.val (claim k) :=
  Classical.choose_spec (bought b C cp eps k)

theorem route (k : {k // k∈P}) :
    ∃root,∃t : NativeGraftInnerSources.Shape q,(NativeGraftCombinedRoster.state b).trees.get root=some t ∧
      ∃u : NativeCertificateRestrictions.Node t,u.tree=(claim k).entry.node.tree := by
  let r := claim k
  have read := (recorded b C cp eps k).2.2.2.1
  obtain ⟨t,inForest,fragment⟩ := NativeInnerScaleOwners.inherited b C cp r.slot.1 r.slot.2 read
  obtain ⟨u,source⟩ := NativePreplacementInnerPortSupport.embed fragment r.entry.node
  obtain ⟨root,stored⟩ := NativePreplacementHostBills.stored b eps t inForest
  exact ⟨root,_,stored,u,source⟩

theorem injective : Function.Injective claim := by
  intro x y eq
  have first := recorded b C cp eps x
  have last := recorded b C cp eps y
  rw [eq] at first
  apply Subtype.ext
  exact NativeAssignedZoneReceipts.distinct b C cp ((listed b C cp x.val).mp x.property).1
    ((listed b C cp y.val).mp y.property).1 x.val.2 y.val.2 (claim y) first.2.1 last.2.1

private theorem stock_le {A : Type*} [DecidableEq A] (fee : A→ℝ) (xs : List A)
    (positive : ∀a∈xs,0≤fee a) : xs.toFinset.sum fee≤(xs.map fee).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have rest:=ih (fun a h=>positive a (List.mem_cons_of_mem _ h))
    simp only [List.toFinset_cons,List.map_cons,List.sum_cons]
    by_cases seen : x∈xs.toFinset
    · rw [Finset.insert_eq_of_mem seen]
      linarith only [rest,positive x List.mem_cons_self]
    · rw [Finset.sum_insert seen]
      exact add_le_add_left rest _

def total : ℝ := ∑k : {k // k∈P},price (claim k)

theorem charged : total b C cp eps≤((stock).map price).sum := by
  classical
  let used := Finset.univ.image claim
  have sub : used⊆(stock).toFinset := by
    intro r mem
    obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp mem
    exact List.mem_toFinset.mpr (recorded b C cp eps k).1
  have pos (r : R) (mem : r∈stock) := (NativeAssignedAtomReceipts.actual b C cp eps r mem).2.2
  have eq : used.sum price=total b C cp eps := by
    dsimp only [used,total]
    exact Finset.sum_image (fun _ _ _ _ same=>injective b C cp eps same)
  rw [←eq]
  exact (Finset.sum_le_sum_of_subset_of_nonneg sub (fun r mem _=>pos r (List.mem_toFinset.mp mem))).trans
    (stock_le price stock pos)

theorem input : (ε:ℝ)*total b C cp eps≤172860*(q.addresses.size:ℝ) :=
  (mul_le_mul_of_nonneg_left (charged b C cp eps) ε.coe_nonneg).trans (NativeAssignedAtomReceipts.bounds b C cp eps)

end UndirectedSSSP.NativeAssignedZoneBudget
