import NativeWideDefining
import ReferencePivots
import Mathlib.Data.Finset.Prod

/-! Quantify the physical volume of a pivot-deletion component. The
postorder bound uses actual customer mass, so one hard host may carry any
number of different soft sites. Four shell states per role and eight
address slots per physical site give the explicit multiplicity. -/

noncomputable section
namespace UndirectedSSSP.NativeAtomVolume

open scoped NNReal BigOperators
open TreeMarks (Forest)
open ReferencePivots (SmallMass exposedMass customerMass hostMass)
open PostorderMarks (groups exposedIDs layout labels flags edge)
open ExecutableFrontend (InputEdges SourceMask)
open NativeWideDefining (Vertex role)
open NativeGroupedSolve (geometry)
open NativeRadialCompiler (parameters)
open NativeRoles (Table)

private theorem exposed {A : Type*} (weight : A → Nat) (t : Forest (A×Bool)) :
    ((exposedIDs t).map weight).sum=exposedMass weight t := by
  induction t with
  | nil => rfl
  | node a c s ic is =>
    obtain ⟨v,b⟩ := a
    cases b <;> simp [exposedIDs,exposedMass,ic,is,Nat.add_assoc]

theorem groups_mass {A : Type*} (weight : A → Nat) (limit : Nat) (t : Forest (A×Bool))
    (small : SmallMass weight limit t) : ∀ G∈groups t,(G.map weight).sum<limit := by
  induction t with
  | nil => simp [groups,layout]
  | node a c s ic is =>
    obtain ⟨v,b⟩ := a
    obtain ⟨root,sc,ss⟩ := small
    specialize ic sc
    specialize is ss
    cases b <;> intro G member
    · simp only [groups,layout,List.mem_append,List.mem_cons] at member
      rcases member with (rfl|h)|h|h
      · simpa only [List.map_cons,List.sum_cons,exposed] using root rfl
      · exact is _ (List.mem_append_left _ h)
      · exact ic _ (List.mem_append_right _ h)
      · exact is _ (List.mem_append_right _ h)
    · simp only [groups,layout,List.mem_append] at member
      rcases member with h|(h|h)|h
      · exact is _ (List.mem_append_left _ h)
      · exact ic _ (List.mem_append_left _ h)
      · exact ic _ (List.mem_append_right _ h)
      · exact is _ (List.mem_append_right _ h)

private def customers {n b : Nat} (data : Table n b) (hs : List (Fin n)) :=
  Finset.univ.filter (fun x => (data.get x).host∈hs)

private theorem customers_bound {n b : Nat} (data : Table n b) (hs : List (Fin n)) :
    (customers data hs).card ≤ (hs.map (hostMass data).get).sum := by
  classical
  induction hs with
  | nil => simp [customers]
  | cons h hs ih =>
    let one := Finset.univ.filter (fun x => (data.get x).host=h)
    have next : customers data (h::hs)=one∪customers data hs := by ext x; simp [customers,one]
    have small : one.card≤(hostMass data).get h := by
      rw [ReferencePivots.host_mass_at,Finset.card_eq_sum_ones,Finset.sum_filter]
      apply Finset.sum_le_sum
      intro x _
      split
      · generalize (data.get x).hard=hard
        cases hard <;> decide
      · rfl
    simpa only [next,List.map_cons,List.sum_cons] using
      (Finset.card_union_le one (customers data hs)).trans (Nat.add_le_add small ih)

variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s} (q : mask.Quotient)
set_option quotPrecheck false
local notation "N" => q.addresses.size
local notation "data" => NativeRoles.table (geometry q (parameters N))

theorem site_value (i : Vertex q) : (role q i).site.val=i.val/32 := by
  have fits : i.val/4/8<N := by have h := i.isLt; omega
  change (if h : i.val/4/8<N then (⟨_,h⟩ : Fin N) else q.source).val=i.val/32
  rw [dite_eq_left fits]
  change i.val/4/8=i.val/32
  rw [Nat.div_div_eq_div_mul]

/-- Count a nodup physical roster by its actual hard hosts, including
inactive phase/address slots should they occur in this roster. -/
theorem roster_mass (sites : List (Vertex q)) (distinct : sites.Nodup) (hs : List (Fin N))
    (inside : ∀ i∈sites,((data).get (role q i).site).host∈hs) :
    sites.length ≤ 32*(hs.map (hostMass data).get).sum := by
  classical
  let tuple (i : Vertex q) : Fin N × Fin 32 := ⟨(role q i).site,⟨i.val%32,Nat.mod_lt _ (by decide)⟩⟩
  have contained : Set.MapsTo tuple (↑sites.toFinset) ↑(customers data hs ×ˢ (Finset.univ : Finset (Fin 32))) := by
    intro i mem
    exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,inside i (List.mem_toFinset.mp mem)⟩,Finset.mem_univ _⟩
  have injective : Function.Injective tuple := by
    intro i j eq
    have div := congrArg (fun p : Fin N × Fin 32 => p.1.val) eq
    have mod := congrArg (fun p : Fin N × Fin 32 => p.2.val) eq
    change (role q i).site.val=(role q j).site.val at div
    rw [site_value,site_value] at div
    change i.val%32=j.val%32 at mod
    exact Fin.ext (by omega)
  have bound := Finset.card_le_card_of_injOn tuple contained injective.injOn
  rw [List.toFinset_card_of_nodup distinct,Finset.card_product,Finset.card_univ,Fintype.card_fin,Nat.mul_comm] at bound
  exact bound.trans (Nat.mul_le_mul_left 32 (customers_bound data hs))

/-- A whole atom contained in one surviving physical deletion branch has
at most 32 times the actual weighted sealing threshold. -/
theorem component (t : Forest (Fin N×Bool)) (limit : Nat) (small : SmallMass (hostMass data).get limit t)
    (nd : (labels Prod.fst t).Nodup) (x : Fin N) (present : x∈labels Prod.fst t) (clear : x∉flags t)
    (sites : List (Vertex q)) (distinct : sites.Nodup)
    (paths : ∀ i∈sites,Relation.ReflTransGen (fun a b =>
      edge Prod.fst t a b ∧ a∉flags t ∧ b∉flags t ∧ True ∧ True) x ((data).get (role q i).site).host) :
    sites.length < 32*limit := by
  obtain ⟨hs,member,covers⟩ := PostorderMarks.component_group t nd (fun _ => True) x present clear
  exact (roster_mass q sites distinct hs (fun i mem => covers _ (paths i mem))).trans_lt
    (Nat.mul_lt_mul_of_pos_left (groups_mass _ limit t small hs member) (by decide))

end UndirectedSSSP.NativeAtomVolume
