import NativePricedDiscovery

/-! Each fresh target prepays the closed sweep of its actual ordered
outgoing tails and both traversals of the incoming arc. This yields a
travel bound for the numerical timestamp register even when parallel
arcs recur and finished targets are inspected repeatedly. -/
noncomputable section
namespace UndirectedSSSP.NativeDiscoveryTravel
open scoped NNReal BigOperators
open NativePricedDiscovery (Arc State scan run empty)
variable {A : Type*} {d : Nat} (dist : A→A→ℝ≥0)

def travel (y : A) : A→List (Arc d A)→ℝ≥0
  | x,[] => dist x y
  | x,a::as => dist x a.tail+travel y a.tail as

theorem direct (triangle : ∀a b c,dist a c≤dist a b+dist b c) (x y : A) (todo : List (Arc d A)) :
    dist x y≤travel dist y x todo := by
  induction todo generalizing x with
  | nil => rfl
  | cons a rest ih => exact (triangle x a.tail y).trans (add_le_add le_rfl (ih a.tail))

def balance (funds : Fin d→ℝ≥0) (s : NativeSCCDFS.State d) := ∑i,if s.owner.get i=none then funds i else 0

theorem debit (funds : Fin d→ℝ≥0) (s : NativeSCCDFS.State d) (i : Fin d) (fresh : s.owner.get i=none) :
    balance funds (NativeSCCDFS.enter s i 0)+funds i=balance funds s := by
  unfold balance
  rw [←Finset.sum_erase_add _ _ (Finset.mem_univ i),←Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  have eq : (∑h∈(Finset.univ : Finset (Fin d)).erase i,if (NativeSCCDFS.enter s i 0).owner.get h=none then funds h else 0)=
    ∑h∈(Finset.univ : Finset (Fin d)).erase i,if s.owner.get h=none then funds h else 0 := by
    apply Finset.sum_congr rfl
    intro h mem
    simp [Ne.symm (Finset.ne_of_mem_erase mem)]
  rw [eq]
  simp [fresh]

variable (rows : Vector (List (Arc d A)) d) (funds : Fin d→ℝ≥0)
local notation "cash" => balance funds
local notation "walk" => travel dist

def Fits (a : Arc d A) := 2*a.price+walk a.head a.head (rows.get a.target)≤funds a.target

theorem bounded (triangle : ∀a b c,dist a c≤dist a b+dist b c) (built : ∀i a,a∈rows.get i → Fits dist rows funds a)
    (fuel : Nat) (s : State d A) (x y : A) (todo : List (Arc d A)) (fit : ∀a∈todo,Fits dist rows funds a) :
    let out := scan rows dist fuel s x y todo
    out.clock+cash out.search≤s.clock+cash s.search+walk y x todo := by
  induction fuel generalizing s x y todo with
  | zero =>
    change s.clock+dist x y+cash s.search≤_
    rw [add_right_comm]
    exact add_le_add le_rfl (direct dist triangle x y todo)
  | succ fuel ih =>
    cases todo with
    | nil =>
      change s.clock+dist x y+cash s.search≤s.clock+cash s.search+dist x y
      rw [add_right_comm]
    | cons a todo =>
      have tail := fun q (mem : q∈todo) => fit q (List.mem_cons_of_mem a mem)
      let atTail := NativePricedDiscovery.move dist s x a.tail
      by_cases fresh : s.search.owner.get a.target=none
      · let start := NativePricedDiscovery.arrive atTail a
        let below := scan rows dist fuel start a.head a.head (rows.get a.target)
        let end_ := NativePricedDiscovery.finish below a
        have physical := ih start a.head a.head (rows.get a.target) (built a.target)
        change below.clock+cash below.search≤s.clock+dist x a.tail+a.price+cash (NativeSCCDFS.enter s.search a.target 0)+walk a.head a.head (rows.get a.target) at physical
        have rest := ih end_ a.tail y todo tail
        change _≤below.clock+a.price+cash below.search+walk y a.tail todo at rest
        have toll := fit a List.mem_cons_self
        unfold Fits at toll
        have used := debit funds s.search a.target fresh
        change (scan rows dist (fuel+1) s x y (a::todo)).clock+cash (scan rows dist (fuel+1) s x y (a::todo)).search≤s.clock+cash s.search+(dist x a.tail+walk y a.tail todo)
        rw [scan,ite_eq_left fresh]
        apply rest.trans
        rw [add_right_comm below.clock]
        calc
          _ ≤ (s.clock+dist x a.tail+a.price+cash (NativeSCCDFS.enter s.search a.target 0)+walk a.head a.head (rows.get a.target))+a.price+walk y a.tail todo :=
            add_le_add (add_le_add physical le_rfl) le_rfl
          _ = s.clock+(cash (NativeSCCDFS.enter s.search a.target 0)+(2*a.price+walk a.head a.head (rows.get a.target)))+(dist x a.tail+walk y a.tail todo) := by ring
          _ ≤ s.clock+(cash (NativeSCCDFS.enter s.search a.target 0)+funds a.target)+(dist x a.tail+walk y a.tail todo) :=
            add_le_add (add_le_add le_rfl (add_le_add le_rfl toll)) le_rfl
          _ = _ := by rw [used]
      · change (scan rows dist (fuel+1) s x y (a::todo)).clock+cash (scan rows dist (fuel+1) s x y (a::todo)).search≤s.clock+cash s.search+(dist x a.tail+walk y a.tail todo)
        rw [scan,ite_eq_right fresh]
        apply (ih (NativePricedDiscovery.skip atTail) a.tail y todo tail).trans
        change s.clock+dist x a.tail+cash s.search+_≤_
        rw [add_right_comm s.clock,add_assoc]

theorem actual (triangle : ∀a b c,dist a c≤dist a b+dist b c) (built : ∀i a,a∈rows.get i → Fits dist rows funds a)
    (x : A) (roots : List (Arc d A)) (fit : ∀a∈roots,Fits dist rows funds a) :
    (run rows dist x roots).clock≤(∑i,funds i)+walk x x roots := by
  have h := bounded dist rows funds triangle built (NativeSCCDFS.budget (NativePricedDiscovery.ids rows)) empty x x roots fit
  change (run rows dist x roots).clock+cash (run rows dist x roots).search≤0+cash (NativeSCCDFS.empty d)+_ at h
  simp only [zero_add,balance,NativeSCCDFS.empty_owner,ite_true] at h
  exact (le_add_of_nonneg_right zero_le).trans h

end UndirectedSSSP.NativeDiscoveryTravel
