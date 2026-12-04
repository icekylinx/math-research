import NativeColdGeometry

/-! Every retained recursive cell has its true original preorder slot,
directly named extreme leaves and physical reserve. Every suppressed
subtree contains only unregistered positions in the one physical tape. -/

noncomputable section
namespace UndirectedSSSP.NativeColdRegistration

open OrderedCuts (rank)
open NativeColdGeometry (Tree View Fits merge build)
open NativeClockBlueprint (size)

def Valid (read : Nat → Option A) (reserve : Nat → ℝ) :
    {p : Option ℝ} → {t : Tree} → Nat → Nat → View A p t → Prop
  | _,t,_,i,.quiet _ => Fits read i (i+rank.lpack t) none
  | _,_,id,i,.real _ slot row a => slot=id ∧ row=i ∧ read i=some a
  | p,.join l w r,id,i,.clock _ _ s j b left right =>
    j=id ∧ s=reserve id ∧ p≠some w ∧ Fits read i (i+rank.lpack (.join l w r)) (some b) ∧
    Valid read reserve (id+1) i left ∧ Valid read reserve (id+1+size l) (i+rank.lpack l) right
  | _,.join l w r,id,i,.share _ j b left right =>
    j=id ∧ Fits read i (i+rank.lpack (.join l w r)) (some b) ∧
    Valid read reserve (id+1) i left ∧ Valid read reserve (id+1+size l) (i+rank.lpack l) right

theorem bounds {read : Nat → Option A} {reserve : Nat → ℝ} {t : Tree} {view : View A p t} {id i}
    (valid : Valid read reserve id i view) : Fits read i (i+rank.lpack t) view.band := by
  cases view with
  | quiet => exact valid
  | real b slot y a =>
    obtain ⟨_,equal,named⟩ := valid
    subst y
    refine ⟨le_rfl,le_rfl,Nat.lt_succ_self _,by simp [named],by simp [named],?_⟩
    intro j lo hi _;change j<i+1 at hi;change i≤j ∧ j≤i;omega
  | clock => exact valid.2.2.2.1
  | share => exact valid.2.1

theorem registered (reserve : Nat → ℝ) (read : Nat → Option A) (p : Option ℝ) (id i : Nat)
    (t : Tree) (pos : CompleteNativeGrid.PositiveWidths t) :
    Valid read reserve id i (build reserve read p id i t pos).view := by
  induction t generalizing p id i with
  | vertex b =>
    rw [build];cases got : read i with
    | none =>
      intro j lo hi
      change j<i+1 at hi
      have equal : j=i := by omega
      rwa [equal]
    | some a => exact ⟨rfl,rfl,got⟩
  | join l w r il ir =>
    let left := build reserve read (some w) (id+1) i l pos.2.1
    let right := build reserve read (some w) left.nextNode left.nextLeaf r pos.2.2
    have lengths := NativeColdGeometry.measured reserve read (some w) (id+1) i l pos.2.1
    have nr : left.nextNode=id+1+size l := lengths.1
    have lr : left.nextLeaf=i+rank.lpack l := lengths.2.1
    have goodL : Valid read reserve (id+1) i left.view := il ..
    have goodR : Valid read reserve (id+1+size l) (i+rank.lpack l) right.view := by
      rw [←nr,←lr];exact ir ..
    let joined := merge left.view.band right.view.band
    have good : Fits read i (i+rank.lpack (.join l w r)) joined := by
      have a := bounds goodL
      have b := bounds goodR
      change Fits read i (i+(rank.lpack l+rank.lpack r)) joined
      rw [←Nat.add_assoc]
      exact NativeColdGeometry.joined (Nat.le_add_right ..) (Nat.le_add_right ..) a b
    rw [build]
    change Valid read reserve id i (NativeColdGeometry.node w pos.1 reserve id left.view right.view)
    cases frozen : merge left.view.band right.view.band with
    | none =>
      simp only [NativeColdGeometry.node,frozen]
      change Fits read i (i+rank.lpack (.join l w r)) none
      exact frozen ▸ good
    | some b =>
      have exact_ : Fits read i (i+rank.lpack (.join l w r)) (some b) := frozen ▸ good
      by_cases shared : p=some w
      · subst p
        simp only [NativeColdGeometry.node,frozen]
        exact ⟨rfl,exact_,goodL,goodR⟩
      · simp only [NativeColdGeometry.node,frozen,dite_eq_right shared]
        exact ⟨rfl,rfl,shared,exact_,goodL,goodR⟩

end UndirectedSSSP.NativeColdRegistration
