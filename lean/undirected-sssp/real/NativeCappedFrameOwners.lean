import NativeColdFrontier
import NativeCutTable

/-! Map each physical Euler slot to the independent capped clock whose
current cell it reads. All binary wrappers of a fused clock point to
one live frame. The table is constructed from the compiler's actual
shared/independent distinction, with one write per registered node. -/
noncomputable section
namespace UndirectedSSSP.NativeCappedFrameOwners
open NativeColdGeometry (View)
open NativeCutPatches (Index)
open NativeClockLCA (size)
open NativeCutTable (extent extent_exact)

abbrev Table := Array Nat

def walk : {t : NativeColdGeometry.Tree} → {p : Option ℝ} → View A p t → Index t → Nat → Nat → Table → Table
  | _,_,.quiet _,_,_,_,tab => tab
  | _,_,.real _ id _ _,_,base,_,tab => tab.setIfInBounds base id
  | _,_,.clock _ _ _ id _ a b,.node lw _ li ri,base,_,tab =>
    let middle := base+extent lw+1
    walk b ri (middle+1) id (walk a li (base+1) id (tab.setIfInBounds middle id))
  | _,_,.share _ _ _ a b,.node lw _ li ri,base,parent,tab =>
    let middle := base+extent lw+1
    walk b ri (middle+1) parent (walk a li (base+1) parent (tab.setIfInBounds middle parent))

/-- Original slots in a quiet subtree are never queried on an active observation path. -/
def Correct : {t : NativeColdGeometry.Tree} → {p : Option ℝ} → View A p t → Nat → Nat → Table → Prop
  | _,_,.quiet _,_,_,_ => True
  | _,_,.real _ id _ _,base,_,tab => tab[base]?=some id
  | .join l _ _,_,.clock _ _ _ id _ a b,base,_,tab =>
    tab[base+size l+1]?=some id ∧ Correct a (base+1) id tab ∧ Correct b (base+size l+2) id tab
  | .join l _ _,_,.share _ _ _ a b,base,parent,tab =>
    tab[base+size l+1]?=some parent ∧ Correct a (base+1) parent tab ∧ Correct b (base+size l+2) parent tab

structure Writes (base width : Nat) (old result : Table) : Prop where
  size_eq : result.size=old.size
  preserved : ∀i,i<base ∨ base+width≤i → result[i]?=old[i]?

theorem transport {t p} (v : View A p t) (base parent : Nat) {old next : Table}
    (agree : ∀i,base≤i → i<base+size t → old[i]?=next[i]?) (ready : Correct v base parent old) : Correct v base parent next := by
  induction v generalizing base parent with
  | quiet => trivial
  | real b id row a => exact (agree base le_rfl (by simp [size])).symm.trans ready
  | @clock _ l r w positive rad id band a b il ir =>
    simp only [Correct] at ready ⊢
    simp only [size] at agree
    exact ⟨(agree _ (by omega) (by omega)).symm.trans ready.1,
      il _ _ (fun i low high => agree i (by omega) (by omega)) ready.2.1,
      ir _ _ (fun i low high => agree i (by omega) (by omega)) ready.2.2⟩
  | @share l r w id band a b il ir =>
    simp only [Correct] at ready ⊢
    simp only [size] at agree
    exact ⟨(agree _ (by omega) (by omega)).symm.trans ready.1,
      il _ _ (fun i low high => agree i (by omega) (by omega)) ready.2.1,
      ir _ _ (fun i low high => agree i (by omega) (by omega)) ready.2.2⟩

private theorem combine {l r : NativeColdGeometry.Tree} {p : Option ℝ} (a : View A p l) (b : View A p r)
    (base id : Nat) (tab first last : Table) (room : base+size l+size r+3≤tab.size)
    (left : Writes (base+1) (size l) (tab.setIfInBounds (base+size l+1) id) first)
    (okL : Correct a (base+1) id first) (right : Writes (base+size l+2) (size r) first last)
    (okR : Correct b (base+size l+2) id last) :
    Writes base (size l+size r+3) tab last ∧ last[base+size l+1]?=some id ∧
      Correct a (base+1) id last ∧ Correct b (base+size l+2) id last := by
  have center : base+size l+1<tab.size := by omega
  constructor
  · refine ⟨right.size_eq.trans (left.size_eq.trans (Array.size_setIfInBounds ..)),?_⟩
    intro i away
    rw [right.preserved i (by omega),left.preserved i (by omega)]
    exact Array.getElem?_setIfInBounds_ne (by omega)
  · refine ⟨?_,transport a _ _ (fun i low high => (right.preserved i (by omega)).symm) okL,okR⟩
    rw [right.preserved _ (by omega),left.preserved _ (by omega)]
    simp [Array.setIfInBounds,center]

theorem checked {t p} (v : View A p t) (idx : Index t) (base parent : Nat) (tab : Table)
    (room : base+size t≤tab.size) :
    Writes base (size t) tab (walk v idx base parent tab) ∧ Correct v base parent (walk v idx base parent tab) := by
  induction v generalizing base parent tab with
  | quiet => exact ⟨⟨rfl,fun _ _ => rfl⟩,trivial⟩
  | real b id row a =>
    have inside : base<tab.size := by simp only [size] at room;omega
    refine ⟨⟨Array.size_setIfInBounds ..,fun i away => Array.getElem?_setIfInBounds_ne (by simp only [size] at away;omega)⟩,?_⟩
    simp [Correct,walk,Array.setIfInBounds,inside]
  | @clock _ l r w positive rad id band a b il ir =>
    cases idx with
    | node lw rw li ri =>
      simp only [walk,Correct,extent_exact,size] at room ⊢
      have left := il li (base+1) id (tab.setIfInBounds (base+size l+1) id) (by simp only [Array.size_setIfInBounds];omega)
      have right := ir ri (base+size l+2) id _ (by rw [left.1.size_eq,Array.size_setIfInBounds];omega)
      exact combine a b base id tab _ _ (by omega) left.1 left.2 right.1 right.2
  | @share l r w id band a b il ir =>
    cases idx with
    | node lw rw li ri =>
      simp only [walk,Correct,extent_exact,size] at room ⊢
      have left := il li (base+1) parent (tab.setIfInBounds (base+size l+1) parent) (by simp only [Array.size_setIfInBounds];omega)
      have right := ir ri (base+size l+2) parent _ (by rw [left.1.size_eq,Array.size_setIfInBounds];omega)
      exact combine a b base parent tab _ _ (by omega) left.1 left.2 right.1 right.2

def build {t} (v : View A none t) (idx : Index t) : Table := walk v idx 0 0 (Array.replicate (size t) 0)

theorem valid {t} (v : View A none t) (idx : Index t) : Correct v 0 0 (build v idx) :=
  (checked v idx 0 0 _ (by simp)).2

end UndirectedSSSP.NativeCappedFrameOwners
