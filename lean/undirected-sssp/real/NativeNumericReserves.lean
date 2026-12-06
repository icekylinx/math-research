import NativePhysicalReserveTable

/-! Execute physical reserve construction using only numerical cached
quotes. Original-graph legs are used to certify equality with the proved
physical postorder, while the metered constructor reads one quote at
most per binary node and scatters the same immutable reserve cells. -/

noncomputable section
set_option maxHeartbeats 1800000
namespace UndirectedSSSP.NativeNumericReserves
open scoped NNReal
open NativeCappedForest (ClockTree)
open NativeClockGaps (Anchors Leg)
open NativePhysicalReserveTree (Cell Pass)
open NativeClockBlueprint (size)
open MarkTree (Site)
open OriginalOutput (Graph)
variable {A V I : Type*} {G : Graph V ℝ≥0 I} {pts : Anchors A V}

def merge (quote : A→A→ℝ≥0) (l r : Cell A) : Cell A :=
  match l.first,r.first with
  | none,_ => r
  | some _,none => l
  | some a,some b => ⟨some a,max l.radius (r.radius+quote a b)⟩

def query (l r : Cell A) : Nat := if l.first.isSome && r.first.isSome then 1 else 0

def run (quote : A→A→ℝ≥0) : (t : ClockTree)→(Site t→Option A)→Nat→List (Nat×Cell A)→Pass A × Nat
  | .vertex b,name,base,tail =>
    let value : Cell A := ⟨name (.vertex b),0⟩
    (⟨base+1,value,(base,value)::tail⟩,0)
  | .join l _ r,name,base,tail =>
    let left := run quote l (name ∘ Site.left) (base+1) tail
    let right := run quote r (name ∘ Site.right) left.1.next left.1.rows
    let value := merge quote left.1.value right.1.value
    (⟨right.1.next,value,(base,value)::right.1.rows⟩,left.2+right.2+query left.1.value right.1.value)

def table (quote : A→A→ℝ≥0) (t : ClockTree) (name : Site t→Option A) : Vector (Option (Cell A)) (size t) :=
  NativeMergePointers.scatter ((run quote t name 0 []).1.rows.filterMap (NativePhysicalReserveTable.encode (size t)))

variable (quote : A→A→ℝ≥0) (roads : ∀a b,Leg G pts a b)
  (priced : ∀a b,(roads a b).cost=(quote a b:ℝ))

include priced in
theorem merge_exact (l r : Cell A) : merge quote l r=NativePhysicalReserveTree.merge roads l r := by
  have same (a b : A) : quote a b=NativePhysicalReserveTree.bill (roads a b) := by
    apply NNReal.coe_injective
    simpa only [NativePhysicalReserveTree.bill,NNReal.coe_add,NativeClockGaps.Leg.cost] using (priced a b).symm
  cases left : l.first <;> cases right : r.first <;> simp [merge,NativePhysicalReserveTree.merge,left,right,same]

include priced in
theorem exact (t : ClockTree) (name : Site t→Option A) (base : Nat) (tail : List (Nat×Cell A)) :
    (run quote t name base tail).1=NativePhysicalReserveTree.run roads t name base tail := by
  induction t generalizing base tail with
  | vertex => rfl
  | join l w r il ir =>
    simp only [run,NativePhysicalReserveTree.run,il,ir,merge_exact quote roads priced]

include priced in
theorem table_exact (t : ClockTree) (name : Site t→Option A) :
    table quote t name=NativePhysicalReserveTable.table roads t name := by
  unfold table NativePhysicalReserveTable.table
  rw [exact quote roads priced]

theorem queries (t : ClockTree) (name : Site t→Option A) (base : Nat) (tail : List (Nat×Cell A)) :
    (run quote t name base tail).2≤size t := by
  induction t generalizing base tail with
  | vertex => simp [run,size]
  | join l w r il ir =>
    let left := run quote l (name ∘ Site.left) (base+1) tail
    let right := run quote r (name ∘ Site.right) left.1.next left.1.rows
    have a := il (name ∘ Site.left) (base+1) tail
    have b := ir (name ∘ Site.right) left.1.next left.1.rows
    have c : query left.1.value right.1.value≤1 := by unfold query; split <;> omega
    change left.2≤size l at a
    change right.2≤size r at b
    change left.2+right.2+query left.1.value right.1.value≤1+size l+size r
    omega

include priced in
theorem work (t : ClockTree) (name : Site t→Option A) :
    (run quote t name 0 []).1.next=size t ∧
      (run quote t name 0 []).1.rows.length=size t ∧ (run quote t name 0 []).2≤size t := by
  have measured := NativePhysicalReserveTree.measured roads t name 0 []
  rw [exact quote roads priced]
  exact ⟨by simpa using measured.1,by simpa using measured.2.2,queries quote t name 0 []⟩

end UndirectedSSSP.NativeNumericReserves
