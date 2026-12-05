import NativeSoftBodyPriceTrie

/-! Pruned traversal of live prices for one owner and root. Rejected
subtrees cost one check. A false positive is counted where an expanded
subtree returns no ticket. -/
noncomputable section
namespace UndirectedSSSP.NativeSoftBodyPriceReport

open NativeSoftBodyPriceTrie (Trie Hit Box Sound contains entries single)
open NativeCuts (Cut)
local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock

variable (compare : DecidableLE ℝ) (root owner : Nat) (cut : Nat → Cut ℝ)

def accepts (c : Cut ℝ) (z : ℝ) : Bool :=
  if c.closed then @decide _ (compare z c.endpoint) else !(@decide _ (compare c.endpoint z))

theorem accepted (c : Cut ℝ) (z : ℝ) : accepts compare c z=true ↔ c.Admits z := by
  cases c with
  | mk hi flag => cases flag <;> simp [accepts,Cut.Admits]

def feasible (b : Box) : Bool :=
  (decide (b.first≤owner) && decide (owner≤b.last)) &&
    (decide (b.home<root) || (decide (b.home=root) && accepts compare (cut b.ordinal) b.price))

def Due (x : Hit n) : Prop :=
  x.body=owner ∧ (x.home<root ∨ x.home=root ∧ (cut x.ordinal).Admits x.price)

theorem literal (x : Hit n) : feasible compare root owner cut (single x)=true ↔ Due root owner cut x := by
  change ((decide (x.body≤owner) && decide (owner≤x.body)) &&
    (decide (x.home<root) || (decide (x.home=root) && accepts compare (cut x.ordinal) x.price)))=true ↔ _
  by_cases eq : x.body=owner
  · simp [Due,eq,accepted]
  · have apart : ¬(x.body≤owner ∧ owner≤x.body) := fun h => eq (le_antisymm h.1 h.2)
    simp [Due,eq,apart]

def Ordered (cut : Nat → Cut ℝ) : Prop := ∀ i j, i≤j → (cut j).Included (cut i)

theorem covered (ordered : Ordered cut) (b : Box) (x : Hit n)
    (inside : contains b x) (due : Due root owner cut x) : feasible compare root owner cut b=true := by
  simp only [feasible,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,accepted]
  obtain ⟨first,last,home,rank,price⟩ := inside
  obtain ⟨eq,old|⟨now,admitted⟩⟩ := due
  · exact ⟨eq ▸ ⟨first,last⟩,.inl (home.trans_lt old)⟩
  · refine ⟨eq ▸ ⟨first,last⟩,?_⟩
    by_cases early : b.home<root
    · exact .inl early
    · exact .inr ⟨by omega,(cut b.ordinal).downward price (ordered _ _ rank admitted)⟩

structure Report (n : Nat) where
  emit : List (Hit n) → List (Hit n)
  reported : Nat
  checks : Nat
  failed : Nat

def stop : Report n := ⟨id,0,1,0⟩

def visit : Trie n d → Report n
  | .nil => stop
  | .leaf x => if feasible compare root owner cut (single x) then ⟨List.cons x,1,1,0⟩ else stop
  | .fork b l r =>
    if feasible compare root owner cut b then
      let a := visit l
      let c := visit r
      let count := a.reported+c.reported
      ⟨fun tail => a.emit (c.emit tail),count,1+a.checks+c.checks,
        a.failed+c.failed+(if count=0 then 1 else 0)⟩
    else stop

theorem exact_ (ordered : Ordered cut) (t : Trie n d) (good : Sound t) (tail : List (Hit n)) (x : Hit n) :
    x∈(visit compare root owner cut t).emit tail ↔ x∈entries t ∧ Due root owner cut x ∨ x∈tail := by
  induction t generalizing tail with
  | nil => simp [visit,stop,entries]
  | leaf y =>
    by_cases ready : feasible compare root owner cut (single y)=true
    · have ok := (literal compare root owner cut y).mp ready
      simp [visit,ready,entries] <;> grind
    · have no : ¬Due root owner cut y := fun h => ready ((literal compare root owner cut y).mpr h)
      simp [visit,ready,stop,entries] <;> grind
  | fork box l r il ir =>
    by_cases ready : feasible compare root owner cut box=true
    · simp only [visit,ready,ite_true,entries,List.mem_append,il good.1,ir good.2.1] <;> tauto
    · have no : ¬(x∈entries l++entries r ∧ Due root owner cut x) :=
        fun h => ready (covered compare root owner cut ordered box x (good.2.2 x h.1) h.2)
      simp only [visit,ready,ite_false,stop,entries,id_eq] <;> tauto

theorem measured (t : Trie n d) (tail : List (Hit n)) :
    let out := visit compare root owner cut t
    (out.emit tail).length=out.reported+tail.length ∧ out.checks≤1+2*(d*out.reported+out.failed) := by
  induction t generalizing tail with
  | nil => simp [visit,stop]
  | leaf y => simp only [visit];split <;> simp [stop,Nat.add_comm]
  | @fork height box l r il ir =>
    by_cases ready : feasible compare root owner cut box=true
    · let left := visit compare root owner cut l
      let right := visit compare root owner cut r
      obtain ⟨lenL,billL⟩ := il (right.emit tail)
      obtain ⟨lenR,billR⟩ := ir tail
      change (left.emit (right.emit tail)).length=left.reported+(right.emit tail).length at lenL
      change (right.emit tail).length=right.reported+tail.length at lenR
      change left.checks≤1+2*(height*left.reported+left.failed) at billL
      change right.checks≤1+2*(height*right.reported+right.failed) at billR
      simp only [visit,ready,ite_true]
      change (left.emit (right.emit tail)).length=left.reported+right.reported+tail.length ∧
        1+left.checks+right.checks≤1+2*((height+1)*(left.reported+right.reported)+
          (left.failed+right.failed+(if left.reported+right.reported=0 then 1 else 0)))
      constructor
      · rw [lenL,lenR,Nat.add_assoc]
      · rw [Nat.succ_mul height,Nat.mul_add height]
        by_cases empty : left.reported+right.reported=0
        · rw [ite_eq_left empty];omega
        · rw [ite_eq_right empty];omega
    · simp [visit,ready,stop]

end UndirectedSSSP.NativeSoftBodyPriceReport
