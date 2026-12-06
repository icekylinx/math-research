import HandledPrimCost
import HandledPrimMST

/-! Sum the measured handled Prim passes over the actual quotient sizes.
Every quotient keeps the input edge IDs, so its edge count stays fixed. -/

namespace UndirectedSSSP.HandledPrimFourCost

open TruncatedPrim (Graph Site Connected quotient)
open HandledPrimMST (State initial advance four runPass runPass_eq edgeRecords materialize materialize_eq)
open Accounting (bits iterBits T L)
open HeapDegreeHistory (bucketCapacity)

variable {n m : Nat} {W : Type*} [LinearOrder W]

/-- The representatives counted here are the ones produced by the executed
handled pass. The reference certificate's root credit pays for them. -/
theorem runPass_sizes (g : Graph n m W) (conn : Connected g) (B : Nat) :
    let done := runPass g B
    done.representatives.length ≤ n ∧ done.edges.length ≤ n ∧
      (done.representatives.length-1)*B ≤ 2*m := by
  obtain ⟨ref,valid,full⟩ := HandledPrimPass.checked_pass g (TruncatedPrim.rows g) conn B
  rw [← runPass_eq g B] at valid
  have roots : (runPass g B).representatives.length = ref.roots.card := by
    rw [← List.toFinset_card_of_nodup valid.unique,valid.roots]
  have scanned : ref.scans = 2*m := ref.read_count.trans (full ▸ TruncatedPrim.all_incidences g)
  have selected := ref.extract_bound
  rw [full,Finset.card_univ,Fintype.card_fin] at selected
  refine ⟨?_,?_,?_⟩
  · rw [roots]
    simpa using Finset.card_le_univ ref.roots
  · rw [valid.edges]
    exact selected
  · rw [roots,← scanned]
    exact ref.root_credit

/-- The next quotient's size is the actual pass's representative count.
The product form is convenient for paying the next pass's smaller width. -/
theorem advance_sizes (g : Graph n m W) (conn : Connected g) (s : State g) (B : Nat) :
    (advance g conn s B).count ≤ s.count ∧ ((advance g conn s B).count-1)*B ≤ 2*m := by
  let h := quotient g s.contract.owner
  have hConnected := TruncatedPrim.connected_quotient g conn s.contract.owner (fun y => ⟨_,s.contract.inverse y⟩)
  have sizes := runPass_sizes h hConnected B
  exact ⟨sizes.1,sizes.2.2⟩

omit [LinearOrder W] in
/-- Count the edge-cache slots and the literal incidence stream. Their
constant coefficients include direct address reads and row insertion. -/
def edgePreparation (g : Graph n m W) : Nat :=
  16*(edgeRecords g).toArray.size + 8*(TruncatedPrim.allDarts m).length

omit [LinearOrder W] in
theorem edgePreparation_count (g : Graph n m W) : edgePreparation g = 32*m := by
  unfold edgePreparation edgeRecords TruncatedPrim.allDarts
  simp only [Vector.size_toArray,List.length_append,List.length_map,List.length_finRange]
  omega

/-- The recorded pass cost plus linear preparation. Edge preparation counts
the quotient edge cache and two incidence rows per input edge. Address
preparation counts the dense rows and representative tables, and copies
only the newly kept edge list when extending the output. -/
def advanceWork (g : Graph n m W) (s : State g) (B : Nat) : Nat :=
  let h := quotient g s.contract.owner
  let cached := materialize h
  let done := runPass h B
  HandledPrimCost.Pass.passWork cached (TruncatedPrim.rows cached) B + edgePreparation h + 2*s.count +
    3*done.representatives.length + done.edges.length

theorem advance_work_le (g : Graph n m W) (conn : Connected g) (s : State g) (B : Nat) :
    advanceWork g s B ≤ 112*m+(48*bits B+36)*s.count := by
  let h := quotient g s.contract.owner
  have hConnected := TruncatedPrim.connected_quotient g conn s.contract.owner (fun y => ⟨_,s.contract.inverse y⟩)
  have ran := HandledPrimCost.Pass.pass_amortized h (TruncatedPrim.rows h) hConnected B
  have sizes := runPass_sizes h hConnected B
  have exactWork : HandledPrimCost.Pass.passWork (materialize h) (TruncatedPrim.rows (materialize h)) B =
      HandledPrimCost.Pass.passWork h (TruncatedPrim.rows h) B :=
    congrArg (fun graph => HandledPrimCost.Pass.passWork graph (TruncatedPrim.rows graph) B) (materialize_eq h)
  change HandledPrimCost.Pass.passWork (materialize h) (TruncatedPrim.rows (materialize h)) B + edgePreparation h +
    2*s.count + 3*(runPass h B).representatives.length + (runPass h B).edges.length ≤ _
  rw [exactWork,edgePreparation_count]
  change HandledPrimCost.Pass.passWork h (TruncatedPrim.rows h) B ≤ 80*m+(16*(3*bits B)+30)*s.count at ran
  have coefficient : (48*bits B+36)*s.count = (16*(3*bits B)+30)*s.count+6*s.count := by
    rw [show 48*bits B+36 = (16*(3*bits B)+30)+6 by omega,Nat.add_mul]
  rw [coefficient]
  omega

/-- The four charges follow the executable chain on successively compressed
graphs, using the original graph's parameter schedule. -/
def fourWork (g : Graph n m W) (conn : Connected g) : Nat :=
  let initialState := initial g
  let a := advance g conn initialState (T n)
  let b := advance g conn a (iterBits 2 n)
  let c := advance g conn b (iterBits 1 n)
  advanceWork g initialState (T n) + advanceWork g a (iterBits 2 n) +
    advanceWork g b (iterBits 1 n) + advanceWork g c n

private theorem later_charge (n m q prev level : Nat) (positive : 0 < prev)
    (roots : (q-1)*prev ≤ 2*m) (scale : bits level ≤ prev) (size : prev ≤ 3*n) :
    112*m+(48*bits level+36)*q ≤ 280*m+252*n := by
  have fee : 48*bits level+36 ≤ 84*prev := by omega
  have parts := Nat.mul_le_mul_right q fee
  have degree : q*prev ≤ 2*m+prev := by
    rw [Nat.sub_one_mul] at roots
    omega
  have charged : (84*prev)*q ≤ 84*(2*m+prev) := by
    calc
      _ = 84*(q*prev) := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul_left 84 degree
  rw [Nat.mul_add] at charged
  omega

theorem fourWork_le (g : Graph n m W) (conn : Connected g) :
    fourWork g conn ≤ 1000*(m+n*L n) := by
  let s := initial g
  let a := advance g conn s (T n)
  let b := advance g conn a (iterBits 2 n)
  let c := advance g conn b (iterBits 1 n)
  have aInfo := advance_sizes g conn s (T n)
  have bInfo := advance_sizes g conn a (iterBits 2 n)
  have cInfo := advance_sizes g conn b (iterBits 1 n)
  have first := advance_work_le g conn s (T n)
  have second := advance_work_le g conn a (iterBits 2 n)
  have third := advance_work_le g conn b (iterBits 1 n)
  have last := advance_work_le g conn c n
  change a.count ≤ n ∧ (a.count-1)*T n ≤ 2*m at aInfo
  change b.count ≤ a.count ∧ (b.count-1)*iterBits 2 n ≤ 2*m at bInfo
  change c.count ≤ b.count ∧ (c.count-1)*iterBits 1 n ≤ 2*m at cInfo
  change 112*m+(48*L n+36)*n ≥ advanceWork g s (T n) at first
  change advanceWork g s (T n) + advanceWork g a (iterBits 2 n) +
    advanceWork g b (iterBits 1 n) + advanceWork g c n ≤ 1000*(m+n*L n)
  by_cases positive : 0 < n
  · have one : 1 ≤ L n := Accounting.iter_pos 4 n
    have nL : n ≤ n*L n := by simpa using Nat.mul_le_mul_left n one
    have initialBound : (48*L n+36)*n ≤ 84*(n*L n) := by
      have scaled := Nat.mul_le_mul_right n (show 48*L n+36 ≤ 84*L n by omega)
      simpa only [Nat.mul_assoc,Nat.mul_comm (L n) n] using scaled
    have size (i : Nat) : iterBits i n ≤ 3*n := by have := Accounting.iter_le i n; omega
    have paidB := later_charge n m a.count (T n) (iterBits 2 n)
      (Accounting.iter_pos 3 n) aInfo.2 (le_refl _) (size 3)
    have paidC := later_charge n m b.count (iterBits 2 n) (iterBits 1 n)
      (Accounting.iter_pos 2 n) bInfo.2 (le_refl _) (size 2)
    have lastScale : bits n ≤ iterBits 1 n := by
      change bits n ≤ bits (n+2)
      exact UndirectedSSSP.LocalCosts.bits_mono (Nat.le_add_right n 2)
    have paidD := later_charge n m c.count (iterBits 1 n) n
      (Accounting.iter_pos 1 n) cInfo.2 lastScale (size 1)
    omega
  · have zero : n = 0 := by omega
    have za : a.count = 0 := by omega
    have zb : b.count = 0 := by have := bInfo.1; omega
    have zc : c.count = 0 := by have := cInfo.1; omega
    simp only [zero,Nat.mul_zero,Nat.add_zero] at first ⊢
    simp only [za,zb,zc,zero,Nat.mul_zero,Nat.add_zero] at second third last
    omega

/-- The output is the fixed original-ID Kruskal forest, and its measured
handled Prim budget uses the same four quotient steps as `four`. -/
theorem exact_with_cost (g : Graph n m W) (conn : Connected g) :
    (∀ i : Fin m, i ∈ (four g conn).kept ↔ g.edge i ∈ Kruskal.forest (TruncatedPrim.input g)) ∧
      fourWork g conn ≤ 1000*(m+n*L n) :=
  ⟨HandledPrimMST.exact_forest g conn,fourWork_le g conn⟩

end UndirectedSSSP.HandledPrimFourCost
