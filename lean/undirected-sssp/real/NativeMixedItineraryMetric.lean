import NativeDiscoveryReanchor
import NativeCertificateRouter

/-! Prefix coordinates of an ordered itinerary of genuine adjacent
original-graph quotes. The numerical pair query reads two cells and
takes an absolute difference. Reconstructing its certified subwalk
belongs only to the proof component of the quote. -/
noncomputable section
namespace UndirectedSSSP.NativeMixedItineraryMetric
open scoped NNReal
open NativeClockGaps (Leg Anchors)
open NativeGapRelease (Children)
open NativeCertificateRouter (Quote)
open OriginalOutput (Graph)

structure Pass where
  cells : Array ℝ
  additions : Nat
  writes : Nat

def fill : List ℝ≥0→ℝ→Pass→Pass
  | [],now,s => ⟨s.cells.push now,s.additions,s.writes+1⟩
  | u::xs,now,s => fill xs (now+(u:ℝ)) ⟨s.cells.push now,s.additions+1,s.writes+1⟩

def sequence : List ℝ≥0→ℝ→List ℝ
  | [],now => [now]
  | u::xs,now => now::sequence xs (now+(u:ℝ))

private theorem length (xs : List ℝ≥0) (now : ℝ) : (sequence xs now).length=xs.length+1 := by
  induction xs generalizing now with
  | nil => rfl
  | cons u xs ih => simp [sequence,ih]

private theorem exact_ (xs : List ℝ≥0) (now : ℝ) (s : Pass) :
    (fill xs now s).cells.toList=s.cells.toList++sequence xs now ∧
    (fill xs now s).additions=s.additions+xs.length ∧ (fill xs now s).writes=s.writes+xs.length+1 := by
  induction xs generalizing now s with
  | nil => simp [fill,sequence]
  | cons u xs ih =>
    obtain ⟨cells,adds,writes⟩ := ih (now+(u:ℝ)) ⟨s.cells.push now,s.additions+1,s.writes+1⟩
    refine ⟨?_,adds.trans ?_,writes.trans ?_⟩
    · rw [fill,cells]
      simp [sequence]
    · simp [Nat.add_left_comm,Nat.add_comm]
    · simp [Nat.add_left_comm,Nat.add_comm]

private theorem successor (xs : List ℝ≥0) (now : ℝ) (i : Nat) (within : i<xs.length) :
    (sequence xs now)[i+1]'(by rw [length];omega)=(sequence xs now)[i]'(by rw [length];omega)+(xs[i]:ℝ) := by
  induction xs generalizing now i with
  | nil => simp at within
  | cons u xs ih =>
    cases i with
    | zero =>
      change (sequence xs (now+(u:ℝ)))[0]'(by rw [length];omega)=now+(u:ℝ)
      cases xs <;> rfl
    | succ i => exact ih _ i (Nat.lt_of_succ_lt_succ within)

variable {k : Nat}
def run (fees : Vector ℝ≥0 k) := fill fees.toList 0 ⟨Array.mkEmpty (k+1),0,0⟩

theorem work (fees : Vector ℝ≥0 k) : (run fees).additions=k ∧ (run fees).writes=k+1 := by
  have h := (exact_ fees.toList 0 ⟨Array.mkEmpty (k+1),0,0⟩).2
  simpa only [run,Vector.length_toList,Nat.zero_add] using h

private theorem cells (fees : Vector ℝ≥0 k) : (run fees).cells.toList=sequence fees.toList 0 := by
  simpa only [run,show (Array.mkEmpty (k+1) : Array ℝ).toList=[] from rfl,List.nil_append] using
    (exact_ fees.toList 0 ⟨Array.mkEmpty (k+1),0,0⟩).1

structure Table (fees : Vector ℝ≥0 k) where
  values : Vector ℝ (k+1)
  step : ∀i : Fin k,values.get i.succ=values.get i.castSucc+(fees.get i:ℝ)

def build (fees : Vector ℝ≥0 k) : Table fees := by
  let rows := (run fees).cells
  have size : rows.size=k+1 := by
    simpa only [Array.length_toList,length,Vector.length_toList] using congrArg List.length (cells fees)
  let values : Vector ℝ (k+1) := ⟨rows,size⟩
  refine ⟨values,?_⟩
  intro i
  have atIndex (j : Fin (k+1)) : values.get j=(sequence fees.toList 0)[j.val]'(by rw [length,Vector.length_toList];exact j.isLt) := by
    have paired := congrArg (fun xs : List ℝ => xs[j.val]?) (cells fees)
    change (run fees).cells[j.val]'(size.symm ▸ j.isLt) = _
    simpa only [Array.getElem?_toList,Array.getElem?_eq_getElem
      (show j.val<(run fees).cells.size from size.symm ▸ j.isLt), List.getElem?_eq_getElem
      (by rw [length,Vector.length_toList];exact j.isLt : j.val<(sequence fees.toList 0).length),
      Option.some.injEq] using paired
  rw [atIndex,atIndex]
  exact successor _ _ i.val (by simpa only [Vector.length_toList] using i.isLt)

variable {fees : Vector ℝ≥0 k}
def amount (cache : Table fees) (a b : Fin (k+1)) : ℝ≥0 :=
  ⟨|cache.values.get a-cache.values.get b|,abs_nonneg _⟩

theorem triangle (cache : Table fees) (a b c : Fin (k+1)) :
    amount cache a c≤amount cache a b+amount cache b c :=
  abs_sub_le (cache.values.get a) (cache.values.get b) (cache.values.get c)

theorem next (cache : Table fees) (i : Fin k) : amount cache i.castSucc i.succ=fees.get i := by
  apply NNReal.coe_injective
  change |cache.values.get i.castSucc-cache.values.get i.succ|=_
  rw [cache.step]
  simp only [sub_add_eq_sub_sub,sub_self,zero_sub,abs_neg,abs_of_nonneg (fees.get i).coe_nonneg]

variable {A V J : Type*} {G : Graph V ℝ≥0 J} {pts : Anchors A V} (names : Vector A (k+1))
    (edge : ∀i : Fin k,Quote G pts (names.get i.castSucc) (names.get i.succ))
    (cache : Table (Vector.ofFn (fun i => (edge i).amount)))

private theorem segment (a b : Fin (k+1)) (forward : a≤b) :
    ∃leg : Leg G pts (names.get a) (names.get b),leg.cost=cache.values.get b-cache.values.get a := by
  let packet : Children G pts k := ⟨names,Vector.replicate _ 0,by intro i;simp [Vector.get],fun i => (edge i).leg⟩
  have quoted (i : Fin k) : (packet.between i).cost=(-cache.values.get i.castSucc)-(-cache.values.get i.succ) := by
    have add := cache.step i
    rw [show (Vector.ofFn (fun i => (edge i).amount)).get i=(edge i).amount from Vector.getElem_ofFn i.isLt] at add
    change (edge i).leg.cost=_
    rw [(edge i).priced]
    linarith only [add]
  obtain ⟨leg,price⟩ := NativeDiscoveryReanchor.interval packet (fun i => -cache.values.get i) quoted a b forward
  exact ⟨leg,by linarith only [price]⟩

def quote (a b : Fin (k+1)) : Quote G pts (names.get a) (names.get b) where
  amount := amount cache a b
  realized := by
    rcases le_total a b with forward|backward
    · obtain ⟨leg,price⟩ := segment names edge cache a b forward
      have positive := NativeCertificateTrace.nonneg leg
      refine ⟨leg,?_⟩
      change leg.cost=|cache.values.get a-cache.values.get b|
      rw [abs_of_nonpos (by linarith only [price,positive])]
      linarith only [price]
    · obtain ⟨leg,price⟩ := segment names edge cache b a backward
      have positive := NativeCertificateTrace.nonneg leg
      refine ⟨leg.back,?_⟩
      change leg.cost=|cache.values.get a-cache.values.get b|
      rw [abs_of_nonneg (by linarith only [price,positive])]
      exact price

end UndirectedSSSP.NativeMixedItineraryMetric
