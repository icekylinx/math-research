import NativeRetimeMixedService

/-! A normalized job reads one installed consecutive fare across every
run of empty physical cells. The repeated carried name pays zero in
the actual prefix table. This identifies the line-metric calendar bill
with the original adjacent purchases, including sparse padded banks. -/
noncomputable section
set_option quotPrecheck false
namespace UndirectedSSSP.NativeMixedGapRead
open scoped NNReal
open NativeClockGaps (Anchors)
open NativeCertificateRouter (Quote)
open NativeRetimeMixedService (stops carry sheet pos reader adjacent)
open OriginalOutput (Graph)
variable {A V J : Type*} {G : Graph V ℝ≥0 J} {pts : Anchors A V}

private theorem stepCarry (a : A) (xs : List (Option A)) (n : Nat) (before : Option A)
    (input : xs[n]?=some before) :
    ∃previous,(a::carry a xs)[n]?=some previous ∧
      (a::carry a xs)[n+1]?=some (before.getD previous) := by
  induction xs generalizing a n with
  | nil => simp at input
  | cons x xs ih =>
    cases n with
    | zero => obtain rfl := Option.some.inj input;exact ⟨a,rfl,rfl⟩
    | succ n => exact ih (x.getD a) n input

theorem step (fallback : A) (xs : List (Option A)) (i : Fin xs.length) :
    (stops fallback xs).get i.succ=(xs.get i).getD ((stops fallback xs).get i.castSucc) := by
  let first := (xs.findSome? id).getD fallback
  obtain ⟨prev,old,now⟩ := stepCarry first xs i.val (xs.get i) (List.getElem?_eq_getElem i.isLt)
  have value (k : Fin (xs.length+1)) (x : A) (hit : (first::carry first xs)[k.val]?=some x) :
      (stops fallback xs).get k=x := by
    have bound : k.val<(first::carry first xs).length := (List.getElem?_eq_some_iff.mp hit).1
    exact Option.some.inj ((List.getElem?_eq_getElem bound).symm.trans hit)
  rw [value i.succ _ now,value i.castSucc _ old]

variable (fallback : A) (xs : List (Option A)) (road : ∀a b,Quote G pts a b)
local notation "N" => stops fallback xs
local notation "S" => sheet fallback xs road

private theorem tick (i : Fin xs.length) :
    (S).times.get i.succ=(S).times.get i.castSucc+((road ((N).get i.castSucc) ((N).get i.succ)).amount:ℝ) := by
  let prices := Vector.ofFn (fun j : Fin xs.length => (road ((N).get j.castSucc) ((N).get j.succ)).amount)
  have eq := (NativeMixedItineraryMetric.build prices).step i
  exact eq.trans (congrArg (fun x : ℝ≥0 => (NativeMixedItineraryMetric.build prices).values.get i.castSucc+(x:ℝ))
    (Vector.getElem_ofFn i.isLt))

def Gap (xs : List (Option A)) (i j : Fin xs.length) :=
  i<j ∧ ∀u : Fin xs.length,i<u → u<j → xs.get u=none

theorem amount {a b : A} (i j : Fin xs.length) (hi : xs.get i=some a) (hj : xs.get j=some b)
    (empty : Gap xs i j) (zero : (road a a).amount=0) :
    |(S).times.get i.succ-(S).times.get j.succ|=(road a b).amount := by
  have atI : (N).get i.succ=a := by rw [step,hi];rfl
  have atJ : (N).get j.succ=b := by rw [step,hj];rfl
  have unchanged (d : Nat) (within : i.val+1+d≤j.val) :
      let k : Fin (xs.length+1) := ⟨i.val+1+d,by omega⟩
      (N).get k=a ∧ (S).times.get k=(S).times.get i.succ := by
    induction d with
    | zero => exact ⟨atI,rfl⟩
    | succ d ih =>
      let k : Fin xs.length := ⟨i.val+1+d,by omega⟩
      obtain ⟨name,seen⟩ := ih (by omega)
      have blank := empty.2 k (by change i.val<i.val+1+d;omega) (by change i.val+1+d<j.val;omega)
      have old : (N).get k.castSucc=a := name
      have next : (N).get k.succ=a := by rw [step,blank];exact old
      refine ⟨next,?_⟩
      change (S).times.get k.succ=_
      rw [tick,old,next,zero,NNReal.coe_zero,add_zero]
      exact seen
  have diff : i.val+1+(j.val-(i.val+1))=j.val := by have prior := empty.1;change i.val<j.val at prior;omega
  let k : Fin (xs.length+1) := ⟨i.val+1+(j.val-(i.val+1)),by omega⟩
  have eq : k=j.castSucc := Fin.ext diff
  obtain ⟨name,prior⟩ := unchanged (j.val-(i.val+1)) diff.le
  change (N).get k=a at name
  change (S).times.get k=(S).times.get i.succ at prior
  rw [eq] at name prior
  rw [tick fallback xs road j,name,atJ,prior]
  simp only [sub_add_eq_sub_sub,sub_self,zero_sub,abs_neg,abs_of_nonneg (NNReal.coe_nonneg _)]

end UndirectedSSSP.NativeMixedGapRead
