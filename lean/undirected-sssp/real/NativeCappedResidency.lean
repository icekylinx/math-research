import NativeCappedSpatial

/-! A single return from an actual child replaces its unique resident
memo or retires the child. Range registration changes only one bit.
These are the local steps needed when composing a running frontier. -/

noncomputable section
namespace UndirectedSSSP.NativeCappedResidency

open scoped NNReal
open NativeColdOrder (Acc Service hot Item)
open NativeColdPhysical (State)
open NativeCappedFinalRoster (Piece raw)
open NativeCappedSpatial (Coherent Processed Result EqualAt read projected MemoOK Untouched Done)
open NativeColdIntervals (Range)
open NativeCappedEffects (Band)
variable {A T M : Type} {zone : Range h} (bands : NativeColdBands.Children zone m)
variable (owns : Fin (m+1) → A → Prop) (ok : MemoOK A M m)

def Returned (i : Fin (m+1)) (s : State A T g h) (result : State A T g h × Option M) :=
  (∀j,j≠i → ∀a,owns j a → result.1.store.machine.finished a=s.store.machine.finished a) ∧
  match result.2 with
  | none => Done owns i result.1.store.machine.finished
  | some memo => ok i memo result.1.store.machine.finished

theorem hot_ (service : Service A T g h m M) (i : Fin (m+1)) (memo : M) (a : Acc A T g h m M)
    (marked : a.opened.get i=true) (return_ : Returned owns ok i a.state (service.visit i memo a.state)) :
    Processed bands owns ok (·=i) a (hot service i memo a) := by
  let out := service.visit i memo a.state
  have off := return_.1
  have final_ := return_.2
  change (match out.2 with | none => Done owns i out.1.store.machine.finished | some b => ok i b out.1.store.machine.finished) at final_
  cases choice : out.2 with
  | none =>
    simp only [choice] at final_
    refine ⟨[],?_,?_,?_⟩
    · simp [hot,show (service.visit i memo a.state).2=none from choice]
    · rintro j rfl;exact ⟨marked,final_⟩
    · intro j no;exact ⟨rfl,rfl,off j no⟩
  | some b =>
    simp only [choice] at final_
    refine ⟨[.hot i b],?_,?_,?_⟩
    · simp [hot,show (service.visit i memo a.state).2=some b from choice,raw]
    · rintro j rfl;simp only [NativeCappedSpatial.read,List.flatMap_cons,List.flatMap_nil,List.append_nil,projected]
      exact ⟨marked,final_⟩
    · intro j no
      exact ⟨by simp [NativeCappedSpatial.read,projected,no],rfl,off j no⟩

def Cold (i : Fin (m+1)) (a : Acc A T g h m M) :=
  a.opened.get i=false ∧ Untouched owns i a.state.store.machine.finished

theorem cold_trans {a b : Acc A T g h m M} (i : Fin (m+1)) (before : Cold owns i a) (same : EqualAt owns i a b) :
    Cold owns i b := ⟨same.1.trans before.1,fun x h => (same.2 x h).trans (before.2 x h)⟩

theorem changeStart {u : Fin (m+1) → Prop} {a b c : Acc A T g h m M} (saved : Processed bands owns ok u b c)
    (same : b.reverse=a.reverse) (outside : ∀i,¬u i → EqualAt owns i a b) : Processed bands owns ok u a c := by
  obtain ⟨xs,records,valid,out⟩ := saved
  refine ⟨xs,records.trans (congrArg _ same),valid,?_⟩
  intro i away
  have left := outside i away
  obtain ⟨nil,right⟩ := out i away
  exact ⟨nil,right.1.trans left.1,fun x h => (right.2 x h).trans (left.2 x h)⟩

theorem blocked {i j : Fin (m+1)} (ord : i.val≤j.val) {a b : Acc A T g h m M}
    (same : ∀k,EqualAt owns k a b) (old : ∀k,Band i j k → Cold owns k a)
    (stored : b.reverse=.cold (bands.span i j ord)::a.reverse) :
    Processed bands owns ok (Band i j) a b := by
  refine ⟨[.cold i j ord],by simpa [raw] using stored,?_,?_⟩
  · intro k inside
    have cold := cold_trans owns k (old k inside) (same k)
    have test : NativeCappedSpatial.read ([.cold i j ord] : List (Piece M m)) k=[none] := by
      change (if i.val≤k.val ∧ k.val≤j.val then [none] else [])++[]=[none]
      rw [ite_eq_left (show i.val≤k.val ∧ k.val≤j.val from inside)]
      rfl
    rw [test]
    exact cold
  · intro k h
    refine ⟨?_,same k⟩
    change (if i.val≤k.val ∧ k.val≤j.val then [none] else [])++[]=[]
    rw [ite_eq_right (show ¬(i.val≤k.val ∧ k.val≤j.val) from h)];rfl

end UndirectedSSSP.NativeCappedResidency
