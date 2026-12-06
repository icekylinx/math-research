import NativeAssignedFlatEulerTags

/-! Even before assuming a normalized input hierarchy, a selected word
names a true binary ancestor at the original LCA's denomination. This
local receipt lets the generic regular-row interface carry the new
numeric word without adding hierarchy arguments to all its callers. -/
noncomputable section
namespace UndirectedSSSP.NativeAssignedFlatReceipts
open NativeCappedForest (ClockTree)
open NativeSoftBodyEulerWords (Word name owner)
open NativeAssignedFlatEulerTags (select inheritWord)
open NativeClockLCA (size)
open AffordablePlacement (Container front rear span)
open BarrierOrder (unit)
variable {t : ClockTree}

private def Receipt (c : Container t) (b e : Nat) (roof : Option Word) (w : Word) : Prop :=
  (∃d : Container t,w=name b e d ∧ c.Nested d ∧ d.height=c.height) ∨
    (roof=some w ∧ w.unit=c.height)

private theorem head (c : Container t) (b e : Nat) (roof : Option Word)
    (fee : (name b e (.here : Container t)).unit=c.height) :
    Receipt c b e roof (inheritWord roof (name b e (.here : Container t))) := by
  have inside : c.Nested .here := by cases c <;> trivial
  cases roof with
  | none => exact .inl ⟨.here,rfl,inside,fee⟩
  | some p =>
    by_cases same : p.unit=(name b e (.here : Container t)).unit
    · simp only [inheritWord,if_pos same]
      exact .inr ⟨rfl,same.trans fee⟩
    · simp only [inheritWord,if_neg same]
      exact .inl ⟨.here,rfl,inside,fee⟩

private theorem movedLeft {l r : ClockTree} {w : ℝ} (b e : Nat) (c : Container l) :
    name b e (Container.left (r:=r) (w:=w) c)=name (b+1) (e+1) c := by
  simp [name,front,rear,owner,Container.height,Nat.add_assoc,Nat.add_comm]

private theorem movedRight {l r : ClockTree} {w : ℝ} (b e : Nat) (c : Container r) :
    name b e (Container.right (l:=l) (w:=w) c)=name (b+span l+2) (e+size l+2) c := by
  simp [name,front,rear,owner,Container.height,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

private theorem valid (c : Container t) (b e : Nat) (roof : Option Word) :
    Receipt c b e roof (select c b e roof) := by
  induction c generalizing b e roof with
  | here => exact head .here b e roof rfl
  | @left l w r c ih =>
    let parent := name b e (.here : Container (.join l w r))
    let top := inheritWord roof parent
    let paid := select c (b+1) (e+1) (some top)
    change Receipt (Container.left c) b e roof paid
    rcases ih (b+1) (e+1) (some top) with ⟨d,named,nested,fare⟩|⟨same,fare⟩
    · exact .inl ⟨.left d,named.trans (movedLeft b e d).symm,nested,fare⟩
    · have eq : top=paid := Option.some.inj same
      have cost : parent.unit=c.height :=
        ((NativeAssignedFlatEulerTags.price roof parent).symm.trans (congrArg Word.unit eq)).trans fare
      rw [←eq]
      exact head (.left c) b e roof cost
  | @right l w r c ih =>
    let parent := name b e (.here : Container (.join l w r))
    let top := inheritWord roof parent
    let paid := select c (b+span l+2) (e+size l+2) (some top)
    change Receipt (Container.right c) b e roof paid
    rcases ih (b+span l+2) (e+size l+2) (some top) with ⟨d,named,nested,fare⟩|⟨same,fare⟩
    · exact .inl ⟨.right d,named.trans (movedRight b e d).symm,nested,fare⟩
    · have eq : top=paid := Option.some.inj same
      have cost : parent.unit=c.height :=
        ((NativeAssignedFlatEulerTags.price roof parent).symm.trans (congrArg Word.unit eq)).trans fare
      rw [←eq]
      exact head (.right c) b e roof cost

theorem located (c : Container t) : ∃d : Container t,
    select c 0 0 none=name 0 0 d ∧ c.Nested d ∧ d.height=c.height :=
  (valid c 0 0 none).resolve_right (by rintro ⟨impossible,_⟩;cases impossible)

open NativeCappedForest (ClockTree)
open NativeAssignedRegularScan (Request State step choose run empty)
open NativeSoftBodyEulerWords (Word name)
open NativeDonorBank (read_set)
open OrderedCuts (Location)
variable {d count : Nat} {trees : Nat→ClockTree}
  (whereAt : Fin d→Location trees) (allowance : Fin d→ℝ)

private theorem fromStep (s : State d) (r : Request whereAt allowance) (i : Fin d) (w : Word)
    (found : (step whereAt allowance s r).words.get i=some w) :
    s.words.get i=some w ∨ (r.id=i ∧ r.word=w) := by
  by_cases same : i=r.id
  · subst i
    cases old : s.words.get r.id with
    | none =>
      simp only [step,old,read_set,ite_true,Option.some.injEq] at found
      exact .inr ⟨rfl,found⟩
    | some prior =>
      simp only [step,old,read_set,ite_true,Option.some.injEq] at found
      by_cases newer : r.word.enter≤prior.enter
      · exact .inr ⟨rfl,by simpa only [choose,if_pos newer] using found⟩
      · have eq : prior=w := by simpa only [choose,if_neg newer] using found
        exact .inl (by first | exact congrArg some eq | exact old.trans (congrArg some eq))
  · cases old : s.words.get r.id <;>
      exact .inl (by simpa only [step,old,read_set,if_neg same] using found)

theorem fromRun (rows : List (Request whereAt allowance)) (i : Fin d) (w : Word)
    (found : (run whereAt allowance rows).words.get i=some w) :
    ∃r∈rows,r.id=i ∧ r.word=w := by
  have loop (xs : List (Request whereAt allowance)) (s : State d)
      (got : (xs.foldl (step whereAt allowance) s).words.get i=some w) :
      s.words.get i=some w ∨ ∃r∈xs,r.id=i ∧ r.word=w := by
    induction xs generalizing s with
    | nil => exact .inl got
    | cons a xs ih =>
      rcases ih (step whereAt allowance s a) got with here|⟨r,on,id,word⟩
      · rcases fromStep whereAt allowance s a i w here with old|picked
        · exact .inl old
        · exact .inr ⟨a,List.mem_cons_self,picked⟩
      · exact .inr ⟨r,List.mem_cons_of_mem _ on,id,word⟩
  apply (loop rows empty found).resolve_left
  intro h
  have vacant : (empty : State d).words.get i=none := Vector.getElem_replicate ..
  rw [vacant] at h
  cases h


end UndirectedSSSP.NativeAssignedFlatReceipts
