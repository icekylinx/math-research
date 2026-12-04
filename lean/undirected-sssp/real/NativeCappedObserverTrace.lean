import NativeCappedObserverAgenda

/-! Trace accessors for an indexed root pass. A seed or a genuine
forward scalar write opens its target, with the source and destination
books ordered by the same pass. -/
namespace UndirectedSSSP.NativeCappedObserverTrace
open ClosedPhysicalRoot (Book)
open NativeCappedRootAgenda (Trace Spec)
open GraphActivation (RootOrigin Extension)
variable {A T P J E : Type} {spec : Spec A T P J E r} {seeds : List Nat}
variable {js : List J} {start last : Book A T} {log : List E}
variable (tr : Trace spec seeds js start log last)
variable (origin : ∀e,RootOrigin (spec.root (spec.declared e)).val (spec.before e) (spec.after_ e))

include tr origin in
theorem extends_ : Extension start last ∧ ∀o∈last.offers,o∈start.offers ∨ ∃e∈log,o.sourceRoot=(spec.root (spec.declared e)).val := by
  induction tr with
  | nil => exact ⟨.refl _,fun _ old => .inl old⟩
  | skip _ _ _ ih => exact ih
  | step e _ ih =>
    have now := origin e
    refine ⟨now.1.trans ih.1,?_⟩
    intro o member
    rcases ih.2 o member with early|⟨later,seen,id⟩
    · rcases now.2 o early with before|from_
      · exact .inl before
      · exact .inr ⟨e,List.mem_cons_self,from_⟩
    · exact .inr ⟨later,List.mem_cons_of_mem _ seen,id⟩

include tr in
theorem sublist : (log.map spec.declared).Sublist js := by
  induction tr with
  | nil => exact .slnil
  | skip j _ _ ih => exact ih.cons j
  | step e _ ih => exact ih.cons_cons _

include tr origin in
theorem contains (e : E) (entered : e∈log) : Extension start (spec.before e) ∧ Extension (spec.after_ e) last := by
  induction tr with
  | nil => contradiction
  | skip _ _ _ ih => exact ih entered
  | step head next ih =>
    rcases List.mem_cons.mp entered with rfl|tail
    · exact ⟨.refl _,(extends_ next origin).1⟩
    · obtain ⟨early,late⟩ := ih tail
      exact ⟨(origin head).1.trans early,late⟩

include tr origin in
theorem active (sorted : js.Pairwise (fun a b => spec.root a<spec.root b)) (j : J) (member : j∈js)
    (enabled : GraphForest.rootEnabled seeds last (spec.root j).val=true) : ∃e∈log,spec.declared e=j := by
  induction tr with
  | nil => contradiction
  | skip head cold next ih =>
    rcases List.mem_cons.mp member with rfl|tail
    · exfalso
      apply Bool.false_ne_true
      refine cold.symm.trans ?_
      apply (GraphActivation.enabled_iff ..).mpr
      rcases (GraphActivation.enabled_iff ..).mp enabled with seed|⟨o,offer,dest,from_⟩
      · exact .inl seed
      · rcases (extends_ next origin).2 o offer with early|⟨e,found,id⟩
        · exact .inr ⟨o,early,dest,from_⟩
        · have listed := (sublist next).subset (List.mem_map_of_mem (f:=spec.declared) found)
          have high : (spec.root j).val<(spec.root (spec.declared e)).val := (List.pairwise_cons.mp sorted).1 _ listed
          omega
    · exact ih sorted.tail tail enabled
  | step e next ih =>
    rcases List.mem_cons.mp member with rfl|tail
    · exact ⟨e,List.mem_cons_self,rfl⟩
    · obtain ⟨x,inside,placed⟩ := ih sorted.tail tail enabled
      exact ⟨x,List.mem_cons_of_mem _ inside,placed⟩

end UndirectedSSSP.NativeCappedObserverTrace
