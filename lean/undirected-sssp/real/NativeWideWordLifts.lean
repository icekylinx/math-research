import NativeNumberedLifts
import NativeWideTrace

/-! The top-level inward/outward planner and the capped old-forest
placements lift each original semantic word on the positive quotient.
The trace and its interpreted word share the exact numbered demand list. -/

noncomputable section

namespace UndirectedSSSP.NativeWideWordLifts

open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeRoles (Address)
open NativeDemandWords (Request Selected Trace)
open NativeOldRegistration (Fibers Rows Demand)
open NativeGroupedSolve (geometry)
open NativeRadialCompiler (parameters)
open NativeSelectedPaths (graph)
open OriginalOutput (IsDistance)
open NativeWideRows (Id entries mesh edges macroRow)
open NativeNumberedLifts (Spells Placement)
open NativeCappedForest (ClockTree)

variable {n m c : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s} (q : mask.Quotient)
set_option quotPrecheck false
local notation "N" => q.addresses.size
local notation "P" => parameters N
local notation "G" => geometry q P
local notation "cache" => NativeRoles.table G

def label (i : Id q) (x y : Fin (8*N)) (e : Request q.numerical) : Prop :=
  (entries q).get i=e ∧ x=e.tail.index ∧ y=e.head.index

private theorem incident (C : ℝ≥0) (i : Id q) {e : Request q.numerical} (atIndex : (entries q).get i=e) :
    LocalArms.Uses (edges q C) e.tail.index i e.head.index := by
  refine ⟨_,rfl,rfl,.inl ⟨?_,?_⟩⟩ <;> rw [show (edges q C).get i=_ from Vector.getElem_map _ i.isLt]
  · exact congrArg (fun row : Request q.numerical => row.tail.index) atIndex
  · exact congrArg (fun row : Request q.numerical => row.head.index) atIndex

/-- Each selection of a demand witnessing `Rows` survives the projection.
The conclusion holds for every array of indices reported by the physical
lift whose lookup gives that selected list. -/
theorem reify {trees : Nat → ClockTree} (F : Fibers N c trees) (C : ℝ≥0) (ε : ℝ)
    (dist : Fin N → ℝ≥0) (active : Request q.numerical → Prop)
    (chosen : ∀ e, active e → Selected G dist (P).guard e)
    {src dst : Address N} (word : Addresses.Word (Rows F ε (P).guard cache active) src dst) :
    ∃ (w a : ℝ≥0) (tr : Trace G dist ε (P).guard src dst w a), ∀ ids : List (Id q), ids.map (entries q).get=NativeWideTrace.requests q tr →
      Spells F ε (P).guard cache active (edges q C) (label q) src.index src ids.reverse dst.index word := by
  induction word with
  | nil =>
    refine ⟨0,0,.nil _,?_⟩
    intro ids all
    have eq : ids = [] := by simpa only [NativeWideTrace.requests,List.map_eq_nil_iff] using all
    subst ids
    exact .nil
  | snoc previous _ existsRow tail ih =>
    obtain ⟨e,activeE,rfl⟩ := existsRow
    obtain ⟨w,a,tr,old⟩ := ih
    refine ⟨_,_,.snoc e (chosen _ activeE) tr tail,?_⟩
    intro ids all
    change ids.map (entries q).get = NativeWideTrace.requests q tr ++ [e] at all
    cases eq : ids.reverse with
    | nil =>
      have empty : ids=[] := by simpa using congrArg List.reverse eq
      subst ids
      simp at all
    | cons i rest =>
      have shape : ids=rest.reverse++[i] := by simpa using congrArg List.reverse eq
      rw [shape,List.map_append,List.map_singleton] at all
      obtain ⟨first,last⟩ := List.append_inj' all rfl
      have exactId := List.singleton_inj.1 last
      have prior := old rest.reverse first
      simp only [List.reverse_reverse] at prior
      have inc := incident q C i exactId
      have addr := congrArg Address.index tail
      have atStart : LocalArms.Uses (edges q C) _ i e.head.index := addr ▸ inc
      have nm : label q i _ e.head.index e := ⟨exactId,addr.symm,rfl⟩
      exact .snoc prior i e atStart nm activeE tail

/-- No word-lift premise is required. The only placement tests concern
individual physical arcs in the fixed, source-independent wide mesh. -/
theorem bounded (upper : Nat → ClockTree) (inside : (r : Nat) → MarkTree.Site (upper r) → ClockTree)
    (ceiling : (r : Nat) → MarkTree.Site (upper r) → ℝ)
    (F : Fibers N c (NativeCappedForest.family upper inside ceiling)) (C : ℝ≥0) (ε : ℝ) (dist : Fin N → ℝ≥0)
    (metric : ∀ v, IsDistance (graph q.numerical) q.source v (dist v))
    (active : Request q.numerical → Prop) (chosen : ∀ e, active e → Selected G dist (P).guard e)
    (place : Placement upper inside ceiling F ε (P).guard cache (edges q C) (label q) (mesh q C) (macroRow q))
    (shape : ∀ r x, OrderedCuts.Hierarchy (inside r x))
    {src dst : Address N} (word : Addresses.Word (Rows F ε (P).guard cache active) src dst) :
    ∃ i≤NativeOldRegistration.capacity F src dst, Addresses.Lift 0 word i := by
  obtain ⟨_,_,tr,spells⟩ := reify q F C ε dist active chosen word
  obtain ⟨last,ids,_,_,lift,faithful⟩ := NativeWideTrace.lift q C metric tr
  have bounded := NativeNumberedLifts.capped ε (P).guard cache active (edges q C) (label q)
    upper inside ceiling F place shape lift (spells ids faithful)
  exact NativeDemandWords.source_cap G dist ε (P).guard F (NativeGroupedSolve.positive q) chosen word bounded.2

end UndirectedSSSP.NativeWideWordLifts
