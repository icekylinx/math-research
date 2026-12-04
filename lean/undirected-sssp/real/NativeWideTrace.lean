import NativeWideRows

/-! Project a literal selected dependency trace into the two-phase wide
planner, preserving its full sequence of typed demands and parallel IDs. -/
noncomputable section
namespace UndirectedSSSP.NativeWideTrace

open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeRoles (Address)
open NativeDemandWords (Request Trace Selected)
open NativeGroupedSolve (geometry)
open NativeRadialCompiler (parameters)
open NativeWideRows (Id entries mesh edges macroRow)
open NativeSelectedPaths (graph)
open OriginalOutput (IsDistance)

variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s} (q : mask.Quotient)
set_option quotPrecheck false
local notation "N" => q.addresses.size
local notation "P" => parameters N
local notation "G" => geometry q P
variable {dist : Fin q.addresses.size → ℝ≥0} {ε : ℝ}

def requests {u v w a} : Trace G dist ε (P).guard u v w a → List (Request q.numerical)
  | .nil _ => []
  | .snoc e _ earlier _ => requests earlier ++ [e]

private theorem slot {e : Request q.numerical} (generated : e.Generated (P).guard (NativeRoles.table G)) :
    ∃ i : Id q, (entries q).get i=e := by
  obtain ⟨k,valid,atIndex⟩ := List.mem_iff_getElem.mp ((NativeBaseForest.demands_exact G (P).guard e).mpr generated)
  exact ⟨⟨k,valid⟩,atIndex⟩

private theorem slice_congr {A : Type*} {f g : Nat → A} (s l : Nat)
    (same : ∀ i, s≤i → i<s+l → f i=g i) :
    (List.range l).map (fun j => f (s+j)) = (List.range l).map (fun j => g (s+j)) := by
  apply List.map_congr_left
  intro j bound
  exact same _ (by omega) (by have := List.mem_range.mp bound; omega)

private theorem slice_eq {m : Nat} (id : Nat → Fin m) (s l : Nat) :
    LocalWords.slice id s l = (List.range l).map (fun j => id (s+j)) := by
  induction l with
  | zero => rfl
  | succ l ih => simp [LocalWords.slice, List.range_succ,ih]

private theorem numbered {u z w a} (tr : Trace G dist ε (P).guard u z w a) (fallback : Id q) :
    ∃ (last : Nat) (v : Nat → Address N) (ids : Nat → Id q),
      v 0 = u ∧ v last = z ∧
      (∀ i<last, let e := (entries q).get (ids i)
        e.tail=v i ∧ e.head=v (i+1) ∧ Selected G dist (P).guard e) ∧
      (LocalWords.slice ids 0 last).map (entries q).get = requests q tr := by
  induction tr with
  | nil => exact ⟨0,fun _ => u,fun _ => fallback,rfl,rfl,by simp,rfl⟩
  | @snoc z w a e selected prior att ih =>
    obtain ⟨l,v,ids,source,destination,steps,all⟩ := ih
    obtain ⟨j,named⟩ := slot q selected.1
    let next (i : Nat) := if i≤l then v i else e.head
    let index (i : Nat) := if i<l then ids i else j
    refine ⟨l+1,next,index,by simpa [next] using source,by simp [next],?_,?_⟩
    · intro i within
      by_cases before : i<l
      · simpa [next,index,before,before.le,show i+1≤l by omega] using steps i before
      · obtain rfl : i=l := by omega
        simpa [next,index,named,destination] using (show e.tail=z ∧ e.head=e.head ∧
          Selected G dist (P).guard e from ⟨att,rfl,selected⟩)
    · have earlier : LocalWords.slice index 0 l = LocalWords.slice ids 0 l := by
        rw [slice_eq,slice_eq]
        apply slice_congr
        intro i _ before
        simp only [Nat.zero_add] at before
        exact ite_eq_left before
      simpa [LocalWords.slice,requests,earlier,index,named] using all

theorem lift {u v w a} (C : ℝ≥0) (metric : ∀ x, IsDistance (graph q.numerical) q.source x (dist x))
    (tr : Trace G dist ε (P).guard u v w a) :
    ∃ last ids, last.site = v.index ∧ LocalCopies.legal (mesh q C) last ∧
      LocalWords.Lift (edges q C) (mesh q C) (macroRow q) (LocalCopies.native u.index .inward) last ids ∧
      ids.map (entries q).get = requests q tr := by
  cases tr with
  | nil => exact ⟨_,[],rfl,LocalCopies.native_legal _ _ _,.nil,rfl⟩
  | snoc e selected prior att =>
    let tr := Trace.snoc e selected prior att
    obtain ⟨fallback,_⟩ := slot q selected.1
    obtain ⟨l,points,ids,source,destination,steps,all⟩ := numbered q tr fallback
    obtain ⟨last,finish,live,path⟩ := NativeWideRows.emitted q C dist metric points ids l steps
    change last.site=(points (0+l)).index at finish
    simp only [Nat.zero_add,destination] at finish
    change LocalWords.Lift _ _ _ (LocalCopies.native (points 0).index .inward) _ _ at path
    rw [source] at path
    exact ⟨last,_,finish,live,path,all⟩

end UndirectedSSSP.NativeWideTrace
