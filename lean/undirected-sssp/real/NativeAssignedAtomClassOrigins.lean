import NativeAssignedAtomReceipts
import NativeAssignedStableForks

/-! A normalized positive container of the actual selected atom clock
has precisely the physical row at its own address. Thus distinct
normalized containers cannot use the same row of this slot. -/
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1800000
namespace UndirectedSSSP.NativeAssignedAtomClassOrigins
open NativeMergeHierarchy (Tree)
open NativeGraftPositiveScale (Input Edge view)
open NativeAssignedAtomClassCatalogue (Entry rows path)
open NativeGraftContainerOrigins (address)
open NativePlateauHosts (promote)
open AffordablePlacement (Container)
variable {n : Nat}
local notation "Clock" => Tree n (Edge n) ℝ

private theorem mark {t : Input n} (T : Clock) (align : NativeScaleDivergence.Aligned (view t) T)
    (c : Container (T.erase (fun _=>false))) (positive : 0<c.height)
    (normal : promote c=c) (p : Option ℝ) (incoming : p≠some c.height) :
    ∃a∈rows t T p,a.unit=c.height ∧ path a.node=address c := by
  induction t generalizing T p with
  | leaf x => cases align;cases c;exact (lt_irrefl _ positive).elim
  | join l e r il ir =>
    by_cases pos : 0<e.height
    swap
    · rw [view,dite_eq_right pos] at align
      cases align
      cases c
      exact (lt_irrefl _ positive).elim
    rw [view,dite_eq_left pos] at align
    cases align with
    | @join _ _ L R edge u low high left right =>
      cases c with
      | here =>
        refine ⟨⟨.root,u⟩,?_,rfl,rfl⟩
        change p≠some u at incoming
        simp [rows,incoming]
      | left c =>
        obtain ⟨diff,child⟩ := NativeAssignedStableForks.left c normal
        obtain ⟨a,held,unit,atA⟩ := il L left c positive child (some u)
          (fun eq=>diff (Option.some.inj eq))
        refine ⟨a.before,List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem held)),unit,?_⟩
        exact congrArg (false :: ·) atA
      | right c =>
        obtain ⟨diff,child⟩ := NativeAssignedStableForks.right c normal
        obtain ⟨a,held,unit,atA⟩ := ir R right c positive child (some u)
          (fun eq=>diff (Option.some.inj eq))
        refine ⟨a.after,List.mem_append_right _ (List.mem_map_of_mem held),unit,?_⟩
        exact congrArg (true :: ·) atA

theorem named {t : Input n} (T : Clock) (align : NativeScaleDivergence.Aligned (view t) T)
    (c : Container (T.erase (fun _=>false))) (positive : 0<c.height) (normal : promote c=c) :
    ∃a∈rows t T none,a.unit=c.height ∧ path a.node=address c :=
  mark T align c positive normal none (by simp)

theorem path_injective (t : NativeCappedForest.ClockTree) : Function.Injective (address (t:=t)) := by
  induction t with
  | vertex b => intro c d _;cases c;cases d;rfl
  | join l w r il ir =>
    intro c d eq
    cases c <;> cases d <;> simp only [address,List.cons.injEq,reduceCtorEq,true_and,false_and] at eq <;>
      first | rfl | contradiction | exact congrArg Container.left (il eq) | exact congrArg Container.right (ir eq)

open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeShadowSeeds (seed back)
variable {m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s} {q : mask.Quotient}
  {limit : Nat} {p : NativeVariableCenters.Prepared q (seed q limit) (back q limit)}
  {idx : NativeAtomCapIndex.Compiled q limit} {ε : ℝ≥0} (b : NativeAtomBank.Bank q limit p idx ε)
local notation "K" => NativeGraftCombinedNames.Count q
local notation "A" => NativeAtomBank.Entry q limit p idx ε
local notation "CT" => Tree K (Edge K) ℝ
local notation "shape" => NativeGraftInnerSources.shape
variable (C : Nat) (cp : 0<C)
local notation "pool" => NativeInnerScaleSlots.pool b C cp

theorem selected (eps : 0<ε) (a : A) (T : CT) (read : NativeInnerScaleSlots.read b C cp a=some T)
    (c : Container (T.erase (fun _=>false))) (positive : 0<c.height) (normal : promote c=c) :
    ∃v∈NativeAssignedAtomReceipts.book b C cp,
      v.slot=(a,T) ∧ v.entry.unit=c.height ∧ path v.entry.node=address c := by
  obtain ⟨j,hj,eq⟩ := List.mem_iff_getElem.mp (NativeInnerScaleSlots.selected b C cp a T read)
  have fromPool : pool[j]?=some (a,T) := by simp [hj,eq]
  obtain ⟨row,atRow,unit,pos⟩ := named T (NativeInnerScaleSlots.aligned b C cp eps a T read) c positive normal
  exact ⟨NativeAssignedAtomReceipts.ticket (0+j) (a,T) row,
    NativeAssignedAtomReceipts.listed 0 j pool (a,T) fromPool row atRow,rfl,unit,pos⟩

theorem distinct {T : CT} {c d : Container (T.erase (fun _=>false))}
    {v : NativeAssignedAtomReceipts.Receipt q p idx ε}
    (left : path v.entry.node=address c) (right : path v.entry.node=address d) : c=d :=
  path_injective _ (left.symm.trans right)

end UndirectedSSSP.NativeAssignedAtomClassOrigins
