import NativeFiberGatePrices
import NativeMarkedFiberJobs

/-! Relocate an occupied old slot to the same original occurrence in
the positive callback forest. Both lookups use finite source-independent
integer indices, first inside the old leaf and then in the refined fiber.
The map works for several roles or repeat occurrences at one old leaf. -/

noncomputable section
set_option maxHeartbeats 1000000
namespace UndirectedSSSP.NativeFiberRelocation
open scoped NNReal
open MarkTree (Site)
open OrderedCuts (Location original)
open NativeRoles (Address)
open NativeOldRegistration (Fibers base)
open NativeOldFibers (Marks fiber)
open NativeFiberGatePrices (forest rate point)
open NativeCappedForest (ClockTree)
open NativeMarkedFiberJobs (Anchors)

variable {n m k : Nat} {s : Fin n} {es : OriginalMarks.Original n m} {p : OriginalMarks.Prepared es s k}
  (g : HardeningPipeline.Geometry es p) (ε : ℝ) (factor : ℝ≥0) {outer : Nat → ClockTree}
  (tags : Marks n outer) (ceiling : ℝ) (count : Nat) (fallback : Location outer)

abbrev extra := NativeOldFibers.extra count tags
abbrev old := NativeOldFibers.fibers count tags fallback _ (NativeOldFibers.capacity_bound count tags)

def anchors : Anchors n (forest g ε factor tags ceiling) :=
  fun r => NativeFiberRefinement.name (tags r) (rate g ε factor tags ceiling r)

abbrev tags' := NativeMarkedFiberJobs.marks (anchors g ε factor tags ceiling)
abbrev fallback' : Location (forest g ε factor tags ceiling) :=
  ⟨fallback.tree,MarkTree.root _⟩
abbrev extra' := NativeOldFibers.extra count (tags' g ε factor tags ceiling)
abbrev physical := NativeOldFibers.fibers count (tags' g ε factor tags ceiling) (fallback' g ε factor tags ceiling fallback) _
  (NativeOldFibers.capacity_bound count (tags' g ε factor tags ceiling))

private theorem read_slot {trees : Nat → ClockTree} (t : Marks n trees) (r : Nat) (default : Location trees) (cap : Nat)
    (bound : ∀ a,(fiber r t a).size≤cap+1) (a : Address n) (i : Fin (cap+1)) (live : i.val<(fiber r t a).size) :
    (NativeOldFibers.fibers r t default cap bound).location a i=(fiber r t a)[i.val] := by
  let xs := fiber r t a
  change i.val<xs.size at live
  change (if h : 0<xs.size then xs[min i.val (xs.size-1)]'(by omega) else default) = xs[i.val]
  simp only [dite_eq_left (show 0<xs.size by omega),Nat.min_eq_left (show i.val≤xs.size-1 by omega)]

private theorem slot_mem {trees : Nat → ClockTree} (t : Marks n trees) (r : Nat) (default : Location trees) (cap : Nat)
    (bound : ∀ a,(fiber r t a).size≤cap+1) (a : Address n) (i : Fin (cap+1)) (live : i.val<(fiber r t a).size) :
    (NativeOldFibers.fibers r t default cap bound).location a i ∈ (fiber r t a).toList := by
  rw [read_slot t r default cap bound a i live]
  exact List.mem_iff_getElem.mpr ⟨i.val,by simpa using live,rfl⟩

private def occurrence (tags : Marks n outer) (a : Address n) (loc : Location outer) :=
  (List.finRange (tags loc.tree loc.site).length).find? fun i => decide (base ((tags loc.tree loc.site).get i)=a)

private def candidates (a : Address n) : List (Fin (extra' g ε factor tags ceiling count+1)) :=
  (List.finRange (fiber count (tags' g ε factor tags ceiling) a).size).map fun j =>
    ⟨j.val,j.isLt.trans_le (NativeOldFibers.capacity_bound count (tags' g ε factor tags ceiling) a)⟩

private theorem candidate_iff (a : Address n) (i : Fin (extra' g ε factor tags ceiling count+1)) :
    i ∈ candidates g ε factor tags ceiling count a ↔ i.val < (fiber count (tags' g ε factor tags ceiling) a).size := by
  constructor
  · intro member
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp member
    exact j.isLt
  · intro bounded
    exact List.mem_map.mpr ⟨⟨i.val,bounded⟩,List.mem_finRange _,Fin.ext rfl⟩

private def lookup (a : Address n) (target : Location (forest g ε factor tags ceiling)) :=
  (candidates g ε factor tags ceiling count a).find? fun j =>
    decide (original ((physical g ε factor tags ceiling count fallback).location a j) = original target)

def relocate (a : Address n) (i : Fin (extra tags count+1)) : Fin (extra' g ε factor tags ceiling count+1) :=
  let loc := (old tags count fallback).location a i
  match occurrence tags a loc with
  | none => 0
  | some t => (lookup g ε factor tags ceiling count fallback a (point g ε factor tags ceiling loc.tree loc.site t)).getD 0

private theorem named (a : Address n) (i : Fin (extra tags count+1)) (active : i.val < (fiber count tags a).size) :
    let loc := (old tags count fallback).location a i
    loc.tree<count ∧ ∃ idx, occurrence tags a loc=some idx ∧ base ((tags loc.tree loc.site).get idx)=a := by
  intro loc
  have issued := slot_mem tags count fallback _ (NativeOldFibers.capacity_bound count tags) a i active
  obtain ⟨root,hRoot,site,role,mem,baseRole,eq⟩ := (NativeOldFibers.fiber_exact count tags a loc).mp issued
  rw [eq]
  refine ⟨hRoot,?_⟩
  obtain ⟨idx,hi,eqRole⟩ := List.mem_iff_getElem.mp mem
  let t : Fin (tags root site).length := ⟨idx,hi⟩
  have right : base ((tags root site).get t)=a := (congrArg base eqRole).trans baseRole
  cases found : occurrence tags a ⟨root,site⟩ with
  | none => exact False.elim ((List.find?_eq_none.mp found t (List.mem_finRange t)) (decide_eq_true right))
  | some j => exact ⟨j,rfl,of_decide_eq_true (List.find?_some (p := fun k : Fin (tags root site).length => decide (base ((tags root site).get k)=a)) found)⟩

private theorem held {a : Address n} (loc : Location outer) (bound : loc.tree<count)
    (i : Fin (tags loc.tree loc.site).length) (basis : base ((tags loc.tree loc.site).get i)=a) :
    let want := point g ε factor tags ceiling loc.tree loc.site i
    ∃ j, lookup g ε factor tags ceiling count fallback a want=some j ∧
      j.val < (fiber count (tags' g ε factor tags ceiling) a).size ∧
      (physical g ε factor tags ceiling count fallback).location a j=want := by
  intro want
  let newTags := tags' g ε factor tags ceiling
  have supplies : want ∈ (fiber count newTags a).toList := by
    apply (NativeOldFibers.fiber_exact count newTags a want).mpr
    refine ⟨loc.tree,bound,want.site,(tags loc.tree loc.site).get i,?_,basis,rfl⟩
    change _ ∈ (NativeFiberRefinement.name (tags loc.tree) (rate g ε factor tags ceiling loc.tree)
      (NativeFiberRefinement.address (tags loc.tree) (rate g ε factor tags ceiling loc.tree) loc.site i)).toList
    simp only [NativeFiberRefinement.name_address,Option.toList_some,List.mem_singleton]
  obtain ⟨k,hk,eq⟩ := List.mem_iff_getElem.mp supplies
  have fits : k < (fiber count newTags a).size := by simpa using hk
  let j : Fin (extra' g ε factor tags ceiling count+1) := ⟨k,fits.trans_le (NativeOldFibers.capacity_bound count newTags a)⟩
  have inList := (candidate_iff g ε factor tags ceiling count a j).mpr fits
  have slot : (physical g ε factor tags ceiling count fallback).location a j = want :=
    (read_slot newTags count _ _ (NativeOldFibers.capacity_bound count newTags) a j fits).trans eq
  cases found : lookup g ε factor tags ceiling count fallback a want with
  | none => exact False.elim ((List.find?_eq_none.mp found j inList) (decide_eq_true (congrArg original slot)))
  | some chosen =>
    refine ⟨chosen,rfl,(candidate_iff g ε factor tags ceiling count a chosen).mp (List.mem_of_find?_eq_some found),?_⟩
    exact NativeMarkedFiberJobs.key_inj _ (of_decide_eq_true (List.find?_some (p := fun k => decide (original ((physical g ε factor tags ceiling count fallback).location a k)=original want)) found))

/-- The same old root and occurrence survive in the actual new fiber.
The result applies to a raw ticket's base as well as an active handle. -/
theorem exact_slot (a : Address n) (i : Fin (extra tags count+1)) (active : i.val < (fiber count tags a).size) :
    let oldLoc := (old tags count fallback).location a i
    let j := relocate g ε factor tags ceiling count fallback a i
    j.val < (fiber count (tags' g ε factor tags ceiling) a).size ∧
      ∃ t : Fin (tags oldLoc.tree oldLoc.site).length, base ((tags oldLoc.tree oldLoc.site).get t)=a ∧
        (physical g ε factor tags ceiling count fallback).location a j=point g ε factor tags ceiling oldLoc.tree oldLoc.site t := by
  intro oldLoc j
  obtain ⟨inRange,t,occ,same⟩ := named tags count fallback a i active
  obtain ⟨k,whereAt,enabled,pos⟩ := held g ε factor tags ceiling count fallback oldLoc inRange t same
  have chosen : j=k := by
    change relocate g ε factor tags ceiling count fallback a i=k
    unfold relocate
    simp only [occ]
    exact congrArg (fun x : Option (Fin (extra' g ε factor tags ceiling count+1)) => x.getD 0) whereAt
  exact ⟨chosen ▸ enabled,t,same,chosen ▸ pos⟩

end UndirectedSSSP.NativeFiberRelocation
