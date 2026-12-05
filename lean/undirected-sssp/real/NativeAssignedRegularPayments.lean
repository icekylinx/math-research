import NativeAssignedRegularWords

/-! Both accepted hook occurrences and registered original operations
use the one combined assignment scan. The payment transfers to any
physical frame realizing its retained positions, including distinct roots. -/
noncomputable section
set_option quotPrecheck false
namespace UndirectedSSSP.NativeAssignedRegularPayments
open NativeCappedForest (ClockTree)
open NativeRegularExtremes (Frame Side)
open NativeAssignedRegularRows (Directory Input)
open NativeAssignedRegularPlacement (motion localMotion)
open NativeAssignedRegularScan (State Valid)
open NativePhysicalExtremes (site)
open OrderedCuts (Location Hierarchy)
open NativeOldRegistration (test localTest_exact)
open MarkTree (Site)
variable {d count : Nat} {trees : Nat→ClockTree}
  (whereAt : Fin d→Location trees) (allowance : Fin d→ℝ) (direction : Fin d→Side)
  (s : State d) (valid : Valid whereAt allowance s.words) (positive : ∀i,0≤allowance i)
  (frames : ∀i,Frame (trees i))

def point (k : Fin d) : Location (NativeExtremeAnchors.trees' frames) :=
  ⟨(whereAt k).tree,site (frames (whereAt k).tree) (motion whereAt allowance direction s valid positive k).position⟩

theorem local_point (k : Fin d) (root : Nat) (x : Site (trees root)) (at_ : whereAt k=⟨root,x⟩) :
    point whereAt allowance direction s valid positive frames k=
      ⟨root,site (frames root) (localMotion whereAt allowance direction s valid positive k root x at_).position⟩ := by
  have transport (loc : Location trees) (root : Nat) (x : Site (trees root)) (at_ : loc=⟨root,x⟩)
      (c : AffordablePlacement.Container (trees loc.tree)) (h : c.Holds loc.site)
      (mode : Bool) :
      (⟨loc.tree,site (frames loc.tree) (NativePhysicalExtremes.extreme mode c loc.site h)⟩ : Location (NativeExtremeAnchors.trees' frames))=
      ⟨root,site (frames root) (NativePhysicalExtremes.extreme mode
        (NativeAssignedRegularPlacement.transport loc c root x at_) x (by cases at_;exact h))⟩ := by
    cases at_;rfl
  have fixed (loc : Location trees) (root : Nat) (x : Site (trees root)) (at_ : loc=⟨root,x⟩) :
      (⟨loc.tree,site (frames loc.tree) (NativePhysicalExtremes.fixed loc.site)⟩ : Location (NativeExtremeAnchors.trees' frames))=
      ⟨root,site (frames root) (NativePhysicalExtremes.fixed x)⟩ := by cases at_;rfl
  by_cases fr : direction k=.front
  · simp only [point,motion,localMotion,dite_eq_left fr]
    exact transport _ _ _ at_ _ _ true
  by_cases re : direction k=.rear
  · simp only [point,motion,localMotion,dite_eq_right fr,dite_eq_left re]
    exact transport _ _ _ at_ _ _ false
  · simp only [point,motion,localMotion,dite_eq_right fr,dite_eq_right re]
    exact fixed _ _ _ at_

variable (entries : Directory whereAt count) (rows : List (Input (count:=count) whereAt allowance direction))
local notation "requests" => NativeAssignedRegularRows.generated whereAt allowance direction entries rows
local notation "scan" => NativeAssignedRegularScan.run whereAt allowance requests
local notation "good" => NativeAssignedRegularScan.valid whereAt allowance requests
local notation "moved" => point whereAt allowance direction scan good positive frames

theorem paid (shape : ∀i : Fin count,Hierarchy (trees i.val)) (r : Input (count:=count) whereAt allowance direction) (used : r∈rows) :
    test r.work (moved r.tail) (moved r.head)=true := by
  by_cases same : (entries.coordinates.get r.tail).1=(entries.coordinates.get r.head).1
  · let pair := NativeAssignedRegularRows.localRow whereAt allowance direction entries r same
    have present (picked) (hit : NativeAssignedRegularRequests.issue whereAt allowance direction pair=some picked) :
        picked∈requests :=
      List.mem_filterMap.mpr ⟨r,used,by simpa only [NativeAssignedRegularRows.issue,dite_eq_left same] using hit⟩
    have ok := NativeAssignedRegularPlacement.paid whereAt allowance direction positive requests pair present
      (frames pair.root) (shape ⟨pair.root,r.root_bound⟩)
    rw [local_point whereAt allowance direction scan good positive frames r.tail pair.root pair.first pair.tail_at,
      local_point whereAt allowance direction scan good positive frames r.head pair.root pair.last pair.head_at]
    simp only [test,dite_true]
    exact (localTest_exact _ _ _).mpr ok
  · have apart : (whereAt r.tail).tree≠(whereAt r.head).tree := by simpa only [entries.exact,NativeClockQueries.encode] using same
    have before := NativeAssignedRegularRows.different whereAt allowance direction entries r same
    change test r.work ⟨_,_⟩ ⟨_,_⟩=true
    simp only [test,dite_eq_right apart]
    simpa only [test,dite_eq_right apart] using before

open scoped NNReal
open NativeMarkedFiberJobs (Anchors slots live location)
open NativeCopiedRows (Copy Registered)
open NativeAssignedRegularRegistration (key)
variable {n m k : Nat} {src : Fin n}
    {es : OriginalMarks.Original n m} {prepared : OriginalMarks.Prepared es src k}
    (A : Anchors n trees) (fallback : Location trees) (missing : Copy n (slots count A))
    (g : HardeningPipeline.Geometry es prepared) (ε : ℝ) (factor : ℝ≥0)
    (inside : fallback.tree<count) (ep : 0≤ε) (large : 1≤factor)
local notation "loc" => NativeAssignedRegularRegistration.whereAt A fallback missing
local notation "price" => NativeAssignedRegularRegistration.allowance A missing (NativeRoles.table g) ε
local notation "dir" => NativeAssignedRegularRegistration.direction A missing
local notation "allRows" => NativeAssignedRegularHooks.allInputs A fallback missing g ε factor inside ep large
local notation "scanned" => NativeAssignedRegularHooks.compile A fallback missing g ε factor inside ep large
local notation "checked" => NativeAssignedRegularHooks.valid A fallback missing g ε factor inside ep large

include ep in
theorem nonnegative (i : NativeAssignedRegularRegistration.Key (count:=count) A) : 0≤price i :=
  mul_nonneg ep (NNReal.coe_nonneg _)

def actual (a : Copy n (slots count A)) := point loc price dir scanned checked (nonnegative A missing g ε ep) frames (key A a)

theorem operation (shape : ∀i : Fin count,Hierarchy (trees i.val)) (row : Registered (HardeningPipeline.edges es) (slots count A))
    (issued : row∈NativeAssignedRegularRegistration.rows A fallback g ε factor) :
    test (NativeDelays.operation ε factor (NativeRoles.table g) row.op).work
      (actual frames A fallback missing g ε factor inside ep large row.tail)
      (actual frames A fallback missing g ε factor inside ep large row.head)=true := by
  let r := NativeAssignedRegularRegistration.operation A fallback missing g ε factor inside ep large row issued
  apply paid loc price dir (nonnegative A missing g ε ep) frames
    (NativeAssignedRegularRegistration.directory A fallback missing) allRows shape r
  exact List.mem_append_left _ (List.mem_map.mpr ⟨⟨row,issued⟩,List.mem_attach ..,rfl⟩)

theorem hook (shape : ∀i : Fin count,Hierarchy (trees i.val)) (wake : NativeRoles.Wake n)
    (generated : wake∈NativeRoles.wakes (NativeRoles.table g))
    (i j : Fin (slots count A)) (onX : live count A ⟨⟨wake.host,.hard⟩,i⟩=true)
    (onY : live count A ⟨⟨wake.guest,.late⟩,j⟩=true)
    (old : test (NativeDelays.hook ε (NativeRoles.table g) wake).barrier
      (location count A fallback ⟨⟨wake.host,.hard⟩,i⟩) (location count A fallback ⟨⟨wake.guest,.late⟩,j⟩)=true) :
    test (ε*wake.beta) (actual frames A fallback missing g ε factor inside ep large ⟨⟨wake.host,.hard⟩,i⟩)
      (actual frames A fallback missing g ε factor inside ep large ⟨⟨wake.guest,.late⟩,j⟩)=true := by
  let r := NativeAssignedRegularHooks.make A fallback missing g ε ep wake generated i j onX old
  apply paid loc price dir (nonnegative A missing g ε ep) frames
    (NativeAssignedRegularRegistration.directory A fallback missing) allRows shape r
  exact List.mem_append_right _ (NativeAssignedRegularHooks.accepted A fallback missing g ε ep wake generated i j onX onY old)

end UndirectedSSSP.NativeAssignedRegularPayments
