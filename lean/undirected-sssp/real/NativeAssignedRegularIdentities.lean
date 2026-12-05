import NativeAssignedRegularForest
import NativeAssignedRegularOrdinals

/-! The actual root-local numeric rows have distinct old leaf ranks.
A marked physical leaf exports one base address and one occurrence
ordinal. Erasing the typed motion gives precisely the scatter row used
by the physical rank directory. -/
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1200000
namespace UndirectedSSSP.NativeAssignedRegularIdentities
open NativeCappedForest (ClockTree)
open NativeMemoryJobs (Forest)
open NativeMarkedFiberJobs (slots live location)
open NativeCopiedRows (Copy)
open NativeAssignedRegularRegistration (key baseCopy Key whereAt)
open NativeAssignedRegularForest (decode roster buckets localRows atRoot)
open NativeAssignedRegularWords (Entry position row)
open NativeAssignedRegularScan (State Valid)
open NativeRegularExtremes (Side)
open NativePhysicalExtremes (Position)
open NativeScopedPlacements (anchor)
open NativeOldRegistration (base)
open NativeSoftBodyEulerQueries (Index build)
open OrderedCuts (rank Location original)
variable {n : Nat} (D : Forest n) (missing : Copy n (slots D.count D.names))
local notation "K" => Key (count:=D.count) D.names
local notation "loc" => whereAt D.names D.fallback missing

def canonical (i : K) : Bool := live D.count D.names (decode D missing i) && decide (key D.names (decode D missing i)=i)

theorem perm : (roster D missing).Perm ((List.finRange _).filter (canonical D missing)) :=
  NativeCertificateCopyRoster.perm _ _ _ (D.complete.nodup_iff.mpr (List.nodup_finRange _))
    (fun _ _ => D.complete.mem_iff.mpr (List.mem_finRange _))

theorem info {i : K} (used : i∈roster D missing) :
    live D.count D.names (decode D missing i)=true ∧ key D.names (decode D missing i)=i := by
  have keep := (List.mem_filter.mp ((perm D missing).mem_iff.mp used)).2
  simpa only [canonical,Bool.and_eq_true,decide_eq_true_eq] using keep

private theorem oneSlot (a : NativeRoles.Address n) (i j : Fin (slots D.count D.names))
    (left : live D.count D.names ⟨a,i⟩=true) (right : live D.count D.names ⟨a,j⟩=true)
    (same : original (location D.count D.names D.fallback ⟨a,i⟩)=original (location D.count D.names D.fallback ⟨a,j⟩)) : i=j := by
  rw [NativeMarkedFiberJobs.live_read D.names D.count D.fallback _ left,NativeMarkedFiberJobs.live_read D.names D.count D.fallback _ right] at same
  let xs := NativeOldFibers.fiber D.count (NativeMarkedFiberJobs.marks D.names) (base a)
  have different (x y : Nat) (lt : x<y) (hx : x<xs.size) (hy : y<xs.size) : original xs[x]≠original xs[y] :=
    (NativeMarkedFiberJobs.leaf_keys D.names D.count (base a)).rel_getElem_of_lt (by simpa using hx) (by simpa using hy) lt
  apply Fin.ext
  rcases lt_trichotomy i.val j.val with lt|eq|gt
  · exact (different _ _ lt (of_decide_eq_true left) (of_decide_eq_true right) same).elim
  · exact eq
  · exact (different _ _ gt (of_decide_eq_true right) (of_decide_eq_true left) same.symm).elim

theorem keys {i j : K} (hi : i∈roster D missing) (hj : j∈roster D missing)
    (same : original (loc i)=original (loc j)) : i=j := by
  obtain ⟨onI,ci⟩ := info D missing hi
  obtain ⟨onJ,cj⟩ := info D missing hj
  let a := decode D missing i
  let b := decode D missing j
  let L := location D.count D.names D.fallback
  have atA := (NativeMarkedFiberJobs.actual_mark D.names D.count D.fallback a onI).2
  have atB := (NativeMarkedFiberJobs.actual_mark D.names D.count D.fallback b onJ).2
  have eq : L a=L b := NativeMarkedFiberJobs.key_inj D.trees same
  change (D.names (L a).tree (L a).site).map base=some (base a.role) at atA
  rw [eq] at atA
  have roles := Option.some.inj (atA.symm.trans atB)
  have twice (x : NativeRoles.Address n) : base (base x)=base x := by cases x with | mk u v => cases v <;> rfl
  have old (x : Copy n (slots D.count D.names)) : L (baseCopy D.names x)=L x := by simp only [L,location,baseCopy,twice]
  have act (x : Copy n (slots D.count D.names)) : live D.count D.names (baseCopy D.names x)=live D.count D.names x := by
    simp only [live,baseCopy,NativeMarkedFiberJobs.size,twice]
  have separated (a b : Copy n (slots D.count D.names)) (aa : live D.count D.names a=true)
      (bb : live D.count D.names b=true) (roles : a.role=b.role) (eq : L a=L b) : a=b := by
    cases a with | mk x i =>
      cases b with | mk y j =>
        change x=y at roles
        subst y
        exact congrArg (Copy.mk x) (oneSlot D x i j aa bb (congrArg original eq))
  have ans := separated (baseCopy D.names a) (baseCopy D.names b) ((act a).trans onI) ((act b).trans onJ)
    roles ((old a).trans (eq.trans (old b).symm))
  exact ci.symm.trans ((congrArg Copy.index ans).trans cj)

theorem local_key (root : Fin D.count) (r : Entry loc root.val) (present : r∈localRows D missing root) : r.key∈roster D missing := by
  obtain ⟨k,kept,hit⟩ := List.mem_filterMap.mp present
  have yes := (NativeAssignedRegularForest.in_bucket D missing k root).mp kept
  have num := (NativeAssignedRegularForest.root_eq D missing k).trans yes.2
  simp only [atRoot,dite_eq_left num,Option.some.injEq] at hit
  exact hit ▸ yes.1

section Numeric
variable {d : Nat} {trees : Nat→ClockTree} (whereAt : Fin d→Location trees) (price : Fin d→ℝ) (side : Fin d→Side)
  (s : State d) (valid : Valid whereAt price s.words) (nn : ∀i,0≤price i)
local notation "place" => position whereAt price side s valid nn

private theorem castRank {i j : Nat} (eq : i=j) (p : Position (trees i)) :
    rank (anchor (eq ▸ p : Position (trees j)))=rank (anchor p) := by cases eq;rfl

theorem anchor_rank {root : Nat} (r : Entry whereAt root) : rank (anchor (place r))=rank (whereAt r.key).site := by
  rw [position,castRank,NativeAssignedRegularGeometry.anchored]

theorem numeric {root : Nat} (idx : Index) (index : idx=build (trees root)) (r : Entry whereAt root) :
    row whereAt price side s valid nn idx index r=NativeAssignedRegularOrdinals.reference (place r) := by
  apply Prod.ext
  · exact Fin.ext (r.rank_eq.trans (anchor_rank whereAt price side s valid nn r).symm)
  · exact Fin.ext (NativeAssignedRegularWords.read_exact whereAt price side s valid nn r idx index)

end Numeric
end UndirectedSSSP.NativeAssignedRegularIdentities
