import NativeAssignedRegularPayments
import NativeMemoryFirstRoster
import NativeSoftBodyPlacementWords

/-! Compile the first adjustment from the actual old-copy catalogue.
Every live old logical base occurs once, in the source-certificate order.
Unused leaves of the original tree are preserved by the tree builder.
The root and the old rank in every emitted numeric row come from the
stored cursor directory. -/
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1800000
namespace UndirectedSSSP.NativeAssignedRegularForest
open scoped NNReal
open NativeCappedForest (ClockTree)
open NativeMemoryJobs (Forest)
open NativeMarkedFiberJobs (slots live location)
open NativeCopiedRows (Copy)
open NativeAssignedRegularRegistration (Key key baseCopy whereAt direction allowance directory)
open NativeSoftBodyEulerQueries (Index build query)
open NativeAssignedRegularWords (Entry)
open OrderedCuts (rank Location)
open AffordablePlacement (Container front)
open MarkTree (Site)

variable {n m k : Nat} {src : Fin n} {es : OriginalMarks.Original n m} {prep : OriginalMarks.Prepared es src k}
  (D : Forest n) (missing : Copy n (slots D.count D.names))
local notation "K" => Key (count:=D.count) D.names
local notation "loc" => whereAt D.names D.fallback missing
local notation "dir" => direction D.names missing
local notation "book" => directory D.names D.fallback missing

def decode (i : K) := Copy.decode missing i.val

def roster : List K :=
  let original := (List.finRange (8*n*slots D.count D.names)).filter fun i =>
    live D.count D.names (decode D missing i) && decide (key D.names (decode D missing i)=i)
  let source := fun i : K => D.sourceCopies (decode D missing i).role (decode D missing i).slot.val
  NativeCertificateCopies.roster source original D.preorder

theorem listed (a : Copy n (slots D.count D.names)) (on : live D.count D.names a=true) :
    key D.names a∈roster D missing := by
  unfold roster
  apply (NativeCertificateCopyRoster.perm _ _ _ (D.complete.nodup_iff.mpr (List.nodup_finRange _))
    (fun _ _ => D.complete.mem_iff.mpr (List.mem_finRange _))).mem_iff.mpr
  apply List.mem_filter.mpr
  refine ⟨List.mem_finRange _,?_⟩
  have twice : NativeOldRegistration.base (NativeOldRegistration.base a.role)=NativeOldRegistration.base a.role := by
    cases a with | mk addr z => cases addr with | mk v r => cases r <;> rfl
  simpa only [decode,key,Copy.decode_index,baseCopy,live,NativeMarkedFiberJobs.size,twice,decide_true,Bool.and_true] using on

def rootOf (i : K) : Nat := ((book).coordinates.get i).1

theorem root_eq (i : K) : rootOf D missing i=(loc i).tree :=
  congrArg Prod.fst ((book).exact i)

def buckets : Vector (List K) D.count :=
  BusinessIndex.bucketed (fun i : K => NativeLaneForest.rootKey D.count (rootOf D missing i)) (roster D missing)

theorem in_bucket (i : K) (root : Fin D.count) :
    i∈(buckets D missing).get root ↔ i∈roster D missing ∧ (loc i).tree=root.val := by
  rw [buckets,BusinessIndex.bucketed_at,List.mem_filter]
  simp only [decide_eq_true_eq,root_eq,NativeLaneForest.rootKey]
  by_cases ok : (loc i).tree<D.count
  · simp [ok,Fin.ext_iff]
  · simp only [dite_eq_right ok,reduceCtorEq,and_false,false_iff,not_and]
    intro _ eq
    exact ok (eq ▸ root.isLt)

def indices : Vector (Array Nat) D.count := Vector.ofFn (fun i : Fin D.count => NativeSoftBodyPlacementWords.ranks (D.trees i.val))

def oldRank (root : Fin D.count) (i : K) : Nat :=
  let offset := ((book).coordinates.get i).2
  let interval := query ((book).roots.get root) offset offset
  ((indices D).get root)[interval.enter]?.getD 0

theorem oldRank_eq (root : Fin D.count) (i : K) (same : (loc i).tree=root.val) :
    oldRank D missing root i=rank (loc i).site := by
  have read : (indices D).get root=NativeSoftBodyPlacementWords.ranks (D.trees root.val) := Vector.getElem_ofFn _
  simp only [oldRank,read,(book).exact,(book).roots_exact,NativeClockQueries.encode]
  rw [←same,NativeSoftBodyEulerQueries.query_exact,NativeVirtualRosters.lca_self]
  simpa only [NativeSoftBodyEulerWords.name,Nat.zero_add] using NativeSoftBodyPlacementWords.rankAt (loc i).site

def entry (root : Fin D.count) (i : K) (same : (loc i).tree=root.val) :
    Entry loc root.val := by
  let num := oldRank D missing root i
  have h : num=rank (loc i).site := oldRank_eq D missing root i same
  have bound : num<rank.lpack (D.trees root.val) :=
    h.trans_lt ((OrderedCuts.rank_lt (loc i).site).trans_eq (congrArg (fun j => rank.lpack (D.trees j)) same))
  exact ⟨i,⟨num,bound⟩,same,h⟩

def atRoot (root : Fin D.count) (i : K) : Option (Entry loc root.val) :=
  if h : rootOf D missing i=root.val then
    some (entry D missing root i ((root_eq D missing i).symm.trans h))
  else none

def localRows (root : Fin D.count) : List (Entry loc root.val) :=
  ((buckets D missing).get root).filterMap (atRoot D missing root)

theorem local_present (root : Fin D.count) (i : K) (mem : i∈roster D missing) (same : (loc i).tree=root.val) :
    ∃r∈localRows D missing root,r.key=i := by
  have num := (root_eq D missing i).trans same
  refine ⟨entry D missing root i same,List.mem_filterMap.mpr ⟨i,(in_bucket D missing i root).mpr ⟨mem,same⟩,?_⟩,rfl⟩
  simp only [atRoot,dite_eq_left num]

variable (g : HardeningPipeline.Geometry es prep) (ε : ℝ) (factor : ℝ≥0)
    (inside : D.fallback.tree<D.count) (ep : 0≤ε) (large : 1≤factor)
local notation "price" => allowance D.names missing (NativeRoles.table g) ε
local notation "scan" => NativeAssignedRegularHooks.compile D.names D.fallback missing g ε factor inside ep large
local notation "valid" => NativeAssignedRegularHooks.valid D.names D.fallback missing g ε factor inside ep large
local notation "pos" => NativeAssignedRegularPayments.nonnegative D.names missing g ε ep
local notation "place" => NativeAssignedRegularWords.position loc price dir scan valid pos

def frame (i : Nat) : NativeRegularExtremes.Frame (D.trees i) :=
  if within : i<D.count then NativeScopedPlacements.assemble _ ((localRows D missing ⟨i,within⟩).map place)
  else NativeScopedPlacements.assemble _ []

def physical (root : Fin D.count) :=
  NativeAssignedRegularWords.compile loc price dir scan valid pos ((book).roots.get root) ((book).roots_exact root)
    (localRows D missing root)

theorem physical_tree (root : Fin D.count) :
    (physical D missing g ε factor inside ep large root).tree=(frame D missing g ε factor inside ep large root.val).tree := by
  simp only [frame,dite_eq_left root.isLt]
  exact NativeAssignedRegularWords.tree ..

theorem physical_work (root : Fin D.count) :
    let out := physical D missing g ε factor inside ep large root
    out.visits+out.reads+out.nodes≤10*rank.lpack (D.trees root.val)+4*((buckets D missing).get root).length := by
  have charged := NativeAssignedRegularWords.work loc price dir scan valid pos ((book).roots.get root) ((book).roots_exact root)
    (localRows D missing root)
  exact charged.trans (Nat.add_le_add_left (Nat.mul_le_mul_left 4 (List.length_filterMap_le ..)) _)

end UndirectedSSSP.NativeAssignedRegularForest
