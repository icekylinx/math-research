import NativeAssignedRegularDirectory
import NativeBucketVolume
import NativeColdLeaves
import NativeMemoryTreeVolume

/-! Allocate the first-pass root bank once. The local compilers share the
old Euler indices, the source-rank arrays, the bucketed roster, and the
winning assigned-LCA words. Callback reads use their old integer address. -/
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1600000
namespace UndirectedSSSP.NativeAssignedRegularBank
open scoped NNReal
open NativeMemoryJobs (Forest)
open NativeCopiedRows (Copy)
open NativeMarkedFiberJobs (slots)
open NativeAssignedRegularRegistration (Key whereAt key allowance direction directory)
open NativeAssignedRegularForest (localRows roster rootOf oldRank entry atRoot)
open NativeAssignedRegularWords (Entry row position tick)
open NativeAssignedRegularDirectory (Root number)
open NativeSoftBodyEulerQueries (Index query leaf)
open NativeAssignedRegularBuild (Built)
open NativeCappedForest (ClockTree)
open OrderedCuts (rank original)
open NativePhysicalExtremes (site)

def leafArray (t : ClockTree) : Array (MarkTree.Site t) :=
  (NativeColdLeaves.emit t id []).toArray

theorem leaf_found {t : ClockTree} (x : MarkTree.Site t) : (leafArray t)[rank x]?=some x := by
  have bound : rank x<(NativeColdLeaves.listed t id).length := by rw [NativeColdLeaves.size];exact OrderedCuts.rank_lt _
  simp only [leafArray,NativeColdLeaves.emitted,List.append_nil,List.getElem?_toArray,List.getElem?_eq_getElem bound]
  exact congrArg some (NativeColdLeaves.reads t id x)

structure Page where
  output : Built
  starts : Array Nat
  ordinals : Array (Option Nat)
  leaves : Array (MarkTree.Site output.tree)
  leaf_exact : ∀x,leaves[rank x]?=some x

def page {t : ClockTree} (r : Root t) : Page :=
  ⟨r.output,r.starts,r.bank.slots.toArray,leafArray _,leaf_found⟩

def read (p : Page) (i phase : Nat) : Nat :=
  NativeSoftBodyFrameRanks.lookup p.starts phase ((p.ordinals[i]?.join).getD 0)

theorem read_eq {t : ClockTree} (r : Root t) (addr : NativeAssignedRegularBuild.Input t) :
    read (page r) addr.1.val addr.2.val=number r addr := by
  simp only [read,page,Vector.getElem?_toArray,Vector.getElem?_eq_getElem addr.1.isLt,Option.join_some]
  rfl

variable {n m k : Nat} {src : Fin n} {es : OriginalMarks.Original n m} {prep : OriginalMarks.Prepared es src k}
  (D : Forest n) (missing : Copy n (slots D.count D.names))
  (g : HardeningPipeline.Geometry es prep) (ε : ℝ) (factor : ℝ≥0)
  (inside : D.fallback.tree<D.count) (ep : 0≤ε) (large : 1≤factor)
local notation "K" => Key (count:=D.count) D.names
local notation "loc" => whereAt D.names D.fallback missing
local notation "book" => directory D.names D.fallback missing
local notation "dir" => direction D.names missing
local notation "price" => allowance D.names missing (NativeRoles.table g) ε
local notation "scan" => NativeAssignedRegularHooks.compile D.names D.fallback missing g ε factor inside ep large
local notation "law" => NativeAssignedRegularHooks.valid D.names D.fallback missing g ε factor inside ep large
local notation "nn" => NativeAssignedRegularPayments.nonnegative D.names missing g ε ep
local notation "place" => position loc price dir scan law nn
local notation "frames" => NativeAssignedRegularForest.frame D missing g ε factor inside ep large
local notation "make" => NativeAssignedRegularDirectory.prepare D missing g ε factor inside ep large

def fromArrays (i : K) (root : Fin D.count) (coord : Nat×Nat) (idx : Index) (ranks : Array Nat)
    (coords : coord=(book).coordinates.get i) (index : idx=(book).roots.get root)
    (rankList : ranks=(NativeAssignedRegularForest.indices D).get root) : Option (Entry loc root.val) :=
  if hasRoot : coord.1=root.val then
    let num := ranks[(query idx coord.2 coord.2).enter]?.getD 0
    have home : (loc i).tree=root.val := (NativeAssignedRegularForest.root_eq D missing i).symm.trans
      ((congrArg Prod.fst coords).symm.trans hasRoot)
    have exactRank : num=rank (loc i).site := by
      dsimp only [num]
      rw [coords,index,rankList]
      exact NativeAssignedRegularForest.oldRank_eq D missing root i home
    some ⟨i,⟨num,exactRank.trans_lt ((OrderedCuts.rank_lt (loc i).site).trans_eq
      (congrArg (fun j => rank.lpack (D.trees j)) home))⟩,home,exactRank⟩
  else none

def cachedRoster (physical : NativeAssignedRegistrationBook.Book n (slots D.count D.names) D.count) : List K :=
  let decode := NativeAssignedRegularForest.decode D missing
  let original := (List.finRange (8*n*slots D.count D.names)).filter fun i =>
    physical.live (decode i) && decide (key D.names (decode i)=i)
  let copies := fun i : K => D.sourceCopies (decode i).role (decode i).slot.val
  NativeCertificateCopies.roster copies original D.preorder

theorem cachedRoster_eq :
    cachedRoster D missing (NativeAssignedRegistrationBook.build D.count D.names D.fallback)=roster D missing := by
  simp only [cachedRoster,roster,NativeAssignedRegistrationBook.live_exact]

def emitPages (old : NativeAssignedRegularRows.Directory loc D.count) (ranks : Vector (Array Nat) D.count)
    (assignments : NativeAssignedRegularScan.State (8*n*slots D.count D.names)) (source : List K)
    (dirEq : old=book) (rankEq : ranks=NativeAssignedRegularForest.indices D) (scanEq : assignments=scan) :
    Vector Page D.count :=
  let pointers := old.coordinates
  let groups := BusinessIndex.bucketed (fun i : K => NativeLaneForest.rootKey D.count (pointers.get i).1) source
  have valid : NativeAssignedRegularScan.Valid loc price assignments.words := by rw [scanEq];exact law
  Vector.ofFn fun root =>
    let idx := old.roots.get root
    let previous := ranks.get root
    let entries := (groups.get root).filterMap fun i =>
      fromArrays D missing i root (pointers.get i) idx previous
        (congrArg (fun previous => previous.coordinates.get i) dirEq)
        (congrArg (fun previous => previous.roots.get root) dirEq)
        (congrArg (fun tables => tables.get root) rankEq)
    let rows := entries.map (row loc price dir assignments valid nn idx (old.roots_exact root))
    page (NativeAssignedRegularDirectory.build (D.trees root.val) rows)

def pages : Vector Page D.count :=
  let physical := NativeAssignedRegistrationBook.build D.count D.names D.fallback
  let old := NativeAssignedRegularRegistration.directoryAt D.names D.fallback missing physical rfl
  let ranks := NativeAssignedRegularForest.indices D
  let issued := NativeAssignedRegularHooks.requestsAt D.names D.fallback missing g ε factor inside ep large physical rfl
  let assignments := NativeAssignedRegularScan.run loc price issued
  let source := cachedRoster D missing physical
  emitPages D missing g ε factor inside ep large old ranks assignments source rfl rfl rfl

theorem page_at (root : Fin D.count) : (pages D missing g ε factor inside ep large).get root=page (make root) := by
  dsimp only [pages]
  rw [cachedRoster_eq]
  exact Vector.getElem_ofFn _

def lookup {d c : Nat} (roots : Vector Page c) (indices : Vector Index c) (ranks : Vector (Array Nat) c)
    (coordinates : Vector (Nat×Nat) d) (directions : Fin d→NativeRegularExtremes.Side)
    (words : Vector (Option NativeSoftBodyEulerWords.Word) d) (i : Fin d) : Nat×Nat :=
  let saved := coordinates.get i
  if ok : saved.1<c then
    let root : Fin c := ⟨saved.1,ok⟩
    let idx := indices.get root
    let previous := (ranks.get root)[(query idx saved.2 saved.2).enter]?.getD 0
    let phase := tick (directions i) (leaf idx previous) (words.get i)
    (saved.1,read (roots.get root) previous phase)
  else (saved.1,0)

def coordinate := lookup (pages D missing g ε factor inside ep large) (book).roots (NativeAssignedRegularForest.indices D)
  (book).coordinates dir (scan).words

structure Bank (c d : Nat) where
  roots : Vector Page c
  addresses : Vector (Nat×Nat) d

/-- Retain the old coordinate/rank reader in the same closure as the first
physical addresses. Reading one native source uses existing tables. -/
structure Prepared (c d : Nat) where
  bank : Bank c d
  source : Fin d→Nat×Nat

def sourceAddress {c d : Nat} (coordinates : Vector (Nat×Nat) d) (indices : Vector Index c)
    (ranks : Vector (Array Nat) c) (i : Fin d) : Nat×Nat :=
  let z:=coordinates.get i
  (z.1,if ok : z.1<c then
    let j : Fin c:=⟨z.1,ok⟩
    let at_:=query (indices.get j) z.2 z.2
    ((ranks.get j)[at_.enter]?).getD 0
    else 0)

/-- The emitted pages and final coordinate lookup share the numerical
indices, live buckets, copied coordinates, source ranks, and winning scan. -/
def withOrigins : Prepared D.count (8*n*slots D.count D.names) :=
  let physical := NativeAssignedRegistrationBook.build D.count D.names D.fallback
  let old := NativeAssignedRegularRegistration.directoryAt D.names D.fallback missing physical rfl
  let ranks := NativeAssignedRegularForest.indices D
  let issued := NativeAssignedRegularHooks.requestsAt D.names D.fallback missing g ε factor inside ep large physical rfl
  let assignments := NativeAssignedRegularScan.run loc price issued
  let source := cachedRoster D missing physical
  let roots := emitPages D missing g ε factor inside ep large old ranks assignments source rfl rfl rfl
  ⟨⟨roots,Vector.ofFn (lookup roots old.roots ranks old.coordinates dir assignments.words)⟩,
    sourceAddress old.coordinates old.roots ranks⟩

def compile : Bank D.count (8*n*slots D.count D.names) :=
  (withOrigins D missing g ε factor inside ep large).bank

theorem source_key (a : Copy n (slots D.count D.names)) (on : NativeMarkedFiberJobs.live D.count D.names a=true) :
    (withOrigins D missing g ε factor inside ep large).source (key D.names a)=
      original (NativeMarkedFiberJobs.location D.count D.names D.fallback a) := by
  let i:=key (count:=D.count) D.names a
  let z:=(book).coordinates.get i
  have old := NativeAssignedRegularRegistration.old_key D.names D.fallback missing a
  have home : z.1=(loc i).tree := NativeAssignedRegularForest.root_eq D missing i
  have bound : z.1<D.count := by
    rw [home,show loc i=NativeMarkedFiberJobs.location D.count D.names D.fallback a from old]
    exact (NativeMarkedFiberJobs.actual_mark D.names D.count D.fallback a on).1
  let j : Fin D.count:=⟨z.1,bound⟩
  change sourceAddress (book).coordinates (book).roots (NativeAssignedRegularForest.indices D) i=_
  rw [←old]
  apply Prod.ext home
  change (if yes : z.1<D.count then NativeAssignedRegularForest.oldRank D missing ⟨z.1,yes⟩ i else 0)=_
  calc
    _=NativeAssignedRegularForest.oldRank D missing j i := dite_eq_left bound
    _=_ := NativeAssignedRegularForest.oldRank_eq D missing j i home.symm

theorem cached (i : K) : ((compile D missing g ε factor inside ep large).addresses.get i)=
    coordinate D missing g ε factor inside ep large i := Vector.getElem_ofFn _

theorem entry_at (i : K) (root : Fin D.count) (member : i∈roster D missing) (home : (loc i).tree=root.val) :
    entry D missing root i home∈localRows D missing root := by
  apply List.mem_filterMap.mpr
  refine ⟨i,(NativeAssignedRegularForest.in_bucket D missing i root).mpr ⟨member,home⟩,?_⟩
  simp only [atRoot,dite_eq_left ((NativeAssignedRegularForest.root_eq D missing i).trans home)]

theorem exact_coordinate (a : Copy n (slots D.count D.names)) (on : NativeMarkedFiberJobs.live D.count D.names a=true) :
    coordinate D missing g ε factor inside ep large (key D.names a)=
      original (NativeAssignedRegularPayments.actual frames D.names D.fallback missing g ε factor inside ep large a) := by
  let i := key D.names a
  let saved := (book).coordinates.get i
  have home : (loc i).tree=saved.1 := (NativeAssignedRegularForest.root_eq D missing i).symm
  have liveRoot := (NativeMarkedFiberJobs.actual_mark D.names D.count D.fallback a on).1
  have bounded : saved.1<D.count := by rw [←home];simpa only [i,NativeAssignedRegularRegistration.old_key] using liveRoot
  let root : Fin D.count := ⟨saved.1,bounded⟩
  let e := entry D missing root i home
  let idx := (book).roots.get root
  let addr := row loc price dir scan law nn idx ((book).roots_exact root) e
  have seen := NativeAssignedRegularDirectory.reads D missing g ε factor inside ep large root e
    (entry_at D missing i root (NativeAssignedRegularForest.listed D missing a on) home)
  have go (r : Nat) (at_ : (loc i).tree=r) :
      rank (site (frames r) (position loc price dir scan law nn (entry D missing ⟨r,at_ ▸ (home.symm ▸ bounded)⟩ i at_)))=
      rank (site (frames (loc i).tree) (NativeAssignedRegularPlacement.motion loc price dir scan law nn i).position) := by
    cases at_;rfl
  apply Prod.ext
  · unfold coordinate lookup
    rw [dite_eq_left bounded]
    exact home.symm
  · unfold coordinate lookup
    rw [dite_eq_left bounded]
    change read ((pages D missing g ε factor inside ep large).get root) addr.1.val addr.2.val=_
    rw [page_at,read_eq]
    exact seen.trans (go _ home)

/-- The measured visits, count reads, and emitted physical nodes across
all root pages. Each roster occurrence belongs to at most one bucket. -/
theorem builder_work :
    let work := fun i : Fin D.count =>
      let out := ((pages D missing g ε factor inside ep large).get i).output
      out.visits+out.reads+out.nodes
    ((List.finRange D.count).map work).sum≤
      10*((List.finRange D.count).map (fun i => rank.lpack (D.trees i.val))).sum+4*(8*n*slots D.count D.names) := by
  intro work
  let group := NativeAssignedRegularForest.buckets D missing
  have each (i : Fin D.count) : work i≤10*rank.lpack (D.trees i.val)+4*(group.get i).length := by
    dsimp only [work]
    rw [page_at]
    exact NativeAssignedRegularForest.physical_work D missing g ε factor inside ep large i
  have total := NativeMemoryTreeVolume.sum_two (List.finRange D.count) work (fun i => rank.lpack (D.trees i.val))
    (fun i => (group.get i).length) 10 4 (fun i _ => each i)
  have mass : ((List.finRange D.count).map (fun i => (group.get i).length)).sum≤(roster D missing).length :=
    NativeBucketVolume.bucket_mass _ _
  have size : (roster D missing).length≤8*n*slots D.count D.names := by
    rw [(NativeAssignedRegularIdentities.perm D missing).length_eq]
    simpa only [List.length_finRange] using List.length_filter_le (NativeAssignedRegularIdentities.canonical D missing) (List.finRange _)
  exact total.trans (Nat.add_le_add_left (Nat.mul_le_mul_left 4 (mass.trans size)) _)

end UndirectedSSSP.NativeAssignedRegularBank
