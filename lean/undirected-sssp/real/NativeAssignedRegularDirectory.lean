import NativeAssignedRegularIdentities

/-! Compile the first-pass trees and their absolute leaf-rank directory
from the same stable scatter. The physical root, group starts, and
per-leaf ordinals share both the retained counts and the prepared layout. -/
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1800000
namespace UndirectedSSSP.NativeAssignedRegularDirectory
open NativeCappedForest (ClockTree)
open NativeMemoryJobs (Forest)
open NativeCopiedRows (Copy)
open NativeMarkedFiberJobs (slots)
open NativeAssignedRegularRegistration (Key whereAt allowance direction directory)
open NativeAssignedRegularForest (localRows)
open NativeAssignedRegularWords (Entry row position)
open NativeAssignedRegularBuild (Input readCounts Built)
open NativeAssignedRegularScan (State Valid)
open NativeRegularExtremes (Side)
open NativePhysicalExtremes (Position site)
open NativeScopedPlacements (assemble anchor)
open NativeAssignedRegularOrdinals (reference read)
open NativeSoftBodyEulerQueries (Index)
open OrderedCuts (Location rank original)
open AffordablePlacement (span)

structure Root (t : ClockTree) where
  output : Built
  starts : Array Nat
  bank : NativeSoftBodyPortOrdinals.State (rank.lpack t) (span t+1)

def build (t : ClockTree) (rows : List (Input t)) : Root t :=
  let layout := NativeSoftBodyEulerWords.prepare t
  let bank := NativeSoftBodyPortOrdinals.build rows
  let counts := readCounts bank.counts
  ⟨NativeAssignedRegularBuild.build layout counts 0,
    (NativeAssignedRegularRanks.walkRanks layout counts 0 0 []).words.reverse.toArray,bank⟩

def number {t : ClockTree} (r : Root t) (address : Input t) : Nat :=
  read r.starts r.bank address

private theorem first {t : ClockTree} (xs : List (Position t)) (p : Position t) (member : p∈xs)
    (single : ∀q∈xs,anchor q=anchor p→q=p) : ∃pre tail,xs=pre++p::tail ∧ anchor p∉pre.map anchor := by
  induction xs with
  | nil => contradiction
  | cons a as ih =>
    by_cases same : anchor a=anchor p
    · exact ⟨[],as,by rw [single _ List.mem_cons_self same];rfl,by simp⟩
    · have old := (List.mem_cons.mp member).resolve_left (fun eq => same (congrArg anchor eq.symm))
      obtain ⟨pre,tail,split,fresh⟩ := ih old (fun b inside => single b (List.mem_cons_of_mem _ inside))
      exact ⟨a::pre,tail,by rw [split];rfl,by simp [Ne.symm same,fresh]⟩

private theorem entry_ext {d : Nat} {trees : Nat→ClockTree} {loc : Fin d→Location trees} {root : Nat}
    (r s : Entry loc root) (eq : r.key=s.key) : r=s := by
  cases r with | mk k i h hi =>
    cases s with | mk l j g hj =>
      change k=l at eq
      subst l
      have same : i=j := Fin.ext (hi.trans hj.symm)
      cases same
      rfl

open scoped NNReal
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
local notation "arg" => row loc price dir scan law nn
local notation "frames" => NativeAssignedRegularForest.frame D missing g ε factor inside ep large

def prepare (root : Fin D.count) :=
  build (D.trees root) ((localRows D missing root).map (arg ((book).roots.get root) ((book).roots_exact root)))

theorem tree (root : Fin D.count) : (prepare D missing g ε factor inside ep large root).output.tree=(frames root.val).tree :=
  NativeAssignedRegularForest.physical_tree ..

theorem reads (root : Fin D.count) (r : Entry loc root.val) (active : r∈localRows D missing root) :
    number (prepare D missing g ε factor inside ep large root)
      (arg ((book).roots.get root) ((book).roots_exact root) r)=rank (site (frames root.val) (place r)) := by
  let rows := localRows D missing root
  let idx := (book).roots.get root
  let exactIdx := (book).roots_exact root
  let xs := rows.map place
  have single (s : Entry loc root.val) (present : s∈rows) (eq : anchor (place s)=anchor (place r)) : s=r := by
    apply entry_ext
    apply NativeAssignedRegularIdentities.keys D missing (NativeAssignedRegularIdentities.local_key D missing root s present)
      (NativeAssignedRegularIdentities.local_key D missing root r active)
    apply Prod.ext (s.root_eq.trans r.root_eq.symm)
    exact (NativeAssignedRegularIdentities.anchor_rank loc price dir scan law nn s).symm.trans
      ((congrArg rank eq).trans (NativeAssignedRegularIdentities.anchor_rank loc price dir scan law nn r))
  have listed : place r∈xs := List.mem_map.mpr ⟨r,active,rfl⟩
  obtain ⟨pre,tail,split,fresh⟩ := first xs (place r) listed (by
    rintro _ mem eq
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp mem
    rw [single s hs eq])
  have same : rows.map (arg idx exactIdx)=xs.map reference := by
    simp only [xs,List.map_map]
    exact List.map_congr_left fun s _ => NativeAssignedRegularIdentities.numeric loc price dir scan law nn idx exactIdx s
  change read (NativeAssignedRegularRanks.starts (D.trees root) _) _ _=_
  rw [NativeAssignedRegularIdentities.numeric loc price dir scan law nn idx exactIdx r]
  have value := NativeAssignedRegularOrdinals.actual pre tail (place r) fresh (rows.map (arg idx exactIdx))
    (same.trans (congrArg (List.map reference) split))
  rw [←split] at value
  rw [NativeAssignedRegularForest.frame,dite_eq_left root.isLt]
  exact value

end UndirectedSSSP.NativeAssignedRegularDirectory
