import NativeAssignedInertAnchors
import NativeRetimeItineraryIndex

/-! Merge the registered callback row with the first-pass inert anchor
cells by the running integer ordinal. Repeated names occupy distinct
positions in this output tape. A populated callback has precedence. -/
noncomputable section
set_option quotPrecheck false
namespace UndirectedSSSP.NativeAssignedAnchorRows
open scoped NNReal
open MarkTree (Site)
open OrderedCuts (rank original)
open NativeColdLeaves (listed)
open NativeGraftedClocks (Forest)
open NativeRegularExtremes (Frame)

structure Pass (A : Type*) where
  rows : List (Option A)
  visited : Nat
  reads : Nat

def overlay (anchors : Array (Option A)) : Nat→List (Option A)→Pass A
  | _,[] => ⟨[],0,0⟩
  | k,x::xs =>
    let rest := overlay anchors (k+1) xs
    match x with
    | none => ⟨(anchors[k]?).join::rest.rows,rest.visited+1,rest.reads+1⟩
    | some a => ⟨some a::rest.rows,rest.visited+1,rest.reads⟩

theorem measured (anchors : Array (Option A)) (xs : List (Option A)) (k : Nat) :
    (overlay anchors k xs).rows.length=xs.length ∧ (overlay anchors k xs).visited=xs.length ∧
      (overlay anchors k xs).reads≤xs.length := by
  induction xs generalizing k with
  | nil => exact ⟨rfl,rfl,le_rfl⟩
  | cons x xs ih =>
    obtain ⟨output,seen,loads⟩ := ih (k+1)
    cases x <;> simp only [overlay,List.length_cons,output,seen,true_and] <;> omega

private theorem read (anchors : Array (Option A)) (xs : List (Option A)) (k : Nat) (i : Fin xs.length) :
    (overlay anchors k xs).rows[i.val]?=some ((xs.get i).orElse (fun _ => (anchors[k+i.val]?).join)) := by
  induction xs generalizing k with
  | nil => exact Fin.elim0 i
  | cons x xs ih =>
    cases i using Fin.cases with
    | zero => cases x <;> simp [overlay]
    | succ j => cases x <;> simpa [overlay,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using ih (k+1) j

theorem row (t : NativeCappedForest.ClockTree) (label : Site t→Option A) (cells : Array (Option A)) :
    (overlay cells 0 (listed t label)).rows=listed t (fun x => (label x).orElse (fun _ => (cells[rank x]?).join)) := by
  let xs := listed t label
  apply List.ext_getElem
  · rw [(measured cells (listed t label) 0).1,NativeColdLeaves.size,NativeColdLeaves.size]
  · intro i hi hj
    have small : i<rank.lpack t := by simpa only [NativeColdLeaves.size] using hj
    let x := NativeColdLeaves.decode t ⟨i,small⟩
    have idx : rank x=i := NativeColdLeaves.numbered ..
    let j : Fin xs.length := ⟨i,by simpa only [xs,NativeColdLeaves.size] using small⟩
    have done := read cells xs 0 j
    have named : xs.get j=label x := by
      change (listed t label)[i]'(j.isLt)=label x
      simpa only [idx] using NativeColdLeaves.reads t label x
    rw [List.getElem?_eq_getElem hi] at done
    have result := Option.some.inj done
    have rhs := NativeColdLeaves.reads t (fun u => (label u).orElse (fun _ => (cells[rank u]?).join)) x
    simp only [idx] at rhs
    simp only [named,j,Nat.zero_add] at result
    exact result.trans rhs.symm

open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (Parameters geometry)
open NativeMemoryJobs (Handle capacity roster)
variable {n m : Nat} {s : Fin n} {es : InputEdges n m ℝ≥0} {mask : SourceMask es s}
  (q : mask.Quotient) (p : Parameters) (D : NativeMemoryJobs.Forest q.addresses.size)
  (δ : ℝ) (seed : Fin (capacity q D)) (inside : D.fallback.tree<D.count) (dp : 0≤δ) (large : 1≤p.guard)
  (η ν : ℝ) (np : 0<ν)
local notation "T" => NativeRoles.table (geometry q p)
local notation "frame" => NativeAssignedPromotedJobs.frames q p D δ seed inside dp large η ν
local notation "Y" => NativeAssignedPromotedJobs.family q p D δ seed inside dp large η ν np
local notation "names" => (roster q p D).filter (fun a => a.role.role.real)
local notation "prior" => NativeAssignedInertAnchors.prior q p D δ seed inside dp large η ν
local notation "expanded" => NativeAssignedInertAnchors.expanded q p D δ seed inside dp large η ν np

def pages : Vector (Pass (Handle q D)) D.count :=
  let actual := NativeRetimeItineraryIndex.roots Y T
  let inert := NativeFiberNameIndex.cells (NativeExtremeAnchors.trees' frame) D.count
    (fun a => original (prior a)) names
  Vector.ofFn fun i : Fin D.count => overlay (inert.get i) 0 (actual.get i)

theorem actual (i : Fin D.count) : ((pages q p D δ seed inside dp large η ν np).get i).rows=
    listed ((Y).trees i.val) (expanded i) := by
  let inert := NativeFiberNameIndex.cells (NativeExtremeAnchors.trees' frame) D.count
    (fun a => original (prior a)) names
  have chosen : (pages q p D δ seed inside dp large η ν np).get i=overlay (inert.get i) 0 ((NativeRetimeItineraryIndex.roots Y T).get i) := Vector.getElem_ofFn _
  rw [chosen]
  rw [NativeRetimeItineraryIndex.atRoot,row]
  rfl

theorem cost (i : Fin D.count) :
    let pass := (pages q p D δ seed inside dp large η ν np).get i
    pass.visited+pass.reads+pass.rows.length≤3*rank.lpack ((Y).trees i.val) := by
  let inert := NativeFiberNameIndex.cells (NativeExtremeAnchors.trees' frame) D.count
    (fun a => original (prior a)) names
  let raw := (NativeRetimeItineraryIndex.roots Y T).get i
  have used := measured (inert.get i) raw 0
  have count : raw.length=rank.lpack ((Y).trees i.val) := by rw [show raw=_ from NativeRetimeItineraryIndex.atRoot Y T i,NativeColdLeaves.size]
  have chosen : (pages q p D δ seed inside dp large η ν np).get i=overlay (inert.get i) 0 raw := Vector.getElem_ofFn _
  dsimp only
  rw [chosen]
  omega

end UndirectedSSSP.NativeAssignedAnchorRows
