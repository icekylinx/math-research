import NativeAssignedAnchorRows
import NativeAssignedFirstScanBudget

/-! Count both fixed projection passes and the actual final name table.
The two posts per live handle participate in both integer scatters,
even if their addresses coincide. Final rows count every emitted cell. -/
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 2200000
namespace UndirectedSSSP.NativeAssignedAnchorTableWork
open scoped NNReal
open NativeCappedForest (ClockTree)
open OrderedCuts (rank)
open ExecutableFrontend (InputEdges SourceMask)
open NativeMemoryJobs (capacity roster Forest Handle)
open NativeAssignedFixedProjection (walk volume)
open NativeGroupedSolve (Parameters geometry)

def mass (trees : Nat→ClockTree) (count : Nat) := ((List.finRange count).map fun i=>rank.lpack (trees i.val)).sum

private theorem scaled (xs : List X) (f : X→Nat) (a : Nat) :
    (xs.map (fun x=>a*f x)).sum=a*(xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons,List.sum_cons,ih,Nat.mul_add]

private theorem apart (xs : List X) (f g : X→Nat) :
    (xs.map (fun x=>f x+g x)).sum=(xs.map f).sum+(xs.map g).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons,List.sum_cons,ih];omega

theorem population (trees : Nat→ClockTree) (count : Nat) :
    mass trees count=((List.range count).map fun i=>rank.lpack (trees i)).sum := by
  unfold mass
  rw [←NativeGraftInventory.range_indices]
  simp only [List.map_map,Function.comp_def]

def grouped (d : Nat) (xy : A→Nat×Nat) (xs : List A) :=
  ((List.finRange d).map (fun i=>((NativeFiberNameIndex.groups d xy xs).get i).length)).sum

theorem group_bound (d : Nat) (xy : A→Nat×Nat) (xs : List A) : grouped d xy xs≤xs.length :=
  NativeBucketVolume.bucket_mass _ _

variable {n m : Nat} {s : Fin n} {es : InputEdges n m ℝ≥0} {mask : SourceMask es s}
  (q : mask.Quotient) (p : Parameters) (D : Forest q.addresses.size)
  (δ : ℝ) (seed : Fin (capacity q D)) (inside : D.fallback.tree<D.count) (dp : 0≤δ) (large : 1≤p.guard)
  (η ν : ℝ) (np : 0<ν)
local notation "first" => NativeAssignedRegularExecution.family q p D δ seed inside dp large (fun _=>0) (fun _=>0)
local notation "missing" => NativeFiberJobs.source q seed
local notation "L" => NativeAssignedRegularForest.frame D missing (geometry q p) δ p.guard inside dp large
local notation "frame" => NativeAssignedPromotedJobs.frames q p D δ seed inside dp large η ν
local notation "Y" => NativeAssignedPromotedJobs.family q p D δ seed inside dp large η ν np
local notation "entries" => NativeAssignedAnchorBook.entries q p D δ seed inside dp large η ν
local notation "names" => (roster q p D).filter (fun a=>a.role.role.real)
local notation "rows" => NativeAssignedAnchorRows.pages q p D δ seed inside dp large η ν np
local notation "ids" => List.finRange D.count

/-- The initial rank fields count every visited physical node, appended ordinal,
reversed ordinal and array write. The lane tree is explicitly charged by its
full node population. The leaf count for dense slot allocation traverses the
final tree once per root. -/
def projection := NativeAssignedAnchorCoordinates.setup ν D.count D.trees (first).trees (Y).trees

def laneNodes := ((ids).map (fun i=>(volume (NativeLaneAnchors.tree ν ((first).trees i.val))).work)).sum
def finalNodes := ((ids).map (fun i=>(volume ((Y).trees i.val)).work)).sum

def cellWrites := ((ids).map (fun i=>((NativeAssignedInertAnchors.cells q p D δ seed inside dp large η ν).get i).size)).sum

def overlays := ((ids).map (fun i=>let page:=(rows).get i;page.visited+page.reads+page.rows.length)).sum

/-- The register itself is the regular bank. These operations measure the
additional projection, two numerical posts, per-root buckets, mapped cell
arrays, and final overlays. The filter also visits the unfiltered roster. -/
def work := projection q p D δ seed inside dp large η ν np+laneNodes q p D δ seed inside dp large ν+
  finalNodes q p D δ seed inside dp large η ν np+6*D.count+(roster q p D).length+16*(names).length+
  5*(entries).length+5*grouped D.count Prod.snd entries+4*cellWrites q p D δ seed inside dp large η ν+
  overlays q p D δ seed inside dp large η ν np

theorem forest :
    work q p D δ seed inside dp large η ν np≤8*D.count+3*mass D.trees D.count+
      82*mass (first).trees D.count+11*mass (Y).trees D.count+37*(roster q p D).length := by
  let O:=fun i : Fin D.count=>rank.lpack (D.trees i.val)
  let M:=fun i : Fin D.count=>rank.lpack ((first).trees i.val)
  let E:=fun i : Fin D.count=>rank.lpack ((Y).trees i.val)
  have one (i : Fin D.count) : let a:=walk (D.trees i.val) ((first).trees i.val) 0 []
                               a.visits+3*a.writes≤2*M i+3*O i := by
    dsimp only [M,O]
    rw [NativeAssignedFirstFixedRoots.physical_eq]
    exact NativeAssignedFixedProjection.work (L i.val)
  have two (i : Fin D.count) : let b:=walk (NativeLaneAnchors.tree ν ((first).trees i.val)) ((Y).trees i.val) 0 []
                               b.visits+3*b.writes≤2*E i+48*M i := by
    have h:=NativeAssignedFixedProjection.work (frame i.val)
    rw [NativeLaneAnchors.leaves] at h
    change (walk _ (frame i.val).tree 0 []).visits+3*(walk _ (frame i.val).tree 0 []).writes≤2*rank.lpack (frame i.val).tree+48*rank.lpack ((first).trees i.val)
    omega
  have price : projection q p D δ seed inside dp large η ν np≤
      2*D.count+((ids).map (fun i=>(2*M i+3*O i)+(2*E i+48*M i))).sum := by
    unfold projection NativeAssignedAnchorCoordinates.setup
    apply Nat.add_le_add_left
    apply List.sum_le_sum
    exact fun i _=>Nat.add_le_add (one i) (two i)
  simp only [apart,scaled] at price
  have lane : laneNodes q p D δ seed inside dp large ν≤32*((ids).map M).sum := by
    rw [laneNodes,←scaled]
    apply List.sum_le_sum
    intro i _
    have h:=(NativeAssignedFixedProjection.counted (NativeLaneAnchors.tree ν ((first).trees i.val))).2
    rw [NativeLaneAnchors.leaves] at h
    change _≤32*rank.lpack ((first).trees i.val)
    omega
  have final : finalNodes q p D δ seed inside dp large η ν np≤2*((ids).map E).sum := by
    rw [finalNodes,←scaled]
    apply List.sum_le_sum
    intro i _
    have h:=(NativeAssignedFixedProjection.counted ((Y).trees i.val)).2
    change _≤2*rank.lpack ((Y).trees i.val)
    omega
  have slot : cellWrites q p D δ seed inside dp large η ν=((ids).map E).sum := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro i _
    let raw:=NativeFiberNameIndex.cells (NativeExtremeAnchors.trees' frame) D.count Prod.snd entries
    change ((raw.map (fun (row : Array (Option (Handle q D×(Nat×Nat))))=>row.map (Option.map Prod.fst)))[i.val]).size=_
    rw [Vector.getElem_map,Array.size_map]
    exact NativeFiberNameIndex.row_size Prod.snd entries i
  have tree : overlays q p D δ seed inside dp large η ν np≤3*((ids).map E).sum := by
    rw [overlays,←scaled]
    exact List.sum_le_sum fun i _=>NativeAssignedAnchorRows.cost q p D δ seed inside dp large η ν np i
  have posted:=NativeAssignedAnchorBook.issued_count q p D δ seed inside dp large η ν
  have assigned:=group_bound D.count Prod.snd entries
  have kept : (names).length≤(roster q p D).length := List.length_filter_le ..
  unfold work mass
  change _≤8*D.count+3*((ids).map O).sum+82*((ids).map M).sum+11*((ids).map E).sum+37*(roster q p D).length
  omega

private theorem count_le_mass (trees : Nat→ClockTree) (count : Nat) : count≤mass trees count := by
  have all (xs : List (Fin count)) : xs.length≤(xs.map (fun i=>rank.lpack (trees i.val))).sum := by
    induction xs with
    | nil => exact le_rfl
    | cons i xs ih =>
      have pos:=OrderedCuts.rank_lt (MarkTree.root (trees i.val))
      simp only [List.map_cons,List.sum_cons,List.length_cons]
      omega
  simpa only [List.length_finRange,mass] using all (List.finRange count)

variable (limit : Nat) (ε : ℝ≥0) (eps : 0<ε) (C : Nat) (cp : 0<C)
local notation "f" => NativeGraftedClocks.run q limit ε
local notation "out" => NativeMemoryGraft.compile f (NativeGraftedNames.build f) (NativeMemoryGraft.prices q ε)
local notation "old" => NativeMemoryGraft.run q limit ε eps
local notation "fresh" => NativePreplacementGraft.build C cp out eps
local notation "P" => NativeRadialCompiler.parameters q.addresses.size
local notation "clocks" => NativePreplacementGraft.trees out C cp
local notation "fit" => NativePreplacementGraft.fits C cp out eps
local notation "micro" => NativeMemoryRegistration.micro q
local notation "microPos" => NativeMemoryRegistration.micro_positive q
local notation "good" => NativeAssignedCalibratedJobs.roots out eps C cp
local notation "guard" => NativeAssignedCalibratedJobs.guard_ok q.addresses.size
local notation "zero" => (0 : Fin (capacity q fresh))

private theorem arithmetic (N d initial middle final size : Nat) (h0 : d≤initial) (h1 : initial≤324*N)
    (h2 : middle≤3*initial+2*(8*N*32)) (h3 : final≤95872*N) (h4 : size≤448*N) :
    8*d+3*initial+82*middle+11*final+37*size≤1196420*N := by omega

theorem input (δ₀ : ℝ≥0) :
    work q P fresh δ₀ zero good δ₀.coe_nonneg guard η micro microPos≤1196420*q.addresses.size := by
  have initial : mass (fresh).trees (fresh).count=NativeMemoryCallbackVolume.population fresh :=
    population _ _
  have one:=NativeAssignedFirstScanBudget.population q limit ε eps C cp
  have mid:=NativeAssignedTreeVolume.first_total q P fresh δ₀ zero good δ₀.coe_nonneg guard
  have fin:=NativeAssignedTreeVolume.actual (q:=q) (η:=η) (limit:=limit) (ε:=ε) (eps:=eps) (C:=C) (cp:=cp) (δ₀:=δ₀)
  have cap := (NativePreplacementGraft.capacity_kept C cp out eps).le.trans (NativeMemoryCapacity.run_capacity q limit ε eps)
  have count:=congrArg List.length (NativePreplacementRoster.copies q P old clocks fit (fresh).shapes (fresh).positive)
  simp only [List.length_map] at count
  have sr:=(NativeMemoryJobs.physicalRoster_perm q P fresh).length_eq.symm.trans
    (count.trans (NativeMemoryJobs.physicalRoster_perm q P old).length_eq)
  have stock:=NativeMemoryVolume.actual_roster q limit ε eps P
  rw [←sr] at stock
  rw [←initial] at one mid
  have capped:=Nat.mul_le_mul_left (8*q.addresses.size) cap
  apply (forest q P fresh δ₀ zero good δ₀.coe_nonneg guard η micro microPos).trans
  exact arithmetic _ _ _ _ _ _ (count_le_mass _ _) one
    (mid.trans (Nat.add_le_add_left (Nat.mul_le_mul_left 2 capped) _)) fin stock

end UndirectedSSSP.NativeAssignedAnchorTableWork
