import NativeMemoryTargets
import NativeLaneIdentity

/-! Root-local allocation and decoding of all second-adjustment
requests. The original registration fibers are anchored separately at
the same old cuts. No assumption about the disjointness of old role
bases is used when assigning the final physical memory bank. -/

noncomputable section
set_option maxHeartbeats 1200000
namespace UndirectedSSSP.NativeLaneForest
open NativeCappedForest (ClockTree)
open NativeRegularExtremes (Frame)
open NativeCopiedRows (Copy)
open NativeOldRegistration (Fibers test localTest)
open NativeMemoryTargets (Target)
open NativePhysicalExtremes (Position site)
open NativeScopedPlacements (anchor assemble)
open NativeLaneAnchors (tree point lift code)
open OrderedCuts (Location original rank PairLe)
open MarkTree (Site)
variable {n b c count : Nat} {trees : Nat → ClockTree}

structure Request (trees : Nat → ClockTree) where
  root : Nat
  position : Position (trees root)

def coordinate (x : Request trees) : Nat × Nat := (x.root,rank (anchor x.position))

def rootKey (count r : Nat) : Option (Fin count) :=
  if valid : r<count then some ⟨r,valid⟩ else none

def bins (count : Nat) (xs : List (Request trees)) :=
  BusinessIndex.bucketed (fun x => rootKey count x.root) xs

def localRows (count : Nat) (xs : List (Request trees)) (i : Nat) : List (Position (trees i)) :=
  if valid : i<count then
    ((bins count xs).get ⟨i,valid⟩).filterMap fun x =>
      if same : x.root=i then some (same ▸ x.position) else none
  else []

theorem localRows_mem (count : Nat) (xs : List (Request trees)) (x : Request trees)
    (member : x∈xs) (inside : x.root<count) : x.position∈localRows count xs x.root := by
  simp only [localRows,dite_eq_left inside]
  refine List.mem_filterMap.mpr ⟨x,?_,by simp⟩
  simp [bins,BusinessIndex.bucketed_at,rootKey,member,inside]

def frames (count : Nat) (xs : List (Request trees)) (i : Nat) :=
  assemble (trees i) (localRows count xs i)

def physical (count : Nat) (xs : List (Request trees)) (x : Request trees) :
    Location (NativeExtremeAnchors.trees' (frames count xs)) :=
  ⟨x.root,site (frames count xs x.root) x.position⟩

theorem recovered (count : Nat) (xs : List (Request trees)) (x y : Request trees)
    (hx : x∈xs) (hy : y∈xs) (valid : x.root<count)
    (same : original (physical count xs x)=original (physical count xs y)) : coordinate x=coordinate y := by
  obtain ⟨i,x⟩ := x
  obtain ⟨j,y⟩ := y
  obtain ⟨roots,banks⟩ := Prod.mk.inj same
  change i=j at roots
  subst j
  have actual := NativeFiberJobs.rank_injective _ banks
  have restored := NativeScopedPlacements.separate (trees i) (localRows count xs i)
    (localRows_mem count xs ⟨i,x⟩ hx valid) (localRows_mem count xs ⟨i,y⟩ hy valid) actual
  exact Prod.ext rfl (congrArg rank restored)

def request (ν : ℝ) (whereAt : Copy n (2*c) → Location trees)
    (wish : (a : Copy n (2*c)) → Target (whereAt a).site) (a : Copy n (2*c)) :
    Request (fun i => tree ν (trees i)) :=
  ⟨(whereAt a).tree,lift ν (wish a).position (code a)⟩

theorem request_key (ν : ℝ) (whereAt : Copy n (2*c) → Location trees)
    (wish : (a : Copy n (2*c)) → Target (whereAt a).site) (a : Copy n (2*c)) :
    coordinate (request ν whereAt wish a)=((whereAt a).tree,16*rank (whereAt a).site+(code a).val) := by
  unfold coordinate request
  rw [NativeLaneAnchors.lift_anchor,(wish a).source,NativeLaneAnchors.rank_point]

theorem decode (ν : ℝ) (whereAt : Copy n (2*c) → Location trees)
    (wish : (a : Copy n (2*c)) → Target (whereAt a).site) (xs : List (Copy n (2*c)))
    (a b : Copy n (2*c)) (listedA : a∈xs) (listedB : b∈xs) (valid : (whereAt a).tree<count)
    (same : let req := request ν whereAt wish; let pool := xs.map req
      original (physical count pool (req a))=original (physical count pool (req b))) :
    original (whereAt a)=original (whereAt b) ∧ code a=code b := by
  let req := request ν whereAt wish
  have restored := recovered count (xs.map req) (req a) (req b) (List.mem_map_of_mem listedA) (List.mem_map_of_mem listedB) valid same
  change coordinate (request ν whereAt wish a)=coordinate (request ν whereAt wish b) at restored
  rw [request_key,request_key] at restored
  obtain ⟨root,packed⟩ := Prod.mk.inj restored
  have boundA := (code a).isLt
  have boundB := (code b).isLt
  exact ⟨Prod.ext root (by change rank (whereAt a).site=rank (whereAt b).site; omega),Fin.ext (by omega)⟩

def embed (ν : ℝ) (x : Location trees) : Location (fun i => tree ν (trees i)) :=
  ⟨x.tree,point ν x.site 0⟩

private theorem self_test {t : ClockTree} (fee : ℝ) (x : Site t) : localTest fee x x=true := by
  induction x with | vertex => rfl | left x ih | right x ih => exact ih

theorem embed_test (ν fee : ℝ) (x y : Location trees) :
    test fee (embed ν x) (embed ν y)=test fee x y := by
  obtain ⟨i,x⟩ := x
  obtain ⟨j,y⟩ := y
  by_cases same : i=j
  · subst j
    by_cases atSite : x=y
    · subst y; simp [test,embed,self_test]
    · simpa [test,embed] using NativeLaneAnchors.different_test ν fee x y atSite 0 0
  · simp [embed,test,same]
    rfl

theorem embed_order (ν : ℝ) (x y : Location trees) (before : PairLe (original x) (original y)) :
    PairLe (original (embed ν x)) (original (embed ν y)) := by
  obtain ⟨i,x⟩ := x
  obtain ⟨j,y⟩ := y
  rcases before with prior | ⟨same,order⟩
  · exact Or.inl prior
  · change i=j at same
    subst j
    refine Or.inr ⟨rfl,?_⟩
    change rank (point ν x 0)≤rank (point ν y 0)
    rw [NativeLaneAnchors.rank_point,NativeLaneAnchors.rank_point]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left 16 order) _

def anchors (ν : ℝ) (F : Fibers n c trees) : Fibers n c (fun i => tree ν (trees i)) where
  last := F.last
  location := fun a i => embed ν (F.location a i)
  ordered := fun a i j le => embed_order ν _ _ (F.ordered a i j le)

theorem permits {m : Nat} {es : NativeRoles.Edges n m} (ν : ℝ) (F : Fibers n c trees)
    (f : (i : Nat) → Frame (tree ν (trees i))) (ε : ℝ) (factor : NNReal) (data : NativeRoles.Table n b)
    (row : NativeCopiedRows.Registered es (2*c)) :
    NativeOldRegistration.permits (NativeExtremeAnchors.fibers f (anchors ν (NativeMemoryCopies.fibers F))) ε factor data row=
      NativeOldRegistration.permits (NativeMemoryCopies.fibers F) ε factor data row :=
  (NativeExtremeAnchors.permits_exact ..).trans (embed_test ν _ _ _)

end UndirectedSSSP.NativeLaneForest
