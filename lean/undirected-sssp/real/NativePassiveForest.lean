import NativePassiveFrames
import NativeLaneForest

/-! Root-level allocation of physical passive frames. The lane decides whether
an anchor belongs to a virtual bank, independently of its old DFS rank. -/
noncomputable section
namespace UndirectedSSSP.NativePassiveForest
open NativeLaneForest (Request coordinate localRows request request_key)
open NativeCappedForest (ClockTree)
open NativeCopiedRows (Copy)
open NativePhysicalExtremes (site)
open NativeLaneAnchors (tree code)
open NativeMemoryTargets (Target)
open OrderedCuts (Location original rank)
open MarkTree (Site)
variable {n c count : Nat} {trees : Nat → ClockTree}

def virtual (k : Nat) : Bool := let r := k%16/2; r==1 || r==2 || 6≤r

theorem virtual_code (old : Nat) (a : Copy n (2*c)) :
    virtual (16*old+(code a).val)= !a.role.role.real := by
  obtain ⟨⟨x,role⟩,i⟩ := a
  have h := (NativeMemoryCopies.lane i).isLt
  cases role <;> simp [virtual,NativeLaneAnchors.code,NativeRoles.Role.slot,NativeRoles.Role.real] <;> omega

def frames (ν : ℝ) (count : Nat) (xs : List (Request trees)) (i : Nat) :=
  NativePassiveFrames.assemble ν (trees i) (fun x => virtual (rank x)) (localRows count xs i)

def physical (ν : ℝ) (count : Nat) (xs : List (Request trees)) (x : Request trees) :
    Location (NativeExtremeAnchors.trees' (frames ν count xs)) :=
  ⟨x.root,site (frames ν count xs x.root) x.position⟩

theorem recovered (ν : ℝ) (count : Nat) (xs : List (Request trees)) (x y : Request trees)
    (hx : x∈xs) (hy : y∈xs) (valid : x.root<count)
    (same : original (physical ν count xs x)=original (physical ν count xs y)) : coordinate x=coordinate y := by
  obtain ⟨i,x⟩ := x
  obtain ⟨j,y⟩ := y
  obtain ⟨roots,banks⟩ := Prod.mk.inj same
  change i=j at roots
  subst j
  have actual := NativeFiberJobs.rank_injective _ banks
  have restored := NativePassiveFrames.separate ν (trees i) (fun a => virtual (rank a)) (localRows count xs i)
    (NativeLaneForest.localRows_mem count xs ⟨i,x⟩ hx valid)
    (NativeLaneForest.localRows_mem count xs ⟨i,y⟩ hy valid) actual
  exact Prod.ext rfl (congrArg rank restored)

theorem decode (ν : ℝ) (whereAt : Copy n (2*c) → Location trees)
    (wish : (a : Copy n (2*c)) → Target (whereAt a).site) (xs : List (Copy n (2*c)))
    (a b : Copy n (2*c)) (ha : a∈xs) (hb : b∈xs) (valid : (whereAt a).tree<count)
    (same : let req := request ν whereAt wish; let pool := xs.map req
      original (physical ν count pool (req a))=original (physical ν count pool (req b))) :
    original (whereAt a)=original (whereAt b) ∧ code a=code b := by
  let req := request ν whereAt wish
  have h := recovered ν count (xs.map req) (req a) (req b) (List.mem_map_of_mem ha) (List.mem_map_of_mem hb) valid same
  change coordinate (request ν whereAt wish a)=coordinate (request ν whereAt wish b) at h
  rw [request_key,request_key] at h
  obtain ⟨root,packed⟩ := Prod.mk.inj h
  have ai := (code a).isLt
  have bi := (code b).isLt
  exact ⟨Prod.ext root (by change rank (whereAt a).site=rank (whereAt b).site; omega),Fin.ext (by omega)⟩

end UndirectedSSSP.NativePassiveForest
