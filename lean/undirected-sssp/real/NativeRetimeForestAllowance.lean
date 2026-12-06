import NativeAdjacentAllowance
import NativeRetimeMemoryService
import NativeMemoryTreeVolume
/-! Whole-forest allowance for the compiled normalized jobs. Inactive
and empty roots need no budget. The remaining charge is exactly the
weighted list of physical boundaries of the registered roots. -/
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1400000
namespace UndirectedSSSP.NativeRetimeForestAllowance
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (Parameters geometry)
open NativeMemoryJobs (Forest capacity Handle)
open OrderedCuts (rank)
variable {n m : Nat} {source : Fin n} {es : InputEdges n m ℝ≥0} {mask : SourceMask es source}
variable (q : mask.Quotient) (p : Parameters) (D : Forest q.addresses.size) (δ ε : ℝ) (slot : Fin (capacity q D))
local notation "L" => NativeMemoryRegistration.raw q p D δ ε slot
local notation "J" => NativeCopiedForest.Job q.addresses.size (2*capacity q D) D.count
local notation "X" => NativeMemoryJobs.family q p D δ ε (NativeMemoryRegistration.micro q) (NativeMemoryRegistration.micro_positive q)
local notation "quote" => NativeMemoryPhysicalRoutes.prices q p D

private theorem selected {A B : Type} (f : A→Option B) (s : A→Nat) (t : B→Nat) (h : ∀a b,f a=some b→t b=s a) (xs : List A) :
    ((xs.filterMap f).map t).sum≤(xs.map s).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases got : f x with
    | none => simpa only [List.filterMap_cons,got,List.map_cons,List.sum_cons] using Nat.le_add_left_of_le ih
    | some y =>
      simp only [List.filterMap_cons,got,List.map_cons,List.sum_cons]
      rw [h x y got]
      omega

theorem leaves :
    ((L).jobs.map (fun j => rank.lpack j.original.tree)).sum≤
      ((List.range D.count).map (fun i => rank.lpack ((X).trees i))).sum := by
  rw [←NativeGraftInventory.range_indices]
  simp only [List.map_map,Function.comp_def]
  apply selected
  intro i j got
  obtain ⟨s,h,rfl⟩ := (NativeFiberJobs.shape ..).mp got
  rfl

def bill (j : J) : ℝ := NativeAdjacentAllowance.bill (quote) j.original.tree j.original.location.handle

def reserve (j : {a // a∈(L).jobs}) : ℝ :=
  NativeScaleClocks.allowance none (NativeScaleMass.native 2 (by decide)
    (NativeAdjacentRetime.metric (quote) j.1.original.tree (NativeClockMemory.positive q p D δ ε slot j.1 j.2) j.1.original.location.handle))

private theorem total {A : Type} (f g t : A→ℝ) (each : ∀a,f a≤11*g a+8*t a) (xs : List A) :
    (xs.map f).sum≤11*(xs.map g).sum+8*(xs.map t).sum := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp only [List.map_cons,List.sum_cons];linarith only [each a,ih]

theorem charged :
    ((L).jobs.attach.map (reserve q p D δ ε slot)).sum≤
      11*((L).jobs.map (fun j => (rank.lpack j.original.tree:ℝ))).sum+8*((L).jobs.map (bill q p D)).sum := by
  let g := fun (j : {a // a∈(L).jobs}) => (rank.lpack j.1.original.tree:ℝ)
  let t := fun (j : {a // a∈(L).jobs}) => bill q p D j.1
  have fees := total (reserve q p D δ ε slot) g t (fun j => NativeAdjacentAllowance.actual (quote) j.1.original.tree
      (NativeClockMemory.positive q p D δ ε slot j.1 j.2) (NativeRetimeMemoryService.hierarchy q p D δ ε slot j.1 j.2) j.1.original.location.handle)
    (L).jobs.attach
  simpa only [g,t,List.map_subtype,List.unattach_attach] using fees

private theorem cap (A : Type) (xs : List A) (height : A→Nat) (charge : A→ℝ) (cost : ℝ) (size : Nat)
    (priced : cost≤11*(xs.map (fun j => (height j:ℝ))).sum+8*(xs.map charge).sum)
    (units : (xs.map height).sum≤size) : cost≤11*(size:ℝ)+8*(xs.map charge).sum := by
  have castSum (ys : List A) : (ys.map (fun j => (height j:ℝ))).sum=((ys.map height).sum:ℝ) := by
    induction ys with
    | nil => simp
    | cons x ys ih => simp only [List.map_cons,List.sum_cons,Nat.cast_add,ih]
  rw [castSum] at priced
  exact priced.trans (add_le_add_left (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr units) (by norm_num : (0:ℝ)≤11)) _)

theorem bounded (size : Nat)
    (units : ((List.range D.count).map (fun i => rank.lpack ((X).trees i))).sum≤size) :
    ((L).jobs.attach.map (reserve q p D δ ε slot)).sum≤11*(size:ℝ)+8*((L).jobs.map (bill q p D)).sum :=
  cap _ (L).jobs (fun j => rank.lpack j.original.tree) (bill q p D) _ size (charged q p D δ ε slot)
    ((leaves q p D δ ε slot).trans units)

theorem actual (limit : Nat) (η : ℝ≥0) (positive : 0<η)
    (slot : Fin (capacity q (NativeMemoryGraft.run q limit η positive))) :
    let D := NativeMemoryGraft.run q limit η positive
    let js := (NativeMemoryRegistration.raw q p D δ ε slot).jobs
    (js.attach.map (reserve q p D δ ε slot)).sum≤11*((104576*q.addresses.size:Nat):ℝ)+8*(js.map (bill q p D)).sum := by
  intro D _
  exact bounded q p D δ ε slot _ (NativeMemoryTreeVolume.actual q p limit η positive δ ε (NativeMemoryRegistration.micro q))

end UndirectedSSSP.NativeRetimeForestAllowance
