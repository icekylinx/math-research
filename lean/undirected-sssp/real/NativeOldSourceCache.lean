import NativeMarkedFiberJobs
import NativeBucketQueries

/-! Retain the source word of every old-copy slot beside its existing
stable fiber.  Queries read the source bucket directly; the totalized
empty and clamped-slot behavior is identical to old location lookup. -/

noncomputable section
namespace UndirectedSSSP.NativeOldSourceCache
open MarkTree (Site)
open OrderedCuts (Location)
open NativeRoles (Address)
open NativeCopiedRows (Copy)
open NativeOldRegistration (base)
open NativeMarkedFiberJobs (Anchors marks slots location)
open scoped BigOperators
variable {n : Nat} {trees : Nat → MarkTree.Tree ℝ} {V : Type*}

def clamp (xs : Array V) (fallback : V) (i : Nat) : V :=
  if positive : 0<xs.size then xs[min i (xs.size-1)]'(by omega) else fallback

theorem clamp_map {X : Type*} (f : X → V) (xs : Array X) (fallback : X) (i : Nat) :
    clamp (xs.map f) (f fallback) i=f (clamp xs fallback i) := by
  unfold clamp
  simp only [Array.size_map]
  split <;> simp only [Array.getElem_map]

def table (roots : Nat) (A : Anchors n trees) (source : Location trees → V) : Vector (Array V) (8*n) :=
  (NativeOldFibers.buckets roots (marks A)).map (fun xs => xs.map source)

def reader (roots : Nat) (A : Anchors n trees) (fallback : Location trees)
    (source : Location trees → V) : Address n → Nat → V :=
  let stored := table roots A source
  let absent := source fallback
  fun a i => clamp (stored.get (base a).index) absent i

theorem bucket (roots : Nat) (A : Anchors n trees) (source : Location trees → V) (a : Address n) :
    (table roots A source).get a.index=(NativeOldFibers.fiber roots (marks A) a).map source :=
  Vector.getElem_map ..

theorem actual (roots : Nat) (A : Anchors n trees) (fallback : Location trees)
    (source : Location trees → V) (a : Copy n (slots roots A)) :
    reader roots A fallback source a.role a.slot.val=source (location roots A fallback a) := by
  unfold reader
  rw [bucket,clamp_map]
  rfl

theorem live (roots : Nat) (A : Anchors n trees) (fallback : Location trees)
    (source : Location trees → V) (a : Copy n (slots roots A))
    (active : NativeMarkedFiberJobs.live roots A a=true) :
    reader roots A fallback source a.role a.slot.val=
      ((NativeOldFibers.fiber roots (marks A) (base a.role)).map source)[a.slot.val]'(by
        simpa only [Array.size_map] using of_decide_eq_true active) := by
  rw [actual,NativeMarkedFiberJobs.live_read A roots fallback a active]
  rw [Array.getElem_map]

theorem volume (roots : Nat) (A : Anchors n trees) (source : Location trees → V) :
    (∑ i : Fin (8*n),((table roots A source).get i).size)=
      (NativeOldFibers.emitted roots (marks A)).length := by
  have each (i : Fin (8*n)) : ((table roots A source).get i).size=
      ((BusinessIndex.bucketed (fun e : NativeOldFibers.Entry n trees => some e.1.index)
        (NativeOldFibers.emitted roots (marks A))).get i).length := by
    have first : (table roots A source).get i=((NativeOldFibers.buckets roots (marks A)).get i).map source :=
      Vector.getElem_map ..
    have second : (NativeOldFibers.buckets roots (marks A)).get i=
        (((BusinessIndex.bucketed (fun e : NativeOldFibers.Entry n trees => some e.1.index)
          (NativeOldFibers.emitted roots (marks A))).get i).map Prod.snd).toArray := Vector.getElem_map ..
    rw [first,second]
    simp only [Array.size_map,List.size_toArray,List.length_map]
  simp_rw [each]
  exact NativeBucketQueries.bucket_volume (fun e : NativeOldFibers.Entry n trees => e.1.index) _

/-- Source conversion reads each retained old slot once and writes
that same word to its array.  The outer directory has `8*n` entries. -/
structure Work where
  reads : Nat
  writes : Nat

def work (roots : Nat) (A : Anchors n trees) (source : Location trees → V) : Work :=
  let sizes := ∑ i : Fin (8*n),((table roots A source).get i).size
  ⟨sizes,8*n+sizes⟩

theorem work_exact (roots : Nat) (A : Anchors n trees) (source : Location trees → V) :
    (work roots A source).reads=(NativeOldFibers.emitted roots (marks A)).length ∧
      (work roots A source).writes=8*n+(NativeOldFibers.emitted roots (marks A)).length := by
  simp only [work,volume,and_self]

end UndirectedSSSP.NativeOldSourceCache
