import NativeSubatomPositiveProjection

/-! Retarget each genuine local certificate route to the stored roots
of its two zero classes. Both extra path segments have exactly zero
original length. The numeric quote stays the decoded physical fee of
the retained input ordinal. -/
noncomputable section
namespace UndirectedSSSP.NativeSubatomPositiveRoutes
open scoped NNReal
open OriginalSSSP (Edges)
open TruncatedPrim (Connected)
open NativeSubatomZeroNames (Cell cell graph zero)
open NativeSubatomPhysicalForest (source forest Branch)
open NativeSubatomMergeEdges (Point site events)
open NativeClockGaps (Route Anchors Leg)
open NativeMergeHierarchy (Link Arc)
open NativeScaleRoots (Metric)
variable {n m : Nat} (es : Edges n m) (conn : Connected (OriginalLocal.tagged es)) (s : Fin n) (j : Nat)
set_option quotPrecheck false
local notation "G" => graph es conn s j
local notation "Z" => zero es conn s j
local notation "C" => Cell es conn s j
local notation "src" => source es conn s j
local notation "net" => OriginalSSSP.Graph es

def rep : C→Point n := (NativeBareComponents.partition G Z).2.roots.get

theorem owner (c : C) : cell es conn s j (rep es conn s j c)=c :=
  (NativeRadialSCC.valid (NativeBareComponents.links G Z)).root c

def anchors : Anchors C (Fin n) := ⟨fun c => site (rep es conn s j c), fun _ => 0⟩

theorem free {a b : Point n} (one : Arc (events es conn s j) (·=0) a b) :
    Nonempty (Route net (site a) (site b) 0) := by
  obtain ⟨e,used,h,ends⟩ := one
  have bound := (NativeSubatomPhysicalEdges.physical es conn s j e used).2.trans_eq h
  have z := nonpos_iff_eq_zero.mp bound
  have path : Route net (site e.tail) (site e.head) 0 := z ▸ NativeSubatomPhysicalEdges.route es conn s j e used
  rcases ends with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨path⟩
  · exact ⟨path.back⟩

theorem aliases {a b : Point n} (together : cell es conn s j a=cell es conn s j b) :
    Nonempty (Route net (site a) (site b) 0) := by
  have walk := (NativeSubatomZeroNames.exact es conn s j a b).mp together
  clear together
  induction walk with
  | nil => exact ⟨.point _⟩
  | cons hop _ ih =>
    obtain ⟨one⟩ := free es conn s j hop
    obtain ⟨two⟩ := ih
    exact ⟨by simpa only [zero_add] using one.join two⟩

def approach (x : Point n) : Route net ((anchors es conn s j).site (cell es conn s j x)) (site x) 0 :=
  Classical.choice (aliases es conn s j (owner es conn s j (cell es conn s j x)))

def leg (t : Branch es conn s j) (inside : t∈forest es conn s j) (e : Link _ _ Metric)
    (used : e∈(NativeSubatomPositiveProjection.build es conn s j t).links) : Leg net (anchors es conn s j) e.tail e.head := by
  refine ⟨e.height.length,Classical.choice ?_,0,by simp [anchors]⟩
  rw [NativeSubatomPositiveProjection.actual] at used
  obtain ⟨a,present,match_⟩ := NativeSubatomPositiveProjection.original _ _ _ _ _ used
  obtain ⟨tail,head,_⟩ := NativeSubatomPhysicalForest.known es conn s j inside present
  rw [match_.1,match_.2.1,match_.2.2.2.2,tail,head]
  let r := ((src).get a.id).1
  let left := approach es conn s j r.tail
  let right := (approach es conn s j r.head).back
  let mid := NativeSubatomPhysicalEdges.route es conn s j r (NativeSubatomZeroNames.seen es conn s j a.id)
  change Nonempty (Route net _ _ (NativeSubatomPhysicalEdges.length es conn s j r.id))
  exact ⟨by simpa only [zero_add,add_zero] using (left.join mid).join right⟩

theorem cost (t : Branch es conn s j) (inside : t∈forest es conn s j) (e : Link _ _ Metric)
    (used : e∈(NativeSubatomPositiveProjection.build es conn s j t).links) : (leg es conn s j t inside e used).cost=(e.height.length:ℝ) := by
  change (e.height.length:ℝ)+(0:ℝ≥0)=_
  simp

end UndirectedSSSP.NativeSubatomPositiveRoutes
