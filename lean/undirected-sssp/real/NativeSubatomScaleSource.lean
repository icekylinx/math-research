import NativeSubatomPositiveCertificate
import NativeScaleDivergence

/-! The installed normalized ordinary forest retains the original
zero classes, bridge ordinals and physical routes. The total setup
comparisons and permanent cursor allowance are bounded over every
root together, including singleton roots. -/
noncomputable section
namespace UndirectedSSSP.NativeSubatomScaleSource
open scoped NNReal
open OriginalSSSP (Edges)
open TruncatedPrim (Connected)
open NativeMergeHierarchy (Tree Link)
open NativeScaleRoots (Metric Level)
open NativeScaleDivergence (Aligned)
open NativeScaleClocks (clocks)
open NativeSubatomPhysicalForest (Slot)
variable {n m : Nat} {I W : Type*}

theorem original {t : Tree n I Metric} {u : Tree n I ℝ} (same : Aligned t u) (e : Link n I ℝ) (mem : e∈u.links) :
    ∃a∈t.links,e.tail=a.tail ∧ e.head=a.head ∧ e.id=a.id ∧ e.height≤a.height.height ∧ a.height.height<2*e.height := by
  induction same with
  | leaf => contradiction
  | join f unit lo hi _ _ il ir =>
    rcases List.mem_cons.mp mem with rfl|sub
    · exact ⟨f,List.mem_cons_self,rfl,rfl,rfl,lo,hi⟩
    · rcases List.mem_append.mp sub with left|right
      · obtain ⟨e,seen,rest⟩ := il left
        exact ⟨e,List.mem_cons_of_mem _ (List.mem_append_left _ seen),rest⟩
      · obtain ⟨e,seen,rest⟩ := ir right
        exact ⟨e,List.mem_cons_of_mem _ (List.mem_append_right _ seen),rest⟩

theorem volume (ts : List (Tree n I W)) : (ts.flatMap Tree.links).length≤(ts.flatMap Tree.leaves).length := by
  have small (t : Tree n I W) : t.links.length+1=t.leaves.length := by
    induction t with
    | leaf => rfl
    | join l e r il ir => simp only [Tree.links,Tree.leaves,List.length_append,List.length_cons];omega
  induction ts with
  | nil => rfl
  | cons t ts ih => simp only [List.flatMap_cons,List.length_append];have localCount := small t;omega

theorem total (cost : Tree n I W→ℝ) (rate : ℝ) (ts : List (Tree n I W)) (fits : ∀t∈ts,cost t≤rate*t.links.length) :
    (ts.map cost).sum≤rate*(ts.flatMap Tree.links).length := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    simpa only [List.map_cons,List.sum_cons,List.flatMap_cons,List.length_append,Nat.cast_add,mul_add] using
      add_le_add (fits t List.mem_cons_self) (ih (fun e mem => fits e (List.mem_cons_of_mem _ mem)))

variable (es : Edges n m) (conn : Connected (OriginalLocal.tagged es)) (s : Fin n) (j : Nat) (C : Nat) (positive : 0<C)
set_option quotPrecheck false
local notation "F" => NativeSubatomPositiveCertificate.forest es conn s j
local notation "pts" => NativeSubatomPositiveRoutes.anchors es conn s j
local notation "k" => (NativeBareComponents.partition (NativeSubatomZeroNames.graph es conn s j) (NativeSubatomZeroNames.zero es conn s j)).1
local notation "T" => Tree k (Slot es conn s j) Metric
local notation "orig" => NativeSubatomPhysicalForest.source es conn s j
local notation "compile" => NativeScaleMass.native C positive

def forest := (F).map compile

def level (t : T) := clocks (compile t)

def fee (id : Slot es conn s j) := NativeSubatomPhysicalEdges.length es conn s j ((orig).get id).1.id

theorem price (t : T) (mem : t∈F) (a : Link _ _ Metric) (seen : a∈t.links) :
    a.height.length=fee es conn s j a.id ∧ (a.height.length:ℝ)≤2*a.height.height := by
  obtain ⟨r,_,rfl⟩ := List.mem_map.mp mem
  refine ⟨?_,NativeSubatomPositiveProjection.payment es conn s j r a seen⟩
  rw [NativeSubatomPositiveProjection.actual] at seen
  obtain ⟨e,_,match_⟩ := NativeSubatomPositiveProjection.original _ _ _ _ _ seen
  rw [match_.2.2.1,match_.2.2.2.2]
  rfl

theorem aligned (t : T) (mem : t∈F) : Aligned t (level es conn s j C positive t) := NativeScaleDivergence.raw C positive t (NativeSubatomPositiveCertificate.ordered es conn s j t mem)

theorem route (t : T) (mem : t∈F) (e : Link _ _ ℝ) (used : e∈(level es conn s j C positive t).links) :
    Nonempty (NativeClockGaps.Route (OriginalSSSP.Graph es) ((pts).site e.tail) ((pts).site e.head) (fee es conn s j e.id)) ∧
      (fee es conn s j e.id:ℝ)<4*e.height := by
  obtain ⟨a,inside,l,r,id,_,hi⟩ := original (aligned es conn s j C positive t mem) e used
  obtain ⟨f,paid⟩ := price es conn s j t mem a inside
  rw [l,r,id,←f]
  exact ⟨⟨(NativeSubatomPositiveCertificate.leg es conn s j t mem a inside).path⟩,by linarith⟩

theorem size : ((F).flatMap Tree.links).length≤4*n+n := by
  have cards : k≤4*n+n := by
    have inject : Function.Injective (NativeSubatomPositiveRoutes.rep es conn s j) := fun a b eq =>
      (NativeSubatomPositiveRoutes.owner es conn s j a).symm.trans ((congrArg (NativeSubatomZeroNames.cell es conn s j) eq).trans (NativeSubatomPositiveRoutes.owner es conn s j b))
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective _ inject
  have bound := volume (F)
  rw [(NativeSubatomPositiveCertificate.partition es conn s j).length_eq,List.length_finRange] at bound
  exact bound.trans cards

theorem charged : (((forest es conn s j C positive).map (NativeScaleClocks.allowance none)).sum≤(3+12*(C:ℝ))*(4*n+n)) ∧
    (((forest es conn s j C positive).map (fun t => ((NativeScaleSetup.growWork t+NativeScaleSetup.downWork t:Nat):ℝ))).sum≤(3+96*(C:ℝ))*(4*n+n)) := by
  have count : (((F).flatMap Tree.links).length:ℝ)≤4*n+n := by exact_mod_cast size es conn s j
  simp only [forest,List.map_map]
  constructor
  · refine (total _ _ F ?_).trans (mul_le_mul_of_nonneg_left count (by positivity))
    intro t mem
    obtain ⟨b,h,rfl⟩ := List.mem_map.mp mem
    exact NativeSubatomPositiveProjection.reserve es conn s j C positive b h
  · refine (total _ _ F ?_).trans (mul_le_mul_of_nonneg_left count (by positivity))
    intro t mem
    obtain ⟨b,h,rfl⟩ := List.mem_map.mp mem
    exact NativeSubatomPositiveProjection.setup es conn s j C positive b h

end UndirectedSSSP.NativeSubatomScaleSource
