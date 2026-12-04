import NativeVariableGates
import NativeVariableCenters
import NativeShadowGroups

/-! Determine the actual contents of an outer zero bucket. Every
positive or infinite-gated atom occupies its own complete zero-cut
component. Shadows and zero-gated singleton states can share the
remaining zero components. -/

noncomputable section
set_option maxHeartbeats 2200000
set_option quotPrecheck false
namespace UndirectedSSSP.NativeZeroAtoms
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeShadowGeometry (Price)
open NativeShadowSeeds (input seed back)
open NativeShadowMerge (records number unnumber)
open NativeWideDefining (Vertex)
open NativeShadowQuotient (Node)
open NativeMergeHierarchy (Class)
open Bottleneck (Path)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s} (q : mask.Quotient) (limit : Nat)
local notation "states" => NativeVariableAtoms.state q (seed q limit) (back q limit)
local notation "cost" => ShadowCompiler.price (input q limit)
local notation "outer" => NativeIntegerRouting.state (records q limit)

private theorem threshold (xs : List ℝ≥0) : ∃u : ℝ≥0,0<u ∧ ∀x∈xs,x<u ↔ x=0 := by
  induction xs with
  | nil => exact ⟨1,by norm_num,by simp⟩
  | cons x xs ih =>
    obtain ⟨u,positive,prior⟩ := ih
    by_cases eq : x=0
    · exact ⟨u,positive,fun y seen => (List.mem_cons.mp seen).elim
        (fun same => by rw [same,eq];simp [positive]) (prior y)⟩
    · have xp : 0<x := lt_of_le_of_ne zero_le (Ne.symm eq)
      have up : 0<min u x := lt_min positive xp
      refine ⟨min u x,up,fun y seen => ⟨?_,fun vanishes => vanishes ▸ up⟩⟩
      intro below
      rcases List.mem_cons.mp seen with rfl|old
      · exact ((lt_irrefl _) (below.trans_le (min_le_right _ _))).elim
      · exact (prior y old).mp (below.trans_le (min_le_left _ _))

private def critical :=
  ((NativeShadowBuckets.sources q limit).map NativeBucketHierarchy.Source.price)++
    ((List.finRange _).filterMap (NativeShadowForest.gate q limit))

def cutoff := Classical.choose (threshold (critical q limit))

theorem cutoff_pos : 0<cutoff q limit := (Classical.choose_spec (threshold (critical q limit))).1

private theorem infinite (v : WithTop ℝ≥0) (empty : NativeShadowForest.finite v=none) : v=⊤ := by
  induction v using WithTop.recTopCoe <;> simp_all [NativeShadowForest.finite]

theorem gate (x : Vertex q) : cost x<(cutoff q limit:Price) ↔ cost x=0 := by
  have actual := NativeShadowSeeds.computed_at q limit x
  cases h : NativeShadowForest.gate q limit x with
  | none =>
    have top : cost x=⊤ := actual.symm.trans (infinite _ h)
    simp [top]
  | some value =>
    have same : cost x=(value:Price) := actual ▸ NativeShadowForest.finite_iff.mp h
    have mem : value∈critical q limit := List.mem_append_right _ (List.mem_filterMap.mpr ⟨x,List.mem_finRange x,h⟩)
    have exact_ := (Classical.choose_spec (threshold (critical q limit))).2 value mem
    simpa only [same,WithTop.coe_lt_coe,←WithTop.coe_zero,WithTop.coe_inj] using (show value<cutoff q limit ↔ value=0 from exact_)

theorem key (row : NativeShadowBuckets.Row q) (present : row∈NativeShadowBuckets.sources q limit) :
    NativeShadowBuckets.key q limit row<1 ↔ (row.price:Price)<(cutoff q limit:Price) := by
  have mem : row.price∈critical q limit := List.mem_append_left _ (List.mem_map.mpr ⟨row,present,rfl⟩)
  have eq := (Classical.choose_spec (threshold (critical q limit))).2 row.price mem
  rw [WithTop.coe_lt_coe,show row.price<cutoff q limit ↔ row.price=0 from eq]
  rcases NativeShadowBuckets.key_cases q limit row present with ⟨z,k⟩ | ⟨loc,_,k,_,_⟩
  · simp [k,z]
  · have positive : row.price≠0 := by
      intro z
      simp [NativeShadowBuckets.key,z] at k
    simp [k,positive]

private theorem classes (x y : Node q) :
    Class outer (·<1) (number q x) (number q y) ↔ Path (NativeShadowQuotient.Arc q limit (cutoff q limit)) x y := by
  change Class (NativeShadowMerge.build q limit) (·<1) (number q x) (number q y) ↔ _
  rw [NativeShadowMerge.build,NativeIntegerMerge.exact _ _ (NativeShadowMerge.levels_ascending q limit) _ (fun _ h => by omega)]
  let ev := NativeShadowQuotient.Arc q limit (cutoff q limit)
  have step := NativeShadowMerge.step q limit (cutoff q limit) (·<1) (by decide) (key q limit)
  constructor
  · intro given
    have lift {a b} (path : Path (NativeIntegerMerge.Step (NativeShadowMerge.levels q limit) (records q limit) (·<1)) a b) :
        Path ev (unnumber q a) (unnumber q b) := by
      induction path with
      | nil => exact .nil _
      | cons edge _ ih => exact .cons ((step _ _).mp (by simpa only [NativeShadowMerge.number_unnumber] using edge)) ih
    simpa only [NativeShadowMerge.unnumber_number] using lift given
  · intro given
    induction given with
    | nil => exact .nil _
    | cons edge rest ih => exact .cons ((step _ _).mpr edge) ih

variable {q limit} {r : Vertex q} {t : NativeVariableCertificates.Node q}
variable (read : (NativeVariableAtoms.state q (seed q limit) (back q limit)).trees.get r=some t)

include read in
private theorem member {x y : Vertex q} (atX : x∈t.leaves)
    (joined : Path (NativeVariableAtoms.Step q (seed q limit) (back q limit)) x y) : y∈t.leaves := by
  obtain ⟨a,u,atU,first,last⟩ := (NativeVariableAtoms.materialized q (seed q limit) (back q limit) x y).mp joined
  let valid := NativeMergeHierarchy.build_valid (NativeVariableAtoms.retained q (seed q limit) (back q limit))
  have ownX : NativeMergeHierarchy.owns states r x := by simp [NativeMergeHierarchy.owns,read,atX]
  have ownY : NativeMergeHierarchy.owns states a x := by simp [NativeMergeHierarchy.owns,atU,first]
  have eq := ((valid.cells _ _).mp ownY).symm.trans ((valid.cells _ _).mp ownX)
  subst a
  obtain rfl := Option.some.inj (atU.symm.trans read)
  exact last

include read in
theorem closed {x : Vertex q} (atX : x∈t.leaves) (nonzero : cost x≠0) (j : Node q) :
    Class outer (·<1) (number q (.inr x)) (number q j) ↔ ∃y∈t.leaves,j=.inr y := by
  rw [classes]
  have shut : ¬cost x<(cutoff q limit:Price) := fun low => nonzero ((gate q limit x).mp low)
  constructor
  · intro path
    have projection := NativeShadowQuotient.path_view q limit (cutoff q limit) path
    cases j with
    | inl shadow =>
      change ShadowCompiler.identify (input q limit) (cutoff q limit) x=.inl _ at projection
      rw [NativeShadowQuotient.identify_closed q limit _ shut] at projection
      cases projection
    | inr y =>
      change ShadowCompiler.identify (input q limit) (cutoff q limit) x=ShadowCompiler.identify (input q limit) (cutoff q limit) y at projection
      rw [NativeShadowQuotient.identify_closed q limit _ shut] at projection
      by_cases open_ : cost y<(cutoff q limit:Price)
      · rw [NativeShadowQuotient.identify_open q limit _ open_] at projection
        cases projection
      · rw [NativeShadowQuotient.identify_closed q limit _ open_] at projection
        have joined := (ThresholdComponents.components_iff (ShadowCompiler.atoms (input q limit)) x y).mp (Sum.inr.inj projection)
        exact ⟨y,member read atX joined,rfl⟩
  · rintro ⟨y,inside,rfl⟩
    have joined := (NativeVariableAtoms.materialized q (seed q limit) (back q limit) x y).mpr ⟨r,t,read,atX,inside⟩
    exact NativeShadowQuotient.atom_path q limit (cutoff q limit) joined

include read in
theorem nontrivial {x : Vertex q} (atX : x∈t.leaves) (many : 1<t.leaves.length) (j : Node q) :
    Class outer (·<1) (number q (.inr x)) (number q j) ↔ ∃y∈t.leaves,j=.inr y := by
  apply closed read atX _ j
  intro zero
  have single := NativeVariableGates.singleton q (seed q limit) (back q limit) read atX zero
  omega

end UndirectedSSSP.NativeZeroAtoms
