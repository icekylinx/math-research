import NativeGraftCombinedRoster
import NativeOuterMetric
import NativeCertificateMetricCache

/-! Physical link charges in the complete grafted certificate are
bounded by their own capped clock height. Positive outer joins retain
the actual original connecting record and inner joins retain the actual
selected and host-corrected center connection. -/
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 2200000
namespace UndirectedSSSP.NativeGraftCombinedMetric
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeShadowSeeds (seed back)
open NativeVariableCenters (Prepared)
open NativeAtomBank (Bank Entry)
open NativeGraftCombinedNames (Count)
open NativeGraftInnerSources (Shape old)
open NativeMergeHierarchy (Tree Link)
open NativeRecordLegs (Outer)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s} {q : mask.Quotient}
  {limit : Nat} {p : Prepared q (seed q limit) (back q limit)} {index : NativeAtomCapIndex.Compiled q limit}
  {ε : ℝ≥0} (b : Bank q limit p index ε)
local notation "raw" => NativeIntegerRouting.state (NativeShadowMerge.records q limit)
local notation "G" => NativeSelectedPaths.graph q.numerical
local notation "pts" => NativeGraftCombinedNames.points q
local notation "state" => NativeGraftCombinedRoster.state b
local notation "parts" => NativeGraftCombinedForest.forest b

def Bounded (ε : ℝ≥0) (t : Shape q) :=
  ∀f∈t.links,0≤f.height ∧ (f.id:ℝ)≤(335/(ε:ℝ))*f.height

theorem inner (e : Entry q limit p index ε) : Bounded ε (NativeGraftInnerSources.shape e) := by
  intro f h
  rw [NativeGraftInnerSources.shape,NativeGraftSourceMap.links] at h
  obtain ⟨l,mem,rfl⟩ := List.mem_map.mp h
  have val := NativeLocalShoulders.nonnegative e.out.base.cache (NativeAtomRoot.stored _) mem
  refine ⟨val,?_⟩
  change (NativeGraftAtomRouter.fee e l:ℝ)≤335/(ε:ℝ)*NativeAtomReserves.fee e l
  have lower := val.trans (min_le_left _ _)
  simp [NativeGraftAtomRouter.fee,NativeAtomReserves.fee,Real.coe_toNNReal _ lower]

theorem pocket (z : Outer q) : Bounded ε (NativeGraftCombinedPockets.build b z) := by
  unfold NativeGraftCombinedPockets.build
  split
  · intro f mem
    rw [NativeGraftCombinedPockets.residual,NativeGraftSourceMap.links] at mem
    obtain ⟨l,_,rfl⟩ := List.mem_map.mp mem
    change 0≤(0:ℝ) ∧ ((0:ℝ≥0):ℝ)≤335/(ε:ℝ)*0
    simp
  · exact inner _

theorem subtree (eps : 0<ε) (t : Outer q) (prices : ∀e∈t.links,e.height≠0 →
    0<NativeShadowFinish.price q limit e.height ∧ NativeRecordLegs.cost q e.id≤2*NativeShadowFinish.price q limit e.height) :
    Bounded ε (NativeGraftCombinedForest.tree b t) := by
  induction t with
  | leaf x => exact pocket b (.leaf x)
  | join l e r il ir =>
    by_cases zero : e.height=0
    · rw [NativeGraftCombinedForest.tree,ite_eq_left zero];exact pocket b _
    · rw [NativeGraftCombinedForest.tree,ite_eq_right zero]
      intro f mem
      rcases List.mem_cons.mp mem with rfl|below
      · change 0≤NativeBufferedWidths.width index ε e.height ∧ (NativeRecordLegs.cost q e.id:ℝ)≤335/(ε:ℝ)*NativeBufferedWidths.width index ε e.height
        rw [NativeBufferedWidths.width_eq index ε _ zero]
        obtain ⟨pos,upper⟩ := prices e List.mem_cons_self zero
        have fee : (NativeRecordLegs.cost q e.id:ℝ)≤2*(NativeShadowFinish.price q limit e.height:ℝ) := by exact_mod_cast upper
        have live : (0:ℝ)<(ε:ℝ) := by exact_mod_cast eps
        have h : (0:ℝ)<(NativeShadowFinish.price q limit e.height:ℝ) := by exact_mod_cast pos
        refine ⟨by positivity,fee.trans ?_⟩
        field_simp
        nlinarith [mul_pos h live]
      · rcases List.mem_append.mp below with left|right
        · exact il (fun z hz => prices z (List.mem_cons_of_mem _ (List.mem_append_left _ hz))) f left
        · exact ir (fun z hz => prices z (List.mem_cons_of_mem _ (List.mem_append_right _ hz))) f right

theorem priced (eps : 0<ε) {r t} (held : (state).trees.get r=some t) {f} (atF : f∈t.links) :
    0≤f.height ∧ (f.id:ℝ)≤(335/(ε:ℝ))*f.height := by
  obtain ⟨atT,_⟩ := (NativeGraftCombinedRoster.stored b eps r t).mp held
  rcases List.mem_append.mp atT with built|extra
  · obtain ⟨u,seen,rfl⟩ := List.mem_map.mp built
    obtain ⟨k,read⟩ := (NativeMergeHierarchy.mem_forest _ _).mp seen
    apply subtree b eps u _ f atF
    intro e atE live
    have bound := NativeOuterMetric.physical q limit k u read e atE (Nat.pos_of_ne_zero live)
    exact ⟨bound.1,bound.2.2⟩
  · obtain ⟨_,_,rfl⟩ := List.mem_map.mp extra
    cases atF

theorem physical (eps : 0<ε) {r t} (held : (state).trees.get r=some t) {f} (atF : f∈t.links) :
    ∃leg : NativeClockGaps.Leg G pts f.tail f.head,leg.cost≤(f.id:ℝ) := by
  obtain ⟨atT,_⟩ := (NativeGraftCombinedRoster.stored b eps r t).mp held
  rcases List.mem_append.mp atT with built|extra
  · obtain ⟨u,seen,rfl⟩ := List.mem_map.mp built
    obtain ⟨k,read⟩ := (NativeMergeHierarchy.mem_forest _ _).mp seen
    exact (NativeGraftCombinedForest.actual b eps k u read).edge f atF
  · obtain ⟨_,_,rfl⟩ := List.mem_map.mp extra
    cases atF

def legs (eps : 0<ε) : NativeCertificateOrder.Edges (state) G pts := fun _ _ stored _ h =>
  Classical.choose (physical b eps stored h)
def query (eps : 0<ε) := NativeCertificateMetricCache.query (state) (NativeGraftCombinedRoster.valid b eps) (fun e => e.id)
def order := (NativePhysicalPreorder.run (state)).sites

theorem permutation (eps : 0<ε) : (order b).Perm (List.finRange (Count q)) :=
  NativePhysicalPreorder.partition (state) (NativeGraftCombinedRoster.valid b eps) (legs b eps)

end UndirectedSSSP.NativeGraftCombinedMetric
