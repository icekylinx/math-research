import NativeGatePopulation

/-! A linear bound for constructing the actual shared grid, including
window endpoint sorting, merged interval comparisons, and doubling.
The inflated integer width is used solely in the proof of the bound. -/
noncomputable section
namespace UndirectedSSSP.NativeGateBuildCost
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeGatePopulation (large live)
open NativeGateNames (batch)
open Accounting (bits bits_pos bits_le)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s} (q : mask.Quotient)
set_option quotPrecheck false
local notation "N" => q.addresses.size
local notation "out" => NativeRadialCompiler.referenceGraph q
local notation "P" => (out).selection.pivots.length
local notation "limit" => ReferencePivots.cap N

def population := max P (min N (large q limit).card)
def width := CoarseDictionary.width (population q) ((batch q).count+N)

theorem population_le : population q≤N :=
  max_le (ReferenceDictionaryCost.pivots_le_original out) (min_le_left _ _)

theorem large_population : (large q limit).card≤32*population q := by
  have all : (large q limit).card≤32*N := by
    have size : (large q limit).card≤NativeShadowGeometry.blocks q := by
      simpa only [Fintype.card_fin] using Finset.card_le_univ (large q limit)
    have blocks := NativeShadowSeeds.block_count q
    omega
  rcases le_total N (large q limit).card with small | big
  · have cap : N≤population q := (min_eq_left small).symm ▸ le_max_right P (min N (large q limit).card)
    exact all.trans (Nat.mul_le_mul_left _ cap)
  · have cap : (large q limit).card≤population q := (min_eq_right big).symm ▸ le_max_right P (min N (large q limit).card)
    omega

theorem population_sparse : population q≤49*(1+N/limit) := by
  have positive : 0<limit := Nat.pow_pos (bits_pos _)
  have large : (large q limit).card≤32*(1+N/limit) := by
    have ceiling := Nat.mul_lt_mul_of_pos_left (Nat.lt_mul_div_succ N positive) (by decide : 0<32)
    have combined := (NativeGatePopulation.large_mass q limit).trans_lt ceiling
    have cap : (large q limit).card*limit<(32*(1+N/limit))*limit := by
      exact combined.trans_eq (by ring)
    exact (Nat.lt_of_mul_lt_mul_right cap).le
  exact max_le ((out).pivot_bound.trans (by omega))
    ((min_le_right N _).trans (large.trans (by omega)))

theorem width_positive : 1≤width q := Nat.succ_le_succ (Nat.zero_le _)

theorem original_width : NativeGatePopulation.width q≤width q := by
  have p : P≤population q := le_max_left _ _
  exact LocalCosts.bits_mono (by omega)

theorem original_bits : bits (N+2)≤width q := LocalCosts.bits_mono (by omega)

theorem height : NativeGateHeight.height q≤418*width q := by
  have branch : NativeGateHeight.branchBits N≤bits (N+2) := bits_le (bits_pos _)
  have third : Accounting.T N≤bits (N+2) :=
    (bits_le (Accounting.iter_pos 2 N)).trans (bits_le (Accounting.iter_pos 1 N))
  have block := (Accounting.block_bounds N).2
  have oldpos : 0<NativeGatePopulation.width q := Nat.zero_lt_succ _
  have dict : NativeGateHeight.dictionaryBits q≤width q :=
    (bits_le oldpos).trans (original_width q)
  have low := original_bits q
  have one := width_positive q
  rw [NativeGateHeight.height_formula]
  unfold NativeWideRows.exponent
  change 60+4*(40+7*Accounting.blockSize N)+2*Accounting.blockSize N+
    128*NativeGateHeight.branchBits N+10*NativeGateHeight.dictionaryBits q≤_
  omega

theorem live_population : (live q limit).length≤47*(population q+1)*width q := by
  have base := NativeGatePopulation.population q limit
  have slots := NativeGatePopulation.slots_bound q
  have cuts := NativeGatePopulation.cuts q
  have p : P≤population q := le_max_left _ _
  have large := large_population q
  have widthBound := original_width q
  have one := width_positive q
  have coarse : 2*NativeGateNames.slots q≤14*population q*width q := by
    calc
      _ ≤ 2*(P*(7*NativeGatePopulation.width q)) := Nat.mul_le_mul_left _ slots
      _ ≤ 2*(population q*(7*width q)) := by gcongr
      _ = _ := by ring
  have ready : (live q limit).length≤14*population q*width q+33*population q := by omega
  have scaled : 33*population q≤33*population q*width q := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left (33*population q) one
  calc
    _ ≤ 47*population q*width q := (ready.trans (Nat.add_le_add_left scaled _)).trans_eq (by ring)
    _ ≤ _ := by gcongr; omega

theorem fits : (live q limit).length≤2^(7*width q) := by
  have pow : N+2<2^bits (N+2) := Nat.lt_log2_self
  have edge : 33*N<2^(bits (N+2)+6) := by
    calc
      _ < 64*(N+2) := by omega
      _ < 64*2^bits (N+2) := Nat.mul_lt_mul_of_pos_left pow (by decide)
      _ = _ := by rw [pow_add]; norm_num; ring
  have size := NativeGatePopulation.live_count q limit
  have budget : bits (N+2)+6≤7*width q := by have := original_bits q; have := width_positive q; omega
  exact size.trans (edge.le.trans (Nat.pow_le_pow_right (by decide) budget))

theorem polynomial : (population q+1)*width q^2≤(64*5066)*(q.packed.size+N+2) := by
  have bounded := GlobalCost.coarse_power_work N ((batch q).count+N) (population q) 49 2
    (population_le q) (by decide) (by decide) (population_sparse q)
  change (population q+1)*width q^2≤5066*((batch q).count+N+N+2) at bounded
  have jobs := ReferenceDictionaryCost.jobs_le_original out (NativeRadialCompiler.parameters N).guard
    rfl (NativeGroupedSolve.positive q)
  have linear : (batch q).count+N+N+2≤64*(q.packed.size+N+2) := by
    change (batch q).count≤64*q.packed.size+N at jobs
    omega
  exact bounded.trans ((Nat.mul_le_mul_left 5066 linear).trans_eq (by ring))

abbrev coefficient : Nat := 60160*(64*5066)

theorem comparisons : NativeGatePriceIndex.buildComparisons (NativeGateHeight.height q)
    (NativeGateCatalog.catalog q limit)≤coefficient*(q.packed.size+N+2) := by
  have actual := NativeGatePriceIndex.buildComparisons_le (NativeGateHeight.height q)
    (NativeGateCatalog.catalog q limit) (7*width q) (fits q)
  have factor : 2*(7*width q)+3*NativeGateHeight.height q+12≤1280*width q := by
    have := height q
    have := width_positive q
    omega
  calc
    _ ≤ (1280*width q)*(47*(population q+1)*width q) :=
      actual.trans (Nat.mul_le_mul factor (live_population q))
    _ = 60160*((population q+1)*width q^2) := by ring
    _ ≤ _ := (Nat.mul_le_mul_left 60160 (polynomial q)).trans_eq (by ring)

theorem grid_size : (NativeGateIndex.table q limit).values.size≤coefficient*(q.packed.size+N+2) := by
  have actual := NativeGatePriceIndex.build_size (NativeGateHeight.height q) (NativeGateCatalog.catalog q limit)
  have factor : NativeGateHeight.height q+3≤1280*width q := by
    have := height q
    have := width_positive q
    omega
  change (NativeGatePriceIndex.build (NativeGateHeight.height q) (NativeGateCatalog.catalog q limit)).values.toArray.size≤_
  rw [List.size_toArray]
  calc
    _ ≤ (1280*width q)*(47*(population q+1)*width q) :=
      actual.trans (Nat.mul_le_mul factor (live_population q))
    _ = 60160*((population q+1)*width q^2) := by ring
    _ ≤ _ := (Nat.mul_le_mul_left 60160 (polynomial q)).trans_eq (by ring)

end UndirectedSSSP.NativeGateBuildCost
