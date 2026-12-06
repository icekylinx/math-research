import NativeShortMesh
import NativeStemPrices

/-! The §7.3 top near test. Each stored site pair consists of its rounded
positive coordinate and its own precomputed two-wide-octave shift.
Both come from shared short-component arrays using the same integer
rank. The broad padding is charged only to actual paid components. -/
noncomputable section
namespace UndirectedSSSP.NativeRoundedWide
open scoped NNReal BigOperators
open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (geometry positive)
open NativeRadialCompiler (referenceGraph parameters radial budgets)
open NativeShellLinks (envelope)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s} (q : mask.Quotient)
set_option quotPrecheck false
local notation "N" => q.addresses.size
local notation "K" => (parameters N).block
local notation "I" => NativeShortMesh.mesh q
local notation "id" => NativeShortCodes.address q
def exponent (n : Nat) := 40+7*(parameters n).block
def padding (n : Nat) := 2*exponent n+3

def data : Vector (ℝ≥0 × ℝ≥0) N :=
  let grid := NativePaddedGrids.grids (I) (padding N)
  let part := (NativeNearComponents.parts (I)).2.owner
  let level := NativePaddedGrids.positions (I) (padding N)
  let z := (budgets q).prices.envelope
  Vector.ofFn (fun x =>
    if 0<z.get x then
      let a := id (.wide x)
      let xs := grid.get (part.get a)
      let loc := (level.get a).1
      ((xs[loc]?).getD 0,(xs[loc+2*exponent N]?).getD 0)
    else (0,0))

abbrev W (x : Fin N) := ((data q).get x).1
abbrev high (x : Fin N) := ((data q).get x).2

private theorem both (x : Fin N) :
    (0<envelope q x → 0<W q x ∧ W q x≤envelope q x ∧ envelope q x<2*W q x) ∧
    (envelope q x=0 → W q x=0) ∧ high q x=((2:ℝ≥0)^exponent N)^2*W q x := by
  let a := id (.wide x)
  have read : (data q).get x=(if 0<envelope q x then
    let xs := (NativePaddedGrids.grids (I) (padding N)).get (NativeNearComponents.block (I) a)
    let i := ((NativePaddedGrids.positions (I) (padding N)).get a).1
    ((xs[i]?).getD 0,(xs[i+2*exponent N]?).getD 0) else (0,0)) := Vector.getElem_ofFn _
  by_cases positive : 0<envelope q x
  · have fit := NativeShortMesh.envelope_at q x positive
    change NativeNearComponents.r (I) a=envelope q x at fit
    have live : 0<NativeNearComponents.r (I) a := positive.trans_eq fit.symm
    have open_ (j : Nat) : (NativePaddedGrids.scaled (I) (padding N) j).get a=
        (((NativePaddedGrids.grids (I) (padding N)).get (NativeNearComponents.block (I) a))[((NativePaddedGrids.positions (I) (padding N)).get a).1+j]?).getD 0 := by
      have s : (NativePaddedGrids.scaled (I) (padding N) j).get a=(if 0<NativeNearComponents.r (I) a then _ else 0) := Vector.getElem_ofFn _
      exact s.trans (ite_eq_left live)
    have w : W q x=(NativePaddedGrids.scaled (I) (padding N) 0).get a := by
      rw [open_]; simp only [W,read,ite_eq_left positive,Nat.add_zero]
    have right : high q x=(NativePaddedGrids.scaled (I) (padding N) (2*exponent N)).get a := by rw [open_]; simp only [high,read,ite_eq_left positive]
    have bracket := NativePaddedGrids.rounded (I) (padding N) (NativeShortMesh.positive_exponent q) a live
    rw [←w,fit] at bracket
    have shift := NativePaddedGrids.scale (I) (padding N) (NativeShortMesh.positive_exponent q) a (j:=2*exponent N) (by unfold padding; omega)
    rw [←w,←right,Nat.mul_comm 2,pow_mul] at shift
    exact ⟨fun _ => bracket,fun zero => (positive.ne' zero).elim,shift⟩
  · have blank : (data q).get x=(0,0) := read.trans (ite_eq_right positive)
    refine ⟨fun p => (positive p).elim,fun _ => congrArg Prod.fst blank,?_⟩
    simp only [high,W,blank,mul_zero]

theorem bracket (x : Fin N) : W q x≤envelope q x ∧ envelope q x≤2*W q x := by
  by_cases pos : 0<envelope q x
  · have br := (both q x).1 pos
    exact ⟨br.2.1,br.2.2.le⟩
  · have z : envelope q x=0 := (le_of_not_gt pos).antisymm zero_le
    rw [(both q x).2.1 z,z,mul_zero]; exact ⟨le_rfl,le_rfl⟩

theorem rounded (x : Fin N) (positive : 0<envelope q x) :
    0<W q x ∧ W q x≤envelope q x ∧ envelope q x<2*W q x := (both q x).1 positive

theorem shifted (x : Fin N) : high q x=((2:ℝ≥0)^exponent N)^2*W q x := (both q x).2.2

def compare (d : Vector (ℝ≥0 × ℝ≥0) n) (x y : Fin n) :=
  let a := d.get x
  let b := d.get y
  decide (0<a.1 ∧ 0<b.1 ∧ a.1≤b.2 ∧ b.1≤a.2)

theorem near (x y : Fin N) : compare (data q) x y=true ↔ NativeGrid.joined (W q) (2^exponent N) x y := by
  change decide (0<W q x ∧ 0<W q y ∧ W q x≤high q y ∧ W q y≤high q x)=true ↔ _
  rw [decide_eq_true_eq,shifted,shifted]
  rfl

theorem work : (∑a : NativeNearComponents.Block (I),NativePaddedGrids.width (I) (padding N) a)≤
    (N+2)*(72000+90*Accounting.L N) := by
  rw [NativePaddedGrids.additions]
  have size := NativeShortCodes.cells q
  have roots := (Nat.mul_le_mul_right K (NativeShortMesh.positive_count q)).trans (NativeShortProgram.startup q)
  have nonzero := (parameters N).blockPositive
  have price : padding N≤97*K := by unfold padding exponent; omega
  have broad := (Nat.mul_le_mul_left (NativePaddedGrids.positives (I)).card price).trans_eq (by ring :
    (NativePaddedGrids.positives (I)).card*(97*K)=97*((NativePaddedGrids.positives (I)).card*K))
  have cost := broad.trans (Nat.mul_le_mul_left 97 roots)
  have narrow := Nat.mul_le_mul_right (NativeShortMesh.exponent N) (Nat.mul_le_mul_left 2 size)
  change 2*NativeShortCodes.size q*(NativeShortMesh.exponent N)+(NativePaddedGrids.positives (I)).card*padding N≤_
  calc
    _ ≤ 2*(45*(N+2))*(NativeShortMesh.exponent N)+97*(702*(N+2)) := Nat.add_le_add narrow cost
    _ ≤ _ := by unfold NativeShortMesh.exponent; ring_nf; omega

theorem no_peak (site : Nat → Fin N) (factor : ℝ) (nonneg : 0≤factor) {length : Nat}
    (peak : MultiGrid.NoPeak (fun j => (envelope q (site j):ℝ)) factor length) :
    MultiGrid.NoPeak (fun j => (W q (site j):ℝ)) (2*factor) length := by
  intro i j u ab bc endAt
  have upper (v : Nat) : (envelope q (site v):ℝ)≤2*(W q (site v):ℝ) := by exact_mod_cast (bracket q (site v)).2
  have low : (W q (site j):ℝ)≤(envelope q (site j):ℝ) := by exact_mod_cast (bracket q (site j)).1
  have ends : max (envelope q (site i):ℝ) (envelope q (site u):ℝ) ≤ 2*max (W q (site i):ℝ) (W q (site u):ℝ) :=
    max_le ((upper i).trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)))
      ((upper u).trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)))
  exact (low.trans (peak i j u ab bc endAt)).trans ((mul_le_mul_of_nonneg_left ends nonneg).trans_eq (by ring))

theorem own_seed (x : Fin N) :
    let b := budgets q
    let s := NativeShellBudgets.siteInput (NativeRoles.table (geometry q (parameters N))) b.base b.prices x
    s.arm+s.base≤s.envelope := by
  let cache := NativeRoles.table (geometry q (parameters N))
  let ar := ReferenceFineScales.prices (referenceGraph q) (radial N).eta (positive q) K (parameters N).blockPositive
  let f := NativeShellBudgets.baseTable cache
  let net := NativeRadialEnvelope.links (HardeningPipeline.edges q.numerical) cache (radial N) (NativeRadialCompiler.detours q)
  let seed := NativeRadialEnvelope.seeds cache ar.get f
  let win := NativeRadialSCC.winners net seed
  have hb := (NativeRadialSCC.winners_exact net seed x).2 x (.nil _)
  change ar.get (cache.get x).host+f.get x≤(Vector.ofFn (fun v => seed.get (win.get v))).get x
  rw [show (Vector.ofFn _).get x=seed.get (win.get x) from Vector.getElem_ofFn x.isLt]
  exact (NativeRadialEnvelope.seeds_get cache ar.get f x).symm.le.trans hb

theorem star (x : Fin N) : ((budgets q).sites.get x).rStar≤2*W q x := by
  let b := budgets q
  let cache := NativeRoles.table (geometry q (parameters N))
  let s := NativeShellBudgets.siteInput cache b.base b.prices x
  have same : b.sites.get x=NativeShellBudgets.coordinates (NativeRadialCompiler.distortion N) s := Vector.getElem_ofFn x.isLt
  have seed : s.arm+s.base≤s.envelope := own_seed q x
  have fine := (ReferenceFineScales.approximates (referenceGraph q) (radial N).eta (positive q) K (parameters N).blockPositive (cache.get x).host).1
  have arm : s.bottleneck≤s.arm := (NativeStemPrices.coarse_bounds q (cache.get x).host).1.trans fine
  change (b.sites.get x).rStar≤_
  rw [same]
  apply le_trans _ (bracket q x).2
  exact max_le (arm.trans ((le_add_right le_rfl).trans seed)) (NativeShellBudgets.g_le_envelope _ s seed)

end UndirectedSSSP.NativeRoundedWide
