import NativeMemoryCopies
import NativeGroupedSolve
import NativeShellBudgets

/-! Numerical payments at actual body radii, cached envelopes and selected
memory bottoms. Clipped clock widths fit the corresponding change of key. -/
noncomputable section
namespace UndirectedSSSP.NativeMemoryPriceBounds
open scoped NNReal
open NativeBodyMemory (radius)
open PhysicalPrices (passive EnvelopePair)
open MemoryBands (Band advance)

theorem regular {d x y w a b m n : ℝ} (env : EnvelopePair x y a b)
    (lip : y≤x+w) (back : x≤y+w) (dest : n=m ∨ n≤y) :
    13*(w+x-y)/16≤passive (d+w) y b n-passive d x a m ∧
    (y≤x → w≤passive (d+w) y b n-passive d x a m) := by
  have h := PhysicalPrices.passive_same (d:=d) (m:=m) env lip back
  have cap : passive (d+w) y b m≤passive (d+w) y b n := by
    rcases dest with rfl|native
    · rfl
    · unfold passive
      rw [PhysicalPrices.native_debt native]
      linarith [PhysicalPrices.debt_nonneg m y]
  exact ⟨by linarith [h.1],fun le => by linarith [h.2 le]⟩

theorem base_cap {x y w δ ε : ℝ} (xn : 0≤x) (yn : 0≤y) (wn : 0≤w)
    (dc : δ≤1/786432) (ec : ε≤1/65536) :
    max (δ*(w+x+y)) (max (2*ε*x) (2*ε*y))≤max ((w+x+y)/786432) (max (2*x/65536) (2*y/65536)) := by
  apply max_le_max
  · linarith only [mul_le_mul_of_nonneg_right dc (add_nonneg (add_nonneg wn xn) yn)]
  · exact max_le_max (by linarith only [mul_le_mul_of_nonneg_right ec xn])
      (by linarith only [mul_le_mul_of_nonneg_right ec yn])

theorem long_cap {x y w : ℝ} (xn : 0≤x) (_yn : 0≤y) (large : 4*max x y<w) :
    max ((w+x+y)/786432) (max (2*x/65536) (2*y/65536))≤13*(w+x-y)/16 := by
  have a := le_max_left x y
  have b := le_max_right x y
  exact max_le (by linarith) (max_le (by linarith) (by linarith))

theorem short_cap {x y w m : ℝ} (pos : 0<m) (atX : x<2*m) (atY : 2*y≤m) (short : w≤4*max x y) :
    max ((w+x+y)/786432) (max (2*x/65536) (2*y/65536))≤m/16 := by
  have bound : max x y≤2*m := max_le atX.le (by linarith)
  exact max_le (by linarith) (max_le (by linarith) (by linarith))

open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (Parameters geometry)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s}
  (q : mask.Quotient) (p : Parameters)
local notation "G" => geometry q p
local notation "T" => NativeRoles.table G
local notation "M" => NativeBodyMemory.fromGeometry G
local notation "E" => HardeningPipeline.edges q.numerical

abbrev envelope (v : Fin q.addresses.size) := ((T).get v).envelope.a.eval

theorem envelope_pair (x y : Fin q.addresses.size) (j : Fin (geometry q p).bodyCount)
    (ox : (G).owner.get x=some j) (oy : (G).owner.get y=some j) :
    EnvelopePair (radius G x) (radius G y) (envelope q p x) (envelope q p y) := by
  constructor
  · intro le
    have h := (NativeShellBudgets.body_envelopes_mono_lipschitz G x y j ox oy (by exact_mod_cast le)).1
    exact ⟨h.1,sub_le_iff_le_add'.mpr h.2⟩
  · intro le
    have h := (NativeShellBudgets.body_envelopes_mono_lipschitz G y x j oy ox (by exact_mod_cast le)).1
    exact ⟨h.1,sub_le_iff_le_add'.mpr h.2⟩

theorem directed (r : NativeRoles.Operation E) :
    radius G r.head.site≤radius G r.tail.site+((E).get r.id).weight ∧
    radius G r.tail.site≤radius G r.head.site+((E).get r.id).weight :=
  ⟨by exact_mod_cast NativeShortestDependencies.radius_le_of_edge G r.original.reverse,
    by exact_mod_cast NativeShortestDependencies.radius_le_of_edge G r.original⟩

theorem cached {c : Nat} (a : NativeCopiedRows.Copy q.addresses.size (2*c)) (d : ℝ≥0)
    (virt : a.role.role.real=false) (b : Band ℝ) (read : NativeMemoryCopies.read M a=some (some b)) :
    NativeCopiedRows.adjust T (NativeMemoryCopies.bottom M) a d=
      passive d (radius G a.site) (envelope q p a.site) b.bottom := by
  have atRadius : (((T).get a.site).radius:ℝ)=radius G a.site := by rw [NativeRoles.table_read]; rfl
  have val : NativeMemoryCopies.bottom M a=b.bottom := by simp [NativeMemoryCopies.bottom,read]
  cases role : a.role.role <;> simp only [NativeRoles.Role.real,role] at virt <;>
    first | contradiction | simp [NativeCopiedRows.adjust,NativeRoles.adjusted,role,val,envelope,atRadius,NativeCopiedRows.Copy.site] at *

end UndirectedSSSP.NativeMemoryPriceBounds
