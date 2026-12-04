import NativeBroadProgram

/-! Work of the wide-shell index after receiving the named short-price
forest. The count includes materialized doublings, per-row near tests,
short and crossing graph visits, and the actual predecessor and origin
translation comparisons. -/
noncomputable section
namespace UndirectedSSSP.NativeBroadLedger
open scoped NNReal BigOperators
open ExecutableFrontend (InputEdges SourceMask)
open NativeBroadSites (packed)
open NativeBroadRows (Row)
variable {n m h : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s} (q : mask.Quotient)
variable (bank : Vector (Row q.addresses.size) h)
set_option quotPrecheck false
local notation "N" => q.addresses.size
local notation "V" => NativeShortCodes.size q
local notation "S" => NativeShortMesh.exponent N
local notation "E" => (NativeShortForest.rows q).length
local notation "I" => NativeShortMesh.mesh q
local notation "P" => (packed q).size
local notation "J" => 2*NativeRoundedWide.exponent N
local notation "K" => (NativeRadialCompiler.parameters N).block
local notation "G" => NativeBroadTables.input q bank

def shortWork :=
  let visit := NativeShellDiscovery.trace (I)
  let pad := NativeRoundedWide.padding N
  let pos := NativePaddedGrids.positions (I) pad
  (2*V)*S+(2*V)*S+4*E+NativeRadialSCC.traversalWork (NativeNearComponents.links (I))+
    visit.pops+visit.scans+visit.comparisons+(∑x : Fin V,(pos.get x).2)+
    (∑c : NativeNearComponents.Block (I),NativePaddedGrids.width (I) pad c)

def wideWork :=
  let visit := NativeBroadProgram.trace q bank
  4*h+NativeRadialSCC.traversalWork (NativeBroadRows.links q bank)+
    (∑c : NativeClassSpans.Block (G),((NativeClassSpans.height (G)).get c+1))+
    visit.pops+visit.scans+visit.comparisons

theorem paid : P*(J)≤65988*(N+2) := by
  have starts := (NativeBroadSites.count q).trans (NativeShortMesh.positive_count q)
  have budget := (Nat.mul_le_mul_right K starts).trans (NativeShortProgram.startup q)
  have nz := (NativeRadialCompiler.parameters N).blockPositive
  have jump : (J)≤94*K := by unfold NativeRoundedWide.exponent; omega
  calc
    _ ≤ P*(94*K) := Nat.mul_le_mul_left _ jump
    _ = 94*(P*K) := by ring
    _ ≤ 94*(702*(N+2)) := Nat.mul_le_mul_left 94 budget
    _ = _ := by ring

theorem search : (∑x : Fin V,((NativePaddedGrids.positions (I) (NativeRoundedWide.padding N)).get x).2)≤V*S := by
  have bits : DyadicTable.bits S≤S := by
    have nz : S≠0 := by unfold NativeShortMesh.exponent; omega
    have lt := (Nat.log2_lt nz).mpr (Nat.lt_two_pow_self (n:=S))
    simp [DyadicTable.bits,nz]; omega
  calc
    _ ≤ ∑_ : Fin V,S := Finset.sum_le_sum (fun x _ => (NativePaddedGrids.search_work (I) _ x).trans bits)
    _ = _ := by simp

theorem short_bound : shortWork q≤(N+2)*(79000+320*Accounting.L N) := by
  have g := NativeNearComponents.graph_work (I)
  have tr := NativeShellDiscovery.work (I)
  have e := NativeShortForest.size q
  have v := NativeShortCodes.cells q
  have s := search q
  have fill := NativeRoundedWide.work q
  have product := Nat.mul_le_mul_right S v
  unfold shortWork
  change _≤(N+2)*(79000+320*Accounting.L N)
  have bound : 2*V*S+2*V*S+4*E+NativeRadialSCC.traversalWork (NativeNearComponents.links (I))+
      (NativeShellDiscovery.trace (I)).pops+(NativeShellDiscovery.trace (I)).scans+(NativeShellDiscovery.trace (I)).comparisons+
      (∑x : Fin V,((NativePaddedGrids.positions (I) (NativeRoundedWide.padding N)).get x).2)+
      (∑c : NativeNearComponents.Block (I),NativePaddedGrids.width (I) (NativeRoundedWide.padding N) c) ≤
      5*(V*S)+12*E+10*V+(N+2)*(72000+90*Accounting.L N) := by
    have ⟨p,scan,cmp⟩ := tr
    change _≤V+2*E at p
    change _≤2*E at scan
    change _≤3*V at cmp
    change _≤4*E+6*V at g
    rw [Nat.mul_assoc]
    omega
  apply bound.trans
  calc
    _ ≤ 5*(45*(N+2)*S)+12*(5*N)+10*(45*(N+2))+(N+2)*(72000+90*Accounting.L N) := Nat.add_le_add_right
      (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ product) (Nat.mul_le_mul_left _ e)) (Nat.mul_le_mul_left _ v)) _
    _ ≤ _ := by unfold NativeShortMesh.exponent; ring_nf; omega

theorem wide_bound : wideWork q bank≤12*h+(N+2)*(202000+90*Accounting.L N) := by
  have small := (packed q).size_le.trans (NativeShellDiscovery.count_le (I))
  have v := NativeShortCodes.cells q
  have paid := paid q
  have graph := NativeBroadRows.graph_work q bank
  have span := NativeBroadTables.additions q bank
  obtain ⟨p,scan,cmp⟩ := NativeBroadProgram.work q bank
  have keep := NativeBroadProgram.links q bank
  have trans := cmp.trans (Nat.mul_le_mul_left (2*(J)) (keep.trans (Nat.sub_le ..)))
  have shift : 2*(J)*P=2*(P*(J)) := by ring
  rw [shift] at trans
  have av : 2*V*(I).exponent=2*(V*S) := by change 2*V*S=_; ring
  rw [av,Nat.mul_succ P (J)] at span
  have total : wideWork q bank≤12*h+8*P+2*(V*S)+3*(P*(J)) := by unfold wideWork; dsimp only; omega
  apply total.trans
  calc
    _ ≤ 12*h+8*(45*(N+2))+2*(45*(N+2)*S)+3*(65988*(N+2)) :=
      Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left _ (small.trans v)) _)
        (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right S v))) (Nat.mul_le_mul_left _ paid)
    _ ≤ _ := by unfold NativeShortMesh.exponent; ring_nf; omega

theorem work : shortWork q+wideWork q bank≤12*h+(N+2)*(281000+410*Accounting.L N) := by
  exact (Nat.add_le_add (short_bound q) (wide_bound q bank)).trans_eq (by ring)

end UndirectedSSSP.NativeBroadLedger
