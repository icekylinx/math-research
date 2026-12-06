import NativeRadialStarts
import NativeStemNames

/-! The fine arm and SCC envelope retain names for their short-ratio
predecessors. An arm chooses between its actual fine lift slot and coarse
host. An envelope uses the SCC winner and chooses its larger real
summand. All names remain valid when one of the summands is zero. -/
noncomputable section
namespace UndirectedSSSP.NativeShellLinks
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (geometry positive)
open NativeRadialCompiler (parameters radial referenceGraph budgets)
open ReferenceDetours (Host)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s} (q : mask.Quotient)
set_option quotPrecheck false
local notation "N" => q.addresses.size
local notation "P" => parameters N
local notation "G" => geometry q P
local notation "O" => referenceGraph q
local notation "K" => (P).block
private abbrev f := ReferenceFineScales.fine (O) (radial N).eta (positive q) K (P).blockPositive
abbrev Lift := Fin (NativeRadialStarts.liftCount q)
abbrev upper (x : Host (O)) := (f q).upper.get (ReferenceRadialAuxiliary.project (O) x)
abbrev lifted (a : Lift q) := (f q).lifted.get a
abbrev radius (x : Host (O)) := ReferenceGateRadii.radius (O) x
abbrev stem (x : Fin N) := (NativeShellBudgets.baseTable (NativeRoles.table (G))).get x
abbrev envelope (x : Fin N) := (budgets q).prices.envelope.get x

def arms : Vector (Lift q ⊕ Host (O)) (O).reference.index.size :=
  let data := f q
  let lift := data.lifted
  let rs := ReferenceRadialArms.prices (O)
  Vector.ofFn (fun x =>
    let i := data.host (ReferenceRadialAuxiliary.project (O) x)
    if lift.get i≤(rs.get x).radius then .inr x else .inl i)

def armPrice : Lift q ⊕ Host (O) → ℝ≥0 := Sum.elim (lifted q) (radius q)

theorem arm_link (x : Host (O)) : armPrice q ((arms q).get x)≤upper q x ∧ upper q x≤((K:ℝ≥0)+1)*armPrice q ((arms q).get x) := by
  have cap := ReferenceFineScales.links (O) (radial N).eta (positive q) K (P).blockPositive x
  let i := (f q).host (ReferenceRadialAuxiliary.project (O) x)
  change max (lifted q i) (radius q x)≤upper q x ∧ upper q x≤_*max (lifted q i) (radius q x) at cap
  have read : (arms q).get x=(if lifted q i≤radius q x then .inr x else .inl i) := Vector.getElem_ofFn _
  by_cases low : lifted q i≤radius q x
  · rw [read,ite_eq_left low]; rw [max_eq_right low] at cap; exact cap
  · rw [read,ite_eq_right low]; rw [max_eq_left (le_of_not_ge low)] at cap; exact cap

abbrev host (v : Fin N) : Host (O) := HostReference.address (O).reference.index ((NativeRoles.table (G)).get v).host (NativeRoles.host_sound (G) v).1

private abbrev armTable := ReferenceFineScales.prices (O) (radial N).eta (positive q) K (P).blockPositive

theorem read_host (v : Fin N) : (armTable q).get ((NativeRoles.table (G)).get v).host=upper q (host q v) := by
  unfold armTable ReferenceFineScales.prices
  rw [show (Vector.ofFn _).get ((NativeRoles.table (G)).get v).host=_ from Vector.getElem_ofFn _]
  split
  · rfl
  · rename_i neg; exact (neg (NativeRoles.host_sound (G) v).1).elim

def winners :=
  let cache := NativeRoles.table (G)
  let seed := NativeRadialEnvelope.seeds cache (armTable q).get (NativeShellBudgets.baseTable cache)
  let net := NativeRadialEnvelope.links (HardeningPipeline.edges q.numerical) cache (radial N) (NativeRadialCompiler.detours q)
  NativeRadialSCC.winners net seed

theorem envelope_read (x : Fin N) : envelope q x=upper q (host q ((winners q).get x))+stem q ((winners q).get x) := by
  let cache := NativeRoles.table (G)
  let fixed := NativeShellBudgets.baseTable cache
  let seeds := NativeRadialEnvelope.seeds cache (armTable q).get fixed
  change (Vector.ofFn (fun x => seeds.get ((winners q).get x))).get x=_
  rw [show (Vector.ofFn _).get x=seeds.get ((winners q).get x) from Vector.getElem_ofFn x.isLt]
  exact (NativeRadialEnvelope.seeds_get _ _ _ _).trans (congrArg (·+fixed.get ((winners q).get x)) (read_host q ((winners q).get x)))

def envelopes : Vector (Host (O) ⊕ Fin N) N :=
  let w := winners q
  let fixed := NativeShellBudgets.baseTable (NativeRoles.table (G))
  let a := armTable q
  let cache := NativeRoles.table (G)
  Vector.ofFn (fun x =>
    let z := w.get x
    if fixed.get z≤a.get (cache.get z).host then .inl (host q z) else .inr z)

def priorPrice : Host (O) ⊕ Fin N → ℝ≥0 := Sum.elim (upper q) (stem q)

theorem envelope_link (x : Fin N) : priorPrice q ((envelopes q).get x)≤envelope q x ∧ envelope q x≤2*priorPrice q ((envelopes q).get x) := by
  let z := (winners q).get x
  let a := upper q (host q z)
  let f := stem q z
  have offset : envelope q x=a+f := envelope_read q x
  have read : (envelopes q).get x=(if f≤(armTable q).get ((NativeRoles.table (G)).get z).host then .inl (host q z) else .inr z) := Vector.getElem_ofFn _
  rw [read,read_host,offset]
  by_cases low : f≤a
  · rw [ite_eq_left low]
    change a≤a+f ∧ a+f≤2*a
    exact ⟨le_add_right le_rfl,(add_le_add_right low a).trans_eq (two_mul a).symm⟩
  · rw [ite_eq_right low]
    change f≤a+f ∧ a+f≤2*f
    exact ⟨le_add_left le_rfl,(add_le_add_left (le_of_not_ge low) f).trans_eq (two_mul f).symm⟩

end UndirectedSSSP.NativeShellLinks
