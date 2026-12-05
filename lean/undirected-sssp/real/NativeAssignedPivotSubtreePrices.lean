import NativeAssignedBatchRoads
import NativePreplacementClocks

/-! Even when a shortcut for a pair is absent, the actual forest-wide
minimum auction keeps its physical certificate-tree price. Any two
real registered names in one certificate subtree can therefore buy a
single detour for at most twice that subtree's complete link weight. -/
noncomputable section
set_option quotPrecheck false
namespace UndirectedSSSP.NativeAssignedPivotSubtreePrices
open scoped NNReal
open NativeReserveMetricBounds (span)
open NativePreplacementClocks (weight)
open NativeCertificateRestrictions (Node)
open NativeGraftInnerSources (Shape)
open ExecutableFrontend (InputEdges SourceMask)
open NativeGraftedClocks (Forest)
open NativeGraftedNames (Directory)
open NativeMemoryGraft (Fees)
open NativeMemoryJobs (Handle)
variable {A : Type*}

private theorem onset (d : A→A→ℝ≥0) (tri : ∀a b c,d a c≤d a b+d b c)
    (zero : ∀a,d a a=0) (a x : A) (xs : List A) (hit : x∈a::xs) : d a x≤span d (a::xs) := by
  induction xs generalizing a with
  | nil => obtain rfl := List.mem_singleton.mp hit; simp [zero,span]
  | cons b xs ih =>
    rcases List.mem_cons.mp hit with rfl|more
    · rw [zero]; exact bot_le
    · change d a x≤d a b+span d (b::xs)
      exact (tri a b x).trans (add_le_add le_rfl (ih b more))

private theorem inside (d : A→A→ℝ≥0) (tri : ∀a b c,d a c≤d a b+d b c)
    (zero : ∀a,d a a=0) (symm : ∀a b,d a b=d b a)
    (xs : List A) (x y : A) (hx : x∈xs) (hy : y∈xs) : d x y≤span d xs := by
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    rcases List.mem_cons.mp hx with rfl|left
    · exact onset d tri zero _ _ xs hy
    rcases List.mem_cons.mp hy with rfl|right
    · rw [symm]; exact onset d tri zero _ _ xs (List.mem_cons_of_mem _ left)
    · cases xs with
      | nil => contradiction
      | cons b xs =>
        change d x y≤d a b+span d (b::xs)
        exact (ih left right).trans (le_add_of_nonneg_left (bot_le : 0≤d a b))

variable {n m : Nat} {s : Fin n} {es : InputEdges n m ℝ≥0} {mask : SourceMask es s} {q : mask.Quotient}
  {limit : Nat} {ε : ℝ≥0} {f : Forest (NativeGraftPhysicalRouter.canonical q limit ε)}
  {d : Directory _ f} {fees : Fees q ε} (out : NativeMemoryGraft.Output f d fees) (eps : 0<ε)
  (C : Nat) (cp : 0<C)
local notation "bank" => NativeGraftPhysicalRouter.canonical q limit ε
local notation "old" => out.forest eps
local notation "fresh" => NativePreplacementGraft.build C cp out eps
local notation "P" => NativeRadialCompiler.parameters q.addresses.size
local notation "fit" => NativePreplacementGraft.fits C cp out eps
local notation "copy" => NativePreplacementRoster.copy q old (NativePreplacementGraft.trees out C cp) fit (fresh).shapes (fresh).positive
local notation "base" => NativeAssignedPromotedSourceBills.quote out eps C cp
local notation "ref" => NativeAssignedBatchRoads.reference out eps C cp
local notation "query" => NativeMemoryCertificateGroups.query out eps
local notation "key" => fun (a : Handle q old)=>NativeGraftInnerSources.old q (NativeMemoryCertificateOrigins.origin out eps a)
local notation "state" => NativeGraftCombinedRoster.state bank

private theorem cheaper (x : ℝ≥0) (v : Option ℝ≥0) : NativeAssignedBatchRoads.charge x v≤x := by
  cases v with
  | none => rfl
  | some y => exact min_le_left _ _

theorem baseline (a b : Handle q fresh) : (ref a b).amount≤(base a b).amount := by
  unfold NativeAssignedBatchRoads.reference
  rw [NativeAssignedBatchRoads.numeric]
  exact (cheaper _ _).trans (cheaper _ _)

theorem subtree (r : Fin (NativeGraftCombinedNames.Count q)) (t : Shape q) (stored : (state).trees.get r=some t)
    (u : Node t) (keep : Handle q old→Bool) (x y : Handle q fresh)
    (left : copy x∈NativeMemoryCertificateGroups.group out eps t u keep)
    (right : copy y∈NativeMemoryCertificateGroups.group out eps t u keep) :
    ((ref x y).amount:ℝ)≤2*weight u.tree := by
  have qle := (baseline out eps C cp x y).trans (NativeAssignedPromotedSourceBills.quote_le out eps C cp x y)
  have prices := NativeMemoryInstalledRoutes.priced out eps r t stored u keep _ _ left right
  rw [NativeMemoryPhysicalRoutes.priced] at prices
  have pair := inside query (NativeMemoryInstalledRoutes.triangle out eps)
    (fun a=>NativeCertificateMetricLaws.self _ _ _ (key a))
    (fun a b=>NativeCertificateMetricLaws.symmetric _ _ _ (key a) (key b)) _ _ _ left right
  have simpler : ((ref x y).amount:ℝ)≤(query (copy x) (copy y):ℝ) :=
    (NNReal.coe_le_coe.mpr qle).trans_eq prices
  have bound := NativeMemoryCertificateGroups.budget out eps r t stored u keep
  rw [←NativeMemoryInstalledRoutes.span] at bound
  exact simpler.trans ((NNReal.coe_le_coe.mpr pair).trans bound)

end UndirectedSSSP.NativeAssignedPivotSubtreePrices
