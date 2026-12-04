import NativeGraftSourceProgram
import NativeGraftCertificateCuts
/-! Select a native atom directly at any leaf of an outer zero cut.
Its selection agrees with the actual scheduled pocket, regardless of
the order in which its zero-height members were rebuilt. -/
noncomputable section
set_option maxHeartbeats 2400000
set_option quotPrecheck false
namespace UndirectedSSSP.NativeGraftCutLookup
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeShadowSeeds (seed back)
open NativeVariableCenters (Prepared)
open NativeAtomBank (Entry Bank)
open NativeWideDefining (role Vertex)
open NativeShadowGroups (embed)
open NativeAtomPockets (Pocket chosen)
open NativeCutComponents (component relation cuts)
open NativeMergeHierarchy (Tree)
open NativeRecordLegs (Outer)
open NativeShadowMerge (number unnumber)
open NativeCertificateOrder (start)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s} {q : mask.Quotient}
  {limit : Nat} {p : Prepared q (seed q limit) (back q limit)} {index : NativeAtomCapIndex.Compiled q limit}
  {ε : ℝ≥0} (b : Bank q limit p index ε)
local notation "state" => NativeIntegerRouting.state (NativeShadowMerge.records q limit)
local notation "native" => NativeMergeHierarchy.forest (state)
local notation "rebuilt" => NativeBufferedForest.run q limit
local notation "price" => ShadowCompiler.price (NativeShadowSeeds.input q limit)

theorem complete {z : Pocket q} (kept : z∈cuts (rebuilt) 1) {e : Entry q limit p index ε}
    (hit : chosen b z=some e) (x) : x∈z.leaves ↔ ∃v∈e.tree.leaves,embed q v=x := by
  obtain ⟨v,seen,warm,entry⟩ := NativeAtomPockets.picked b z hit
  have actual := NativeVariableCenters.actual_read q p e.stored
  let loc := unnumber q x
  have same : number q loc=x := NativeShadowMerge.number_unnumber q x
  have law := NativeBufferedCuts.closed actual z kept entry seen warm loc
  constructor
  · intro found
    obtain ⟨w,atW,key⟩ := law.mp (same ▸ found)
    exact ⟨w,atW,(congrArg (number q) key).symm.trans same⟩
  · rintro ⟨w,atW,eq⟩
    have id_ : loc=.inr w := (NativeShadowMerge.numbering q).injective (same.trans eq.symm)
    exact same ▸ law.mpr ⟨w,atW,id_⟩

theorem consistent {z : Pocket q} (kept : z∈cuts (rebuilt) 1) (x) (inside : x∈z.leaves) :
    lookup b x=chosen b z := by
  cases old : chosen b z with
  | some e =>
    obtain ⟨v,atV,eq⟩ := (complete b kept old x).mp inside
    obtain ⟨w,_,warm,first⟩ := NativeAtomPockets.picked b z old
    have prices := NativeVariableGates.common q (seed q limit) (back q limit) (NativeVariableCenters.actual_read q p e.stored) first atV
    have yes : index.values.get v≠0 := fun h => warm (prices.trans ((index.actual v).symm.trans h))
    have origin : unnumber q x=.inr v := eq ▸ NativeShadowMerge.unnumber_number q (.inr v)
    obtain ⟨a,t,read,out,proper⟩ := e
    subst out
    simp only [lookup,origin,ite_eq_right yes]
    exact b.stored a t read v atV
  | none =>
    cases ids : unnumber q x with
    | inl y => simp [lookup,ids]
    | inr v =>
      have eq : embed q v=x := (congrArg (number q) ids).symm.trans (NativeShadowMerge.number_unnumber q x)
      have free := NativeAtomPockets.residual b z kept old v (eq ▸ inside)
      simp [lookup,ids,(index.actual v).trans free]

theorem buffered (z : Outer q) (held : z∈cuts (native) 1) :
    ∃t∈cuts (rebuilt) 1,∀x, x∈t.leaves ↔ x∈z.leaves := by
  let x := (start z).val
  have atX := (start z).property
  have fresh := (NativeBufferedForest.partition q limit).nodup_iff.mpr (List.nodup_finRange _)
  have old := (NativeForestVolume.all_names (state) (NativeIntegerRouting.good (NativeShadowMerge.records q limit))).nodup_iff.mpr (List.nodup_finRange _)
  have same (y) : y∈z.leaves ↔ ∃t∈(rebuilt),t.Cut (·<1) x y := by
    rw [←component (native) old 1 z held x atX y,NativeBufferedCuts.actual q limit (·<1) (fun le lt => lt_of_le_of_lt le lt),NativeMergeHierarchy.class_in_forest]
  obtain ⟨t,kept,seat,_⟩ := (relation (rebuilt) 1 x x).mpr ((same x).mp atX)
  exact ⟨t,kept,fun y => (component (rebuilt) fresh 1 t kept x seat y).symm.trans (same y).symm⟩

theorem actual (z : Outer q) (kept : z∈cuts (native) 1) :
    ∃t∈cuts (rebuilt) 1,(∀x,x∈t.leaves ↔ x∈z.leaves) ∧ lookup b (start z).val=chosen b t := by
  obtain ⟨t,held,law⟩ := buffered z kept
  exact ⟨t,held,law,consistent b held _ ((law _).mpr (start z).property)⟩

end UndirectedSSSP.NativeGraftCutLookup
