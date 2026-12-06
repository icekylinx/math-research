import NativeGraftSourceProgram
import NativeGraftAtomRouter

/-! Use disjoint global slots for original outer sources and auxiliary
atom centers/stubs. The selected center or stub of every wide role keeps
that role's original outer number, so unchanged outer attaching links
meet the actual local clock port. -/
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 2200000
namespace UndirectedSSSP.NativeGraftCombinedNames
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeShadowSeeds (seed back)
open NativeVariableCenters (Prepared)
open NativeAtomBank (Entry)
open NativeWideDefining (role Vertex)
open NativeLocalCenters (Point number decode)
open NativeClockGaps (Anchors)
open NativeGraftHostAttachment (owner tag)
open NativeShadowGroups (embed)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s} (q : mask.Quotient)
theorem inverse (x : Key q) : uncode q (encode q x)=x := by cases x <;> simp [encode,uncode]
theorem reverse (x : Fin (Count q)) : encode q (uncode q x)=x := by
  unfold encode uncode
  cases eq : finSumFinEquiv.symm x with
  | inl u =>
    have same := congrArg finSumFinEquiv eq
    simpa using same.symm
  | inr u =>
    have same := congrArg finSumFinEquiv eq
    simpa using same.symm

def coords : Key q→Fin q.addresses.size×ℝ
  | .inl x => ⟨(NativePlanningLegs.points q).site x,(NativePlanningLegs.points q).offset x⟩
  | .inr (.inl v) => ⟨(role q v).site,NativePlanningMetric.sigma q (role q v)⟩
  | .inr (.inr v) => ⟨NativePlanningLegs.host q v,NativePlanningMetric.sigma q (role q v)⟩

def points : Anchors (Fin (Count q)) (Fin q.addresses.size) :=
  ⟨fun x => (coords q (uncode q x)).1,fun x => (coords q (uncode q x)).2⟩

variable {q} {limit : Nat} {p : Prepared q (seed q limit) (back q limit)} {index : NativeAtomCapIndex.Compiled q limit}
  {ε : ℝ≥0} (e : Entry q limit p index ε)
local notation "c" => e.out.base.cache
local notation "names" => e.out.piece.block.names.get
local notation "ports" => role q ∘ (names)
local notation "phase" => fun i => NativePlanningMetric.sigma q ((ports) i)

theorem port (i : Fin e.out.piece.block.size) : source e (number ((c).point i))=encode q (.inl (embed q ((names) i))) := by
  simp only [source,localKey,(NativeGraftHostAttachment.owner_iff (c) _ i).mpr rfl]

theorem injective : Function.Injective (source e) := by
  have unique : Function.Injective (names) := by
    intro i j eq
    exact (e.out.piece.block.index_name i).symm.trans ((congrArg e.out.piece.block.index eq).trans (e.out.piece.block.index_name j))
  have aux : Function.Injective (Sum.map (names) (names)) := Sum.map_injective.mpr ⟨unique,unique⟩
  intro x y equal
  have keys := congrArg (uncode q) equal
  simp only [source,inverse] at keys
  unfold localKey at keys
  cases hx : owner (c) x with
  | none =>
    cases hy : owner (c) y with
    | none =>
      rw [hx,hy] at keys
      exact finSumFinEquiv.symm.injective (aux (Sum.inr.inj keys))
    | some j => rw [hx,hy] at keys;contradiction
  | some i =>
    cases hy : owner (c) y with
    | none => rw [hx,hy] at keys;contradiction
    | some j =>
      rw [hx,hy] at keys
      have src := congrArg Fin.val (Sum.inl.inj keys)
      have same : ((names) i).val=((names) j).val := by
        change _+((names) i).val=_+((names) j).val at src
        omega
      obtain rfl := unique (Fin.ext same)
      exact ((NativeGraftHostAttachment.owner_iff (c) _ i).mp hx).symm.trans ((NativeGraftHostAttachment.owner_iff (c) _ i).mp hy)

theorem projection (x : Fin (e.out.piece.block.size+e.out.piece.block.size)) :
    (points q).site (source e x)=(NativeGraftHostAttachment.anchors (c) (phase)).site x ∧
    (points q).offset (source e x)=(NativeGraftHostAttachment.anchors (c) (phase)).offset x := by
  change (coords q (uncode q (encode q (localKey e x)))).1=_ ∧ (coords q (uncode q (encode q (localKey e x)))).2=_
  rw [inverse]
  cases found : owner (c) x with
  | some i =>
    obtain rfl := (NativeGraftHostAttachment.owner_iff (c) x i).mp found
    simp only [localKey,found,coords]
    have comp := NativeGraftHostAttachment.port (c) (phase) i
    have named := NativePlanningLegs.at_target q ((names) i)
    exact ⟨named.1.trans comp.1.symm,named.2.trans comp.2.symm⟩
  | none =>
    simp only [localKey,found,NativeGraftHostAttachment.anchors,NativeCenterLegs.points]
    cases hx : decode x <;> exact ⟨rfl,rfl⟩

end UndirectedSSSP.NativeGraftCombinedNames
