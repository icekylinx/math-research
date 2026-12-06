import NativeGraftCombinedNames
import NativeGraftSourceMap
import NativeGraftCutLookup

/-! An occupied native zero cut is replaced by its local selected
physical tree. All old endpoints retained by exterior positive links
appear at their actual local clock sources. Auxiliary center and stub
IDs project back into the same cut and cannot leak into other pockets. -/
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 2400000
namespace UndirectedSSSP.NativeGraftInnerSources
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeShadowSeeds (seed back)
open NativeVariableCenters (Prepared)
open NativeAtomBank (Bank Entry)
open NativeWideDefining (role Vertex)
open NativeShadowGroups (embed)
open NativeGraftCombinedNames (Count encode uncode source)
open NativeMergeHierarchy (Tree Link)
open NativeCertificateRestrictions (Node)
open NativeLocalCenters (number decode)
open NativeClockGaps (Leg)
open NativeCertificateOrder (start)
open NativeRecordLegs (Outer)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s} (q : mask.Quotient)
theorem old_proj (x) : projection q (old q x)=x := by simp [projection,old,NativeGraftCombinedNames.inverse]
theorem old_inj : Function.Injective (old q) := fun x y same => (old_proj q x).symm.trans ((congrArg (projection q) same).trans (old_proj q y))
variable {q} {limit : Nat} {p : Prepared q (seed q limit) (back q limit)} {index : NativeAtomCapIndex.Compiled q limit}
  {ε : ℝ≥0} {b : Bank q limit p index ε} (e : Entry q limit p index ε)
local notation "c" => e.out.base.cache
local notation "tree" => NativeAtomRoot.tree (c)
local notation "names" => e.out.piece.block.names.get
local notation "state" => NativeIntegerRouting.state (NativeShadowMerge.records q limit)
local notation "native" => NativeMergeHierarchy.forest (state)
local notation "G" => NativeSelectedPaths.graph q.numerical
local notation "pts" => NativeGraftCombinedNames.points q

theorem joined : (shape e).Joined := NativeGraftSourceMap.joined _ _ _ _ (NativeAtomRoot.joined (c))
theorem nodup : (shape e).leaves.Nodup := by
  rw [shape,NativeGraftSourceMap.leaves]
  exact (NativeAtomRoot.unique (c)).map (NativeGraftCombinedNames.injective e)

theorem retained (v : Vertex q) (inside : v∈e.tree.leaves) : old q (embed q v)∈(shape e).leaves := by
  let i := e.out.piece.block.index v
  have name : (names) i=v := e.out.piece.block.lookup v (e.out.piece.names ▸ inside)
  have present := (tree).name_mem NativeBaseCuts.mark (NativeAtomRoot.site (c) i)
  rw [NativeAtomRoot.name] at present
  rw [shape,NativeGraftSourceMap.leaves]
  exact List.mem_map.mpr ⟨_,present,(NativeGraftCombinedNames.port e i).trans (congrArg (fun y => old q (embed q y)) name)⟩

theorem controlled (x : Fin (Count q)) (present : x∈(shape e).leaves) :
    ∃v∈e.tree.leaves,projection q x=embed q v := by
  rw [shape,NativeGraftSourceMap.leaves] at present
  obtain ⟨z,_,rfl⟩ := List.mem_map.mp present
  have member (i : Fin e.out.piece.block.size) : (names) i∈e.tree.leaves := by
    rw [←e.out.piece.names]
    exact List.mem_iff_getElem.mpr ⟨i.val,by simpa using i.isLt,(NativeAtomBlock.get_list _ i).symm⟩
  simp only [projection,source,NativeGraftCombinedNames.inverse,NativeGraftCombinedNames.localKey]
  cases tag : NativeGraftHostAttachment.owner (c) z with
  | some i => exact ⟨_,member i,rfl⟩
  | none =>
    cases dec : decode z with
    | inl j => exact ⟨_,member j,rfl⟩
    | inr j => exact ⟨_,member j,rfl⟩

theorem route (eps : 0<ε) (f : Link (Count q) ℝ≥0 ℝ) (held : f∈(shape e).links) :
    ∃leg : Leg G pts f.tail f.head,leg.cost≤(f.id:ℝ) :=
  NativeGraftSourceMap.priced (source e) (NativeGraftAtomRouter.fee e) (NativeAtomReserves.fee e) (fun w => (w:ℝ))
    (fun _ h => NativeGraftAtomRouter.charged e eps (NativeAtomRoot.stored (c)) h) (NativeGraftCombinedNames.projection e) f held

private theorem mapped_path {a b : Nat} {I J U V : Type*} (f : Fin a→Fin b)
    (data : Link a I U→J) (wt : Link a I U→V) {t : Tree a I U} (u : Node t) :
    NativeGraftContainerOrigins.path (NativeGraftSourceMap.subtree f data wt u)=NativeGraftContainerOrigins.path u := by
  induction u with
  | root => rfl
  | left u ih => exact congrArg (false :: ·) ih
  | right u ih => exact congrArg (true :: ·) ih

theorem traced (d : AffordablePlacement.Container e.out.clock.tree) :
    ∃u : Node (shape e),NativeGraftContainerOrigins.path u=NativeGraftContainerOrigins.address d ∧ ∀v : Vertex q,v∈e.tree.leaves → (d.Holds (e.port v) ↔ old q (embed q v)∈u.tree.leaves) := by
  obtain ⟨u,addr,law⟩ := NativeGraftAtomContainers.traced e d
  refine ⟨NativeGraftSourceMap.subtree (source e) (NativeGraftAtomRouter.fee e) (NativeAtomReserves.fee e) u,(mapped_path _ _ _ _).trans addr,?_⟩
  intro v inside
  let i := e.out.piece.block.index v
  have id_ := NativeGraftCombinedNames.port e i
  have name : (names) i=v := e.out.piece.block.lookup v (e.out.piece.names ▸ inside)
  rw [name] at id_
  change source e (number ((c).point i))=old q (embed q v) at id_
  rw [←id_]
  exact (law i).trans (NativeGraftSourceMap.exact (source e) (NativeGraftAtomRouter.fee e) (NativeAtomReserves.fee e)
    u (NativeGraftCombinedNames.injective e) (number ((c).point i))).symm

theorem support (d : AffordablePlacement.Container e.out.clock.tree) :
    ∃u : Node (shape e),∀v : Vertex q,v∈e.tree.leaves → (d.Holds (e.port v) ↔ old q (embed q v)∈u.tree.leaves) := by
  obtain ⟨u,_,law⟩ := traced e d
  exact ⟨u,law⟩

end UndirectedSSSP.NativeGraftInnerSources
