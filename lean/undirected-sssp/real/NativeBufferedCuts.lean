import NativeBufferedForest
import NativeZeroAtoms

/-! Transfer the native component classification to the numerically
rebuilt forest. Its maximal zero subtree is exactly the required
local atom whenever the selected atom contains more than one site. -/

noncomputable section
set_option maxHeartbeats 1000000
set_option quotPrecheck false
namespace UndirectedSSSP.NativeBufferedCuts
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeMergeHierarchy (Tree Class)
open NativeGroupKeys (Member)
open NativeRosterDirectory (Compiled)
open NativeShadowChildren (Bank rebuild)
open NativeShadowMerge (number)
open NativeShadowQuotient (Node)
open NativeShadowGroups (embed)
open NativeWideDefining (Vertex)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s} (q : mask.Quotient) (limit : Nat)
local notation "old" => NativeShadowMerge.records q limit
local notation "state" => NativeIntegerRouting.state old
local notation "roots" => NativeShadowRootOrder.roots q limit
local notation "shapes" => NativeBufferedForest.run q limit
variable (idx : Compiled (NativeShadowMerge.records q limit)) (bank : Bank q limit idx)

include idx in
theorem native_roots : ((roots).map (fun a => a.val.tree)).Perm (NativeMergeHierarchy.forest state) :=
  ((NativeWideSchedule.root_roster q limit idx).map (fun a => a.val.tree)).trans (NativeRosterChildren.Compiled.roots idx)

theorem reference (allowed : Nat→Prop) (down : ∀{a b},a≤b → allowed b → allowed a) (x y) :
    (∃t∈NativeShadowLeafOrder.forest q limit idx bank,t.Cut allowed x y) ↔ Class state allowed x y := by
  rw [NativeMergeHierarchy.class_in_forest]
  constructor
  · rintro ⟨t,seen,connected⟩
    obtain ⟨a,atA,rfl⟩ := List.mem_map.mp seen
    exact ⟨a.val.tree,(native_roots q limit idx).mem_iff.mp (List.mem_map_of_mem atA),
      (NativeShadowChildren.cuts q limit idx a bank allowed down x y).mp connected⟩
  · rintro ⟨t,atT,connected⟩
    obtain ⟨a,atA,rfl⟩ := List.mem_map.mp ((native_roots q limit idx).mem_iff.mpr atT)
    exact ⟨rebuild q limit idx a bank,List.mem_map_of_mem atA,
      (NativeShadowChildren.cuts q limit idx a bank allowed down x y).mpr connected⟩

theorem actual (allowed : Nat→Prop) (down : ∀{a b},a≤b → allowed b → allowed a) (x y) :
    (∃t∈shapes,t.Cut allowed x y) ↔ Class state allowed x y := by
  unfold NativeBufferedForest.run
  rw [NativeBufferedForest.rebuild_eq]
  exact reference q limit _ _ allowed down x y

theorem group (z : Tree _ Unit Nat) (kept : z∈NativeCutComponents.cuts shapes 1) (x) (start : x∈z.leaves) (y) :
    y∈z.leaves ↔ Class state (·<1) x y := by
  have clean := (NativeBufferedForest.partition q limit).nodup_iff.mpr (List.nodup_finRange _)
  exact (NativeCutComponents.component shapes clean 1 z kept x start y).symm.trans
    (actual q limit (·<1) (fun _ low => by omega) x y)

variable {q limit} {r : Vertex q} {atom : NativeVariableCertificates.Node q}
variable (root : (NativeVariableAtoms.state q (NativeShadowSeeds.seed q limit) (NativeShadowSeeds.back q limit)).trees.get r=some atom)
include root in
theorem closed (z : Tree _ Unit Nat) (kept : z∈NativeCutComponents.cuts shapes 1) {x : Vertex q}
    (atX : x∈atom.leaves) (inside : embed q x∈z.leaves)
    (nonzero : ShadowCompiler.price (NativeShadowSeeds.input q limit) x≠0) (j : Node q) :
    number q j∈z.leaves ↔ ∃y∈atom.leaves,j=.inr y :=
  (group q limit z kept (embed q x) inside (number q j)).trans (NativeZeroAtoms.closed root atX nonzero j)

include root in
theorem sites (z : Tree _ Unit Nat) (kept : z∈NativeCutComponents.cuts shapes 1) {x : Vertex q}
    (atX : x∈atom.leaves) (inside : embed q x∈z.leaves) (many : 1<atom.leaves.length) :
    z.leaves.Perm (atom.leaves.map (embed q)) := by
  have clean := (NativeBufferedForest.partition q limit).nodup_iff.mpr (List.nodup_finRange _)
  have parts : ((NativeCutComponents.cuts shapes 1).flatMap Tree.leaves).Nodup := by rwa [NativeCutComponents.names]
  have unique := (List.nodup_flatMap.mp parts).1 z kept
  have oldUnique := (NativeMergeHierarchy.build_valid _).unique r atom root
  have injective : Function.Injective (embed q) := by
    intro y w eq
    apply Sum.inr.inj (α := NativeShadowForest.Point q)
    exact (NativeShadowMerge.numbering q).injective eq
  apply (List.perm_ext_iff_of_nodup unique (oldUnique.map injective)).mpr
  intro j
  let a := NativeShadowMerge.unnumber q j
  have eq : number q a=j := NativeShadowMerge.number_unnumber q j
  rw [←eq,group q limit z kept (embed q x) inside]
  change Class _ _ (number q (.inr x)) (number q a) ↔ _
  rw [NativeZeroAtoms.nontrivial root atX many a]
  constructor
  · rintro ⟨y,member,eqA⟩
    rw [eqA]
    exact List.mem_map.mpr ⟨y,member,rfl⟩
  · rintro hit
    obtain ⟨y,member,name⟩ := List.mem_map.mp hit
    exact ⟨y,member,((NativeShadowMerge.numbering q).injective name).symm⟩

end UndirectedSSSP.NativeBufferedCuts
