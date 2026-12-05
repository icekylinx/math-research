import NativeMountedPortBlocks
import NativeMountedExteriorBudget
import NativeClippedBoundaryCoverage

/-! Identify every original strict child's physical port block inside
the complete mounted stream. Rebuilding a positive exterior catalogue
node preserves its actual DFS child order, including empty children. -/
noncomputable section
set_option quotPrecheck false
namespace UndirectedSSSP.NativeMountedExteriorCoverage
open NativeMergeHierarchy (Tree Link)
open NativeLevelGroups (weld bundle)
open NativeMountedPortBlocks (Blocks)
open NativeForestCatalog (Catalog)
open NativeChildBuckets (Index)
variable {X A V : Type*} {n : Nat} {I : Type*} (key : X→Fin n)

private theorem splitWeld (h : Nat) (hp : h≠0) (first : Tree n Unit Nat) (ts : List (Tree n Unit Nat))
    (xs : List X) (block : Blocks key (weld h first ts) xs) :
    ∃words : List (List X),List.Forall₂ (Blocks key) (first::ts) words ∧ xs=words.flatten := by
  induction ts generalizing first xs with
  | nil => exact ⟨[xs],.cons block .nil,by simp⟩
  | cons t ts ih =>
    change (if h=0 then _ else _) at block
    rw [ite_eq_right hp] at block
    obtain ⟨L,R,rfl,left,right⟩ := block
    obtain ⟨tail,ok,eq⟩ := ih _ _ right
    exact ⟨L::tail,.cons left ok,by rw [List.flatten_cons,←eq]⟩

theorem splitGroup {c : Catalog n I} (ix : Index c) (a : NativeForestCatalog.Member c)
    {l r : Tree n I Nat} {e : Link n I Nat} (fork : a.val.tree=l.join e r) (pos : e.height≠0)
    (xs : List X) (block : Blocks key (NativeIndexedGroups.rebuild ix a) xs) :
    ∃words : List (List X),List.Forall₂ (fun kid => Blocks key (NativeIndexedGroups.rebuild ix kid))
      (ix.children a e.height) words ∧ xs=words.flatten := by
  let members := ix.children a e.height
  have many := NativeIndexedGroups.two ix a l r e fork
  rw [NativeIndexedGroups.join ix a l r e fork] at block
  have same : members.attach.map (fun x => NativeIndexedGroups.rebuild ix x.val)=members.map (NativeIndexedGroups.rebuild ix) :=
    List.attach_map_val
  rw [same] at block
  change ∃words,List.Forall₂ _ members words ∧ _
  cases eq : members with
  | nil => change 2≤members.length at many;rw [eq] at many;contradiction
  | cons a as =>
    rw [eq] at block
    obtain ⟨words,ok,flat⟩ := splitWeld key _ pos (NativeIndexedGroups.rebuild ix a) (as.map (NativeIndexedGroups.rebuild ix)) xs block
    exact ⟨words,List.forall₂_map_left_iff.mp ok,flat⟩

variable [DecidableEq V]
def select (place : X→V) (xs : List X) (vs : List V) := xs.filter fun x => decide (place x∈vs)

omit [DecidableEq V] in
private theorem support (part : A→List V) (place : X→V) {xs : List A} {words : List (List X)}
    (yes : List.Forall₂ (fun a w => ∀x∈w,place x∈part a) xs words) :
    ∀x∈words.flatten,place x∈xs.flatMap part := by
  induction yes with
  | nil => simp
  | cons head _ ih =>
    intro x seen
    rcases List.mem_append.mp seen with now|later
    · exact List.mem_append_left _ (head x now)
    · exact List.mem_append_right _ (ih x later)

theorem parts (part : A→List V) (place : X→V) {xs : List A} {words : List (List X)}
    (yes : List.Forall₂ (fun a w => ∀x∈w,place x∈part a) xs words) (disjoint : (xs.flatMap part).Nodup) :
    words=xs.map (fun a => select place words.flatten (part a)) := by
  induction yes with
  | nil => rfl
  | @cons a w as ws head tail ih =>
    have sep := (List.nodup_append.mp disjoint).2.2
    have rest := ih (List.nodup_append.mp disjoint).2.1
    have middle : select place (w++ws.flatten) (part a)=w := by
      rw [select,List.filter_append,List.filter_eq_self.mpr (fun x hx => decide_eq_true (head x hx)),List.filter_eq_nil_iff.mpr ?_,List.append_nil]
      intro x hx yes
      exact sep _ (of_decide_eq_true yes) _ (support part place tail x hx) rfl
    have others (b : A) (seen : b∈as) : select place (w++ws.flatten) (part b)=select place ws.flatten (part b) := by
      unfold select
      rw [List.filter_append,List.filter_eq_nil_iff.mpr ?_,List.nil_append]
      intro x atX yes
      exact sep _ (head x atX) _ (List.mem_flatMap.mpr ⟨b,seen,of_decide_eq_true yes⟩) rfl
    rw [List.flatten_cons,List.map_cons,middle]
    exact congrArg (List.cons w) (rest.trans (List.map_congr_left (fun b mem => (others b mem).symm)))

theorem nested (place : X→V) (xs : List X) (small big : List V) (inc : small⊆big) :
    select place (select place xs big) small=select place xs small := by
  simp only [select,List.filter_filter]
  apply List.filter_congr
  intro x _
  by_cases h : place x∈small
  · simp [h,inc h]
  · simp [h]

open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeShadowSeeds (seed back)
open NativeGraftedClocks (Forest)
open NativeWideDefining (Vertex)
open NativeShadowGroups (embed)
open NativeGroupKeys (Member)
open NativeExteriorPortExtrema (Entry)
variable {N M : Nat} {es : InputEdges N M ℝ≥0} {s : Fin N} {mask : SourceMask es s} {q : mask.Quotient}
  {limit : Nat} {p : NativeVariableCenters.Prepared q (seed q limit) (back q limit)}
  {idx : NativeAtomCapIndex.Compiled q limit} {ε : ℝ≥0} {bank : NativeAtomBank.Bank q limit p idx ε}
local notation "rows" => NativeShadowMerge.records q limit
local notation "cat" => NativeCatalogBoundaries.catalog (NativeShadowMerge.records q limit)
local notation "view" => NativeRosterDirectory.build (NativeShadowMerge.records q limit)
local notation "prior" => NativeShadowChildren.build q limit (view)
local notation "ix" => NativeShadowChildren.index q limit (view) (prior)
local notation "build_" => NativeIndexedGroups.rebuild (ix)
local notation "ports" => fun z : Entry (Vertex q) => embed q z.2
local notation "crown" => NativeShadowRootOrder.roots q limit
variable (f : Forest bank)
def word (a : Member rows) := select (ports) (NativeMountedExteriorInstall.names f) a.val.tree.leaves

theorem emitted :
    NativeBufferedForest.run q limit=(crown).map (build_) := by
  have unique (a : NativeRosterDirectory.Compiled rows) : a=view := by
    rcases a with ⟨data,back,proper,exact_⟩;subst data;subst back;rfl
  have same (ready : NativeBufferedForest.Ready rows (embed q) (NativeShadowGroups.height q limit)
      (NativeShadowRouting.planning q limit)) :
      NativeBufferedForest.rebuild q limit ready=(crown).map (build_) := by
    rw [NativeBufferedForest.rebuild_eq,unique ready.idx]
    rfl
  exact same _

theorem roots :
    List.Forall₂ (fun a w => Blocks (ports) (build_ a) w) (crown) ((crown).map (word f)) ∧
      NativeMountedExteriorInstall.names f=((crown).map (word f)).flatten := by
  obtain ⟨ws,yes,eq⟩ := NativeMountedPortBlocks.forest f
  have partition := NativeBufferedForest.partition q limit
  rw [emitted] at yes partition
  have good := List.forall₂_map_left_iff.mp yes
  have coverage : List.Forall₂ (fun (a : Member rows) w => ∀x∈w,ports x∈a.val.tree.leaves) (crown) ws := by
    apply good.imp
    intro a w ok x saved
    exact (NativeIndexedGroups.leaves (ix) a).mem_iff.mp (NativeMountedPortBlocks.inside (ports) (build_ a) w ok x saved)
  have distinct : ((crown).flatMap (fun a => a.val.tree.leaves)).Nodup := by
    have keep := List.Perm.flatMap_left (l:=crown) (fun a _ => NativeIndexedGroups.leaves (ix) a)
    rw [List.flatMap_map] at partition
    exact keep.nodup_iff.mp (partition.nodup_iff.mpr (List.nodup_finRange _))
  have wordEq := parts (fun (a : Member rows) => a.val.tree.leaves) (ports) coverage distinct
  rw [←eq] at wordEq
  change ws=(crown).map (word f) at wordEq
  exact ⟨wordEq ▸ good,eq.trans (congrArg List.flatten wordEq)⟩

theorem children (a : Member rows) {l r : NativeRecordLegs.Outer q} {e} (raw : a.val.tree=l.join e r)
    (hp : e.height≠0) (valid : Blocks (ports) (build_ a) (word f a)) :
    let kids := (ix).children a e.height
    (∀b∈kids,Blocks (ports) (build_ b) (word f b)) ∧ word f a=(kids.map (word f)).flatten := by
  let kids := (ix).children a e.height
  let old := fun (b : Member rows) => b.val.tree.leaves
  obtain ⟨ws,split,eq⟩ := splitGroup (ports) (ix) a raw hp (word f a) valid
  have shape := ((ix).proper a l e r raw).flatMap_right Tree.leaves
  rw [List.flatMap_map,NativeLevelGroups.children_leaves] at shape
  change (kids.flatMap old).Perm (l.leaves++r.leaves) at shape
  have all : (kids.flatMap old).Perm a.val.tree.leaves := by rw [raw];exact shape
  have coverage : List.Forall₂ (fun b w => ∀x∈w,ports x∈old b) kids ws := by
    apply split.imp
    intro b w ok x hx
    exact (NativeIndexedGroups.leaves (ix) b).mem_iff.mp (NativeMountedPortBlocks.inside (ports) (build_ b) w ok x hx)
  have computed := parts old (ports) coverage (all.nodup_iff.mpr (NativeCatalogTours.localData q limit a).unique)
  rw [←eq] at computed
  have actual : ws=kids.map (word f) := computed.trans (List.map_congr_left (by
    intro b atB
    apply nested
    intro z atZ
    exact all.mem_iff.mp (List.mem_flatMap.mpr ⟨b,atB,atZ⟩)))
  rw [actual] at split
  exact ⟨List.forall₂_same.mp (List.forall₂_map_right_iff.mp split),eq.trans (congrArg List.flatten actual)⟩

open NativeMountedExteriorInstall (book group residents pack ordered positions purchased extremes crossings)

theorem receipts (a : Member rows) {l r : NativeRecordLegs.Outer q} {e} (raw : a.val.tree=l.join e r)
    (hp : e.height≠0) :
    ((group (book f) (view) a).map (fun row => (row.src,row.dst)))=
      crossings ((((ix).children a e.height).map (word f)).filterMap extremes) := by
  let d := ((view).data.get (NativeGroupProjection.address rows a)).size
  let clock := NativeShadowFinish.build q limit (view) a l r e raw
  let dir := NativeRosterFinish.directory rows (view) a l r e raw
  let kid := fun i : Fin (d-1+1) => dir.member (clock.order.get i).1
  have order := NativeShadowChildren.exact q limit (view) a (prior) l r e raw
  change (ix).children a e.height=_ at order
  have indexes : (ix).children a e.height=(List.finRange (d-1+1)).map kid := by
    rw [order]
    apply List.ext_getElem
    · simp [NativeFinishRoster.children,d]
    · intro i hi hj
      simp only [NativeFinishRoster.children,List.getElem_map,List.getElem_finRange,Vector.getElem_toList]
      rfl
  have bought : group (book f) (view) a=pack (view) a l r e raw
      (residents (book f) (view) a l r e raw) (ordered (book f) (view) a l r e raw) := by
    unfold group
    split
    next x bad => rw [raw] at bad;contradiction
    next l0 e0 r0 read => cases raw.symm.trans read;simp [hp]
  rw [bought,purchased,positions (book f) (view) a l r e raw (NativeMountedPortBlocks.sorted f),indexes]
  simp only [List.filterMap_map,List.map_map]
  rfl

end UndirectedSSSP.NativeMountedExteriorCoverage
