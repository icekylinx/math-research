import NativeShadowFinish
import NativeFinishRoster
import NativeIndexedGroups

/-! Cache the actual parent packets by catalog address. The clock tree
reads the exact descriptor order used by the physical gap table. The
native merge forest keeps its certificate and numbered original edges. -/

noncomputable section
set_option maxHeartbeats 1800000
set_option quotPrecheck false
namespace UndirectedSSSP.NativeShadowChildren
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeMergeHierarchy (Link Tree)
open NativeGroupKeys (Member)
open NativeCatalogBoundaries (catalog)
open NativeGroupProjection (address)
open NativeRosterDirectory (Compiled)
open NativeGapRelease (Children)
open NativeClockGaps (Anchors)
open OriginalOutput (Graph)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s} (q : mask.Quotient) (limit : Nat)
local notation "rows" => NativeShadowMerge.records q limit
local notation "G" => NativeSelectedPaths.graph q.numerical
local notation "pts" => NativePlanningLegs.points q
local notation "T" => NativeRecordLegs.Outer q

structure Packet (M : Type*) {A V J : Type*} (graph : Graph V ℝ≥0 J) (points : Anchors A V) where
  kids : List M
  clock : Option ((gaps : Nat) × Children graph points gaps)

variable (idx : Compiled (NativeShadowMerge.records q limit))
  (a : Member (NativeShadowMerge.records q limit))

def packet : Packet (Member rows) G pts :=
  match read : a.val.tree with
  | .leaf _ => ⟨[],none⟩
  | .join l e r =>
    let out := NativeShadowFinish.build q limit idx a l r e read
    ⟨NativeFinishRoster.children out (idx.kids (address rows a)),some ⟨_,out.clock⟩⟩

theorem at_join (l r : T) (e) (read : a.val.tree=.join l e r) :
    let out := NativeShadowFinish.build q limit idx a l r e read
    packet q limit idx a =
      ⟨NativeFinishRoster.children out (idx.kids (address rows a)),some ⟨_,out.clock⟩⟩ := by
  unfold packet
  split
  next impossible => cases impossible.symm.trans read
  next l' e' r' actual =>
    obtain ⟨rfl,rfl,rfl⟩ := Tree.join.inj (actual.symm.trans read)
    rfl

def writes := (catalog rows).entries.attach.map (fun a => (address rows a,packet q limit idx a))

structure Bank (idx : Compiled (NativeShadowMerge.records q limit)) where
  table : Vector (Option (Packet (Member rows) G pts)) ((catalog rows).slots+1)
  saved : ∀a,table.get (address rows a)=some (packet q limit idx a)

def build : Bank q limit idx :=
  ⟨NativeMergePointers.scatter (writes q limit idx),fun a => by
    apply NativeMergePointers.scatter_read
    · exact List.mem_map.mpr ⟨a,List.mem_attach _ a,rfl⟩
    · intro other seen
      obtain ⟨b,_,eq⟩ := List.mem_map.mp seen
      have same := NativeGroupProjection.address_injective rows (congrArg Prod.fst eq)
      subst b
      exact (congrArg Prod.snd eq).symm⟩

variable (bank : Bank q limit idx)

def arrays := bank.table.map (fun group => (group.map Packet.kids).getD [])

theorem at_parent : (arrays q limit idx bank).get (address rows a)=(packet q limit idx a).kids := by
  change (bank.table.map (fun group => (group.map Packet.kids).getD []))[(address rows a).val]=_
  rw [Vector.getElem_map]
  change ((bank.table.get (address rows a)).map Packet.kids).getD []=_
  simp [bank.saved]

theorem parent_of_kid (i : Fin (idx.data.get (address rows a)).size) :
    NativeForestCatalog.parent (catalog rows) ((idx.kids (address rows a)).get i)=address rows a := by
  let member := (idx.kids (address rows a)).get i
  obtain ⟨slot,load,_,bound⟩ := idx.covered member
  exact bound.symm.trans (congrArg Sigma.fst (Option.some.inj (load.symm.trans (idx.read (address rows a) i))))

theorem exact (l r : T) (e) (read : a.val.tree=.join l e r) :
    NativeChildBuckets.lookup (catalog rows) (arrays q limit idx bank) a e.height=
      NativeFinishRoster.children (NativeShadowFinish.build q limit idx a l r e read) (idx.kids (address rows a)) := by
  let out := NativeShadowFinish.build q limit idx a l r e read
  let roster := idx.kids (address rows a)
  have remap := NativeFinishRoster.perm out (NativeRosterFinish.size_positive rows idx a l r e read) roster
  change ((arrays q limit idx bank).get (address rows a)).filter _=_
  rw [at_parent,at_join q limit idx a l r e read]
  apply List.filter_eq_self.mpr
  intro x seen
  obtain ⟨j,eq⟩ := List.mem_iff_get.mp (remap.mem_iff.mp seen)
  let i : Fin (idx.data.get (address rows a)).size := ⟨j.val,by simpa [roster] using j.isLt⟩
  have atI : roster.get i=x := eq
  have owner := (NativeRosterChildren.parent_group rows x a l r e read).mp
    (atI ▸ parent_of_kid q limit idx a i)
  exact decide_eq_true owner

def index : NativeChildBuckets.Index (catalog rows) :=
  ⟨arrays q limit idx bank,fun a l e r read => by
    rw [exact q limit idx a bank l r e read]
    exact ((NativeFinishRoster.perm (NativeShadowFinish.build q limit idx a l r e read)
      (NativeRosterFinish.size_positive rows idx a l r e read) (idx.kids (address rows a))).map
        (fun x => x.val.tree)).trans (NativeRosterChildren.Compiled.children idx a l r e read)⟩

def rebuild := NativeIndexedGroups.rebuild (index q limit idx bank) a

theorem names : (rebuild q limit idx a bank).leaves.Perm a.val.tree.leaves := NativeIndexedGroups.leaves ..

theorem cuts (allowed : Nat→Prop) (down : ∀{x y},x≤y → allowed y → allowed x) (x y) :
    (rebuild q limit idx a bank).Cut allowed x y ↔ a.val.tree.Cut allowed x y := NativeIndexedGroups.cuts (index q limit idx bank) a allowed down x y

theorem join (l r : T) (e) (read : a.val.tree=.join l e r) :
    let roster := NativeFinishRoster.children (NativeShadowFinish.build q limit idx a l r e read) (idx.kids (address rows a))
    rebuild q limit idx a bank=NativeLevelGroups.bundle e.height (.leaf e.tail)
      (roster.map (fun c => rebuild q limit idx c bank)) := by
  rw [rebuild,NativeIndexedGroups.join (index q limit idx bank) a l r e read]
  have order := exact q limit idx a bank l r e read
  change NativeChildBuckets.Index.children (index q limit idx bank) a e.height=_ at order
  rw [order]
  congr 1
  simp [rebuild]

end UndirectedSSSP.NativeShadowChildren
