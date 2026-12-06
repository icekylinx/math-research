import NativeDiscoveryTables
import NativeIndexedGroups

/-! Rebuild each normalized ordinary body from the actual numerical
finish records. Each cached natural child ordinal is checked against
its own directory before the physical subtree pointer is read. -/
noncomputable section
set_option quotPrecheck false
namespace UndirectedSSSP.NativeDiscoveryHierarchy
open scoped NNReal
open NativeMergeHierarchy (Link Tree Acyclic)
open NativeGroupProjection (address)
open NativeRosterDirectory (Parent)
open NativeGroupKeys (Member)
open NativeDiscoveryDirectory (Cache)
open NativeDiscoveryTables (table Cell)
variable {n v w b : Nat} {I D : Type*} [LinearOrder D]
variable (rs : List (Link n I (Fin b))) (embed : Fin v→Fin n) (height : Fin (b+1)→D)
  (planning : Vector (ShadowCompiler.Row (Fin v) D) w) (price : Fin w→ℝ≥0) (fee : Link n I Nat→ℝ≥0)
variable (cache : Cache rs embed height planning price fee)
local notation "idx" => cache.ready.idx
local notation "cat" => NativeCatalogBoundaries.catalog rs
local notation "pre" => (NativePhysicalPreorder.run (NativeIntegerRouting.state rs)).sites
local notation "adj" => NativeCheapSiblingOrder.indexed (NativeSparseGroupGraph.graph rs embed height planning) false
local notation "exec" => NativeDiscoveryDirectory.run rs embed height planning price fee cache
local notation "pack" => table rs embed height planning price fee cache

def read (p : Parent rs) (entry : Option (Cell n)) : List (Member rs) :=
  let kids := (idx).kids p
  entry.elim [] (fun cell => cell.marks.filterMap (fun q => kids[q.1]?))

def arrays := let built := pack
  Vector.ofFn (fun p => read rs embed height planning price fee cache p (built.get p))

variable (a : Member rs) (l r : Tree n I Nat) (e : Link n I Nat) (stored : a.val.tree=.join l e r)
local notation "p" => address rs a
local notation "kids" => (idx).kids p
local notation "yes" => NativeRosterFinish.size_positive rs idx a l r e stored
local notation "start" => cache.label ⟨p,⟨0,yes⟩⟩

theorem named :
    (arrays rs embed height planning price fee cache).get p=
      ((exec p start).marks.map Prod.fst).map (kids).get := by
  have real : (p).val≠(cat).slots := Nat.ne_of_lt ((cat).bounded a.val a.property)
  unfold arrays
  rw [show (Vector.ofFn _).get p=_ from Vector.getElem_ofFn (p).isLt,NativeDiscoveryTables.written rs embed height planning price fee cache p real yes]
  simp only [read,Option.elim_some,List.filterMap_map,List.map_map]
  induction (exec p start).marks with
  | nil => rfl
  | cons h marks ih =>
    have atH : (kids)[h.1.val]?=some ((kids).get h.1) :=
      getElem?_pos (kids) h.1.val h.1.isLt
    simpa only [List.filterMap_cons,List.map_cons,Function.comp_apply,atH] using
      congrArg (List.cons ((kids).get h.1)) ih

include stored in
theorem children (full : (pre).Perm (List.finRange n)) (global_ : Acyclic adj) :
    (NativeChildBuckets.lookup (cat) (arrays rs embed height planning price fee cache) a e.height).Perm (kids).toList := by
  have names := (NativeDiscoveryOccurrences.legal rs embed height planning price fee cache p full global_ start).1.map (kids).get
  have same : (List.finRange ((idx).data.get p).size).map (kids).get=(kids).toList := by
    apply List.ext_getElem
    · simp
    · intro i hi hj
      simp only [List.getElem_map,List.getElem_finRange,Vector.getElem_toList]
      rfl
  rw [same] at names
  change (((arrays rs embed height planning price fee cache).get p).filter _).Perm _
  rw [named rs embed height planning price fee cache a l r e stored]
  rw [List.filter_eq_self.mpr ?_]
  · exact names
  intro child present
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp present
  obtain ⟨q,lookup,_,parent⟩ := (idx).covered ((kids).get i)
  have anchor := parent.symm.trans (congrArg Sigma.fst (Option.some.inj (lookup.symm.trans ((idx).read p i))))
  exact decide_eq_true ((NativeRosterChildren.parent_group rs _ a l r e stored).mp anchor)

def index (full : (pre).Perm (List.finRange n)) (global_ : Acyclic adj) : NativeChildBuckets.Index (cat) :=
  ⟨arrays rs embed height planning price fee cache,fun a l e r stored =>
    ((children rs embed height planning price fee cache a l r e stored full global_).map (fun q => q.val.tree)).trans
      (NativeRosterChildren.Compiled.children (idx) a l r e stored)⟩

def forest (full : (pre).Perm (List.finRange n)) (global_ : Acyclic adj) :=
  let rebuilt := index rs embed height planning price fee cache full global_
  cache.ready.roots.map (NativeIndexedGroups.rebuild rebuilt)

end UndirectedSSSP.NativeDiscoveryHierarchy
