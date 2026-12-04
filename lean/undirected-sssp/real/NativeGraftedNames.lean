import NativeGraftedClocks
import NativeGraftRanks
import NativeMarkedFiberJobs

/-! Scatter every actual wide-mode name into its installed physical
leaf. Use a per-root ordinal bucket and a single prefix scan of the
outer pockets; several states may emit into the same bucket. -/

noncomputable section
set_option maxHeartbeats 1600000
set_option quotPrecheck false
namespace UndirectedSSSP.NativeGraftedNames
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeWideDefining (Vertex role)
open NativeShadowSeeds (seed back)
open NativeVariableCenters (Prepared)
open NativeAtomBank (Bank)
open NativeGraftedClocks (Zone Root Forest)
open NativeZeroGraft (plain item)
open NativeCappedForest (ClockTree)
open NativeShadowGroups (embed)
open MarkTree (Site)
open OrderedCuts (rank Location)
open NativeRoles (Address)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s} {q : mask.Quotient}
  {limit : Nat} {p : Prepared q (seed q limit) (back q limit)} {index : NativeAtomCapIndex.Compiled q limit}
  {ε : ℝ≥0} {b : Bank q limit p index ε}

def realPart (i : Fin ((NativeRadialCompiler.referenceGraph q).reference.index.size+4*(8*q.addresses.size)+4*(8*q.addresses.size))) :
    Option (Vertex q) :=
  match NativeShadowMerge.unnumber q i with
  | .inl _ => none
  | .inr v => some v

def labels (z : Zone b) := z.raw.leaves.filterMap realPart

theorem label (z : Zone b) (x : Vertex q) : x∈labels z ↔ embed q x∈z.raw.leaves := by
  constructor
  · intro h
    obtain ⟨j,atJ,eq⟩ := List.mem_filterMap.mp h
    unfold realPart at eq
    cases hj : NativeShadowMerge.unnumber q j with
    | inl _ => rw [hj] at eq;contradiction
    | inr v =>
      rw [hj] at eq
      obtain rfl := Option.some.inj eq
      have same := (congrArg (NativeShadowMerge.number q) hj).symm.trans (NativeShadowMerge.number_unnumber q j)
      change NativeShadowMerge.number q (.inr v)∈z.raw.leaves
      rw [same]
      exact atJ
  · intro h
    apply List.mem_filterMap.mpr
    refine ⟨embed q x,h,?_⟩
    change (match NativeShadowMerge.unnumber q (NativeShadowMerge.number q (.inr x)) with
      | .inl _ => none | .inr y => some y)=some x
    rw [NativeShadowMerge.unnumber_number]

def destination (h : Nat) (a : Vertex q×Nat) : Option (Fin h) := if bound : a.2<h then some ⟨a.2,bound⟩ else none

def rows (r : Root b) := (NativeGraftRanks.scan Zone.tree labels Zone.site r.shell 0 []).2

theorem placed (r : Root b) (u : Site (plain r.shell)) (v : Vertex q) (inside : embed q v∈(item r.shell u).raw.leaves) :
    (v,rank (r.site u v))∈rows r := by
  rcases r with ⟨t,sh,eq,tree,built⟩
  subst tree
  change (v,rank (NativeZeroGraft.port Zone.tree sh none u ((item sh u).site v)))∈_
  rw [NativeGraftRanks.quote]
  simpa only [rows,Nat.zero_add] using NativeGraftRanks.source Zone.tree labels Zone.site sh 0 [] u v ((label _ _).mpr inside)

def bins (r : Root b) :=
  (BusinessIndex.bucketed (destination (rank.lpack r.tree)) (rows r)).map (fun xs => xs.map (fun a => role q a.1))

structure Book (b : Bank q limit p index ε) where
  root : Root b
  names : Vector (List (Address q.addresses.size)) (rank.lpack root.tree)
  stored : names=bins root

def book (r : Root b) : Book b := ⟨r,bins r,rfl⟩

def Book.atLeaf (one : Book b) (u : Site one.root.tree) := one.names.get ⟨rank u,OrderedCuts.rank_lt u⟩

theorem Book.mark (one : Book b) (u : Site (plain one.root.shell)) (v : Vertex q)
    (inside : embed q v∈(item one.root.shell u).raw.leaves) :
    role q v∈one.atLeaf (one.root.site u v) := by
  let pt := one.root.site u v
  let index : Fin (rank.lpack one.root.tree) := ⟨rank pt,OrderedCuts.rank_lt pt⟩
  let data := BusinessIndex.bucketed (destination (rank.lpack one.root.tree)) (rows one.root)
  have read : one.atLeaf pt=(data.get index).map (fun a => role q a.1) := by
    change one.names.get index=_
    rw [one.stored]
    exact Vector.getElem_map _ index.isLt
  rw [read]
  apply List.mem_map.mpr
  refine ⟨(v,rank pt),?_,rfl⟩
  rw [BusinessIndex.bucketed_at]
  apply List.mem_filter.mpr
  exact ⟨placed one.root u v inside,decide_eq_true (dite_eq_left (OrderedCuts.rank_lt pt))⟩

structure Directory (b : Bank q limit p index ε) (f : Forest b) where
  store : Array (Book b)
  exact : store=f.roots.map book

def build (f : Forest b) : Directory b f := ⟨f.roots.map book,rfl⟩

def tree : Option (Book b)→ClockTree
  | none => .vertex false
  | some one => one.root.tree

def marks : (one : Option (Book b))→Site (tree one)→List (Address q.addresses.size)
  | none,_ => []
  | some one,u => one.atLeaf u

variable {f : Forest b} (d : Directory b f)
abbrev trees (i : Nat) := tree d.store[i]?
abbrev tags : NativeOldFibers.Marks q.addresses.size (trees d) := fun i => marks d.store[i]?

theorem size : d.store.size=f.roots.size := by simp [d.exact]

theorem get (i : Fin f.roots.size) : d.store[i.val]?=some (book f.roots[i]) := by
  rw [d.exact,Array.getElem?_map,Array.getElem?_eq_getElem i.isLt]
  rfl

def first : (t : ClockTree)→Site t
  | .vertex v => .vertex v
  | .join l _ _ => .left (first l)

def fallback : Location (trees d) := ⟨0,first _⟩

def view {slot : Option (Book b)} (z : Book b) (stored : slot=some z) (u : Site z.root.tree) : Site (tree slot) := by
  cases stored
  exact u

def location (i : Fin f.roots.size) (u : Site f.roots[i].tree) : Location (trees d) :=
  ⟨i.val,view (book f.roots[i]) (get d i) u⟩

theorem marked (i : Fin f.roots.size) (u : Site (plain f.roots[i].shell)) (v : Vertex q)
    (inside : embed q v∈(item f.roots[i].shell u).raw.leaves) :
    let p := location d i (f.roots[i].site u v)
    role q v∈tags d p.tree p.site := by
  have transport (o : Option (Book b)) (z : Book b) (stored : o=some z) (u : Site z.root.tree) :
      marks o (view z stored u)=z.atLeaf u := by cases stored;rfl
  change role q v∈marks d.store[i.val]? (view (book f.roots[i]) (get d i) (f.roots[i].site u v))
  exact Eq.mpr (congrArg (fun xs => role q v∈xs) (transport _ (book f.roots[i]) (get d i) (f.roots[i].site u v)))
    ((book f.roots[i]).mark u v inside)

theorem shapes (i : Fin f.roots.size) : OrderedCuts.Hierarchy (trees d i.val) := by
  change OrderedCuts.Hierarchy (tree d.store[i.val]?)
  rw [get d i]
  exact f.roots[i].hierarchy

theorem positive (eps : 0<ε) (i : Fin f.roots.size) : CompleteNativeGrid.PositiveWidths (trees d i.val) := by
  change CompleteNativeGrid.PositiveWidths (tree d.store[i.val]?)
  rw [get d i]
  exact f.roots[i].positive eps (f.member i)

end UndirectedSSSP.NativeGraftedNames
