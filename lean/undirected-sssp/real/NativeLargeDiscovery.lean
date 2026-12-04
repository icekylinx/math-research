import NativeLargeSubatomPrograms
import NativeSubatomClockForest

/-! Materialize the ordered ordinary children inside the large
recursive directory. Empty roots and actual base-mode children never
allocate a discovery table. Each retained finite child gets its own
compact names, marks, and normalized ordered trees. -/
noncomputable section
namespace UndirectedSSSP.NativeLargeDiscovery
open scoped NNReal BigOperators
open OriginalSSSP (Edges)
open TruncatedPrim (Connected)
open NativeLargePivots (Stage)
open NativeLargeSubatoms (Node state directory)
open NativeLargeSubatomGraph (graph block connected)
open NativeMergeHierarchy (Tree)
open NativeDiscoveryTables (Cell)

structure Ordered where
  sites : Nat
  cells : Array (Option (Cell sites))
  forest : List (Tree sites Unit Nat)
  measured : Nat

set_option quotPrecheck false
open NativeMergeHierarchy (Link)
open NativeDiscoveryDirectory (Cache)

def ordered {k v w b : Nat} {I D : Type*} [LinearOrder D] (rs : List (Link k I (Fin b)))
    (embed : Fin v→Fin k) (height : Fin (b+1)→D) (planning : Vector (ShadowCompiler.Row (Fin v) D) w)
    (price : Fin w→ℝ≥0) (fee : Link k I Nat→ℝ≥0) (cache : Cache rs embed height planning price fee)
    (full : (NativePhysicalPreorder.run (NativeIntegerRouting.state rs)).sites.Perm (List.finRange k))
    (dag : NativeMergeHierarchy.Acyclic (NativeCheapSiblingOrder.indexed (NativeSparseGroupGraph.graph rs embed height planning) false)) : Ordered :=
  let marks := NativeDiscoveryTables.table rs embed height planning price fee cache
  let kids := Vector.ofFn (fun p => NativeDiscoveryHierarchy.read rs embed height planning price fee cache p (marks.get p))
  let directory : NativeChildBuckets.Index (NativeCatalogBoundaries.catalog rs) :=
    ⟨kids,(NativeDiscoveryHierarchy.index rs embed height planning price fee cache full dag).proper⟩
  let result := cache.ready.roots.map (NativeIndexedGroups.rebuild directory)
  let measured := (marks.toList.map (fun z => 1+z.elim 0 Cell.ops)).sum
  ⟨k,marks.toArray,result,measured⟩

def compile {v e : Nat} (es : Edges v e) (conn : Connected (OriginalLocal.tagged es)) (site : Fin v) (j C : Nat) (positive : 0<C) : Option Ordered :=
  if NativeLocalModes.mode v j=.recursive then
    some (ordered (NativeSubatomClockRouting.rows es conn site j C positive) (NativeSubatomSparseInput.place es conn site j)
      (NativeSubatomClockRouting.price es conn site j C positive) (NativeSubatomSparseInput.planning es conn site j)
      (NativeSubatomClockDispatch.weight es conn site j) (fun e => NativeSubatomScaleSource.fee es conn site j e.id)
      (NativeSubatomClockDispatch.prepare es conn site j C positive) (NativeSubatomClockPhysical.preorder es conn site j C positive)
      (NativeSubatomClockLayers.acyclic es conn site j C positive))
  else none

theorem cost {v e : Nat} (es : Edges v e) (conn : Connected (OriginalLocal.tagged es)) (site : Fin v) (j C : Nat) (positive : 0<C) :
    (compile es conn site j C positive).elim 0 Ordered.measured≤48*e+184*v+3 := by
  unfold compile
  split
  · exact NativeSubatomClockForest.paid es conn site j C positive
  · exact Nat.zero_le _

variable {n m j : Nat} {es : Edges n m} {conn : Connected (OriginalLocal.tagged es)} {s : Fin n}
variable (p : Stage es conn s j) (pos : ∀i,0<(es.get i).weight)
variable (out : NativeSmallBranchInput.Result (NativeAuxiliaryForest.input p pos)) (C : Nat) (positive : 0<C)
set_option quotPrecheck false
local notation "V" => fun r => ((directory p pos out).data.get r).size
local notation "M" => fun r => (NativeLargeInternalRows.rows p pos out r).length

def root (r : Fin (4*n)) : Option Ordered :=
  match h : (state p pos out).trees.get r with
  | none => none
  | some _ => compile (graph p pos out h) (connected p pos out h) ⟨0,(block p pos out h).positive⟩ j C positive

def catalog := Vector.ofFn (root p pos out C positive)

theorem read (r : Fin (4*n)) : (catalog p pos out C positive).get r=root p pos out C positive r := Vector.getElem_ofFn r.isLt

theorem work : (∑r : Fin (4*n),(1+((catalog p pos out C positive).get r).elim 0 Ordered.measured))≤48*(8*m+4*n)+188*(4*n) := by
  have each (r : Fin (4*n)) : 1+((catalog p pos out C positive).get r).elim 0 Ordered.measured≤48*M r+184*V r+4 := by
    rw [read,root]
    split
    · change 1+0≤_;omega
    next t h =>
      have local_ := cost (graph p pos out h) (connected p pos out h) ⟨0,(block p pos out h).positive⟩ j C positive
      change _≤48*M r+184*V r+3 at local_
      omega
  apply (Finset.sum_le_sum (s:=Finset.univ) (fun r _ => each r)).trans
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,NativeLargeSubatoms.leaves]
  have vol := (NativeLargeInternalRows.total p pos out).trans (NativeLargeShellBank.size p pos out)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  change 48*(∑r : Fin (4*n),(NativeLargeInternalRows.rows p pos out r).length)+184*(4*n)+(4*n)*4≤_
  omega

end UndirectedSSSP.NativeLargeDiscovery
