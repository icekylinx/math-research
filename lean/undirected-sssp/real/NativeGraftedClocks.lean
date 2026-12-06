import NativeAtomPockets
import NativeBufferedWidths

/-! Install each actual cached atom in the numerically scheduled forest.
The result retains its source zero-pockets, typed sites of all physical
states and a materialized capped tree per root. Roles sharing a residual
pocket continue to refer to the same leaf. -/

noncomputable section
set_option maxHeartbeats 1700000
set_option quotPrecheck false
namespace UndirectedSSSP.NativeGraftedClocks
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeWideDefining (Vertex)
open NativeShadowSeeds (seed back)
open NativeVariableCenters (Prepared Operation)
open NativeAtomBank (Bank Entry)
open NativeAtomPockets (Pocket)
open NativeZeroGraft (Shell plain groups item put port)
open NativeCappedForest (ClockTree)
open NativeMergeHierarchy (Tree)
open NativeShadowGroups (embed)
open MarkTree (Site)
variable {A B : Type*}
def map (f : A→B) : Shell A→Shell B
  | .pocket a => .pocket (f a)
  | .branch l h r => .branch (map f l) h (map f r)

theorem groups_map (f : A→B) (t : Shell A) : groups (map f t)=(groups t).map f := by
  induction t with
  | pocket => rfl
  | branch l h r il ir => simp only [map,groups,il,ir,List.map_append]

theorem positive_map (f : A→B) (t : Shell A) (live : NativeZeroGraft.Positive t) :
    NativeZeroGraft.Positive (map f t) := by
  induction t with
  | pocket => trivial
  | branch l h r il ir => exact ⟨live.1,il live.2.1,ir live.2.2⟩

variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s} {q : mask.Quotient}
  {limit : Nat} {p : Prepared q (seed q limit) (back q limit)} {index : NativeAtomCapIndex.Compiled q limit}
  {ε : ℝ≥0} (b : Bank q limit p index ε)
local notation "forest" => NativeBufferedForest.run q limit
local notation "width" => NativeBufferedWidths.width index ε

structure Zone where
  raw : Pocket q
  cell : Option (Entry q limit p index ε)
  stored : cell=NativeAtomPockets.chosen b raw

def zone (z : Pocket q) : Zone b := ⟨z,NativeAtomPockets.chosen b z,rfl⟩
variable {b}

def Zone.tree (r : Zone b) : ClockTree := NativeAtomPockets.clock r.cell
def Zone.site (r : Zone b) (x : Vertex q) : Site r.tree := NativeAtomPockets.atRole r.cell x

def stage (b : Bank q limit p index ε) (t : Pocket q) := map (zone b) (NativeZeroGraft.split width t)

theorem pockets (b : Bank q limit p index ε) (t : Pocket q) :
    (groups (stage b t)).map Zone.raw=t.cutSubtrees (fun h => decide (h<1)) := by
  rw [stage,groups_map,List.map_map]
  change (groups (NativeZeroGraft.split width t)).map id=_
  simpa only [List.map_id_fun,id_eq] using NativeZeroGraft.groups_split width t

structure Root (b : Bank q limit p index ε) where
  raw : Pocket q
  shell : Shell (Zone b)
  shell_eq : shell=stage b raw
  tree : ClockTree
  built : tree=put Zone.tree shell none

def install (b : Bank q limit p index ε) (t : Pocket q) : Root b :=
  let shell := stage b t
  ⟨t,shell,rfl,put Zone.tree shell none,rfl⟩

def Root.site (r : Root b) (x : Site (plain r.shell)) (v : Vertex q) : Site r.tree :=
  r.built.symm ▸ port Zone.tree r.shell none x ((item r.shell x).site v)

theorem Root.pockets (r : Root b) : (groups r.shell).map Zone.raw=r.raw.cutSubtrees (fun h => decide (h<1)) := by
  rw [r.shell_eq,NativeGraftedClocks.pockets]

theorem Root.kept (r : Root b) (present : r.raw∈forest) (x : Site (plain r.shell)) :
    (item r.shell x).raw∈NativeCutComponents.cuts forest 1 :=
  List.mem_flatMap.mpr ⟨r.raw,present,r.pockets ▸ List.mem_map_of_mem (NativeZeroGraft.present r.shell x)⟩

theorem Root.hierarchy (r : Root b) : OrderedCuts.Hierarchy r.tree := by
  rw [r.built]
  exact NativeZeroGraft.hierarchy Zone.tree (fun z : Zone b => NativeAtomPockets.hierarchy z.cell) r.shell none

theorem Root.positive (r : Root b) (eps : 0<ε) (actual : r.raw∈forest) : CompleteNativeGrid.PositiveWidths r.tree := by
  rw [r.built,r.shell_eq]
  apply NativeZeroGraft.positive Zone.tree (fun z : Zone b => NativeAtomPockets.positive z.cell) (stage b r.raw) _ none trivial
  apply positive_map
  exact NativeZeroGraft.split_positive _ _ (NativeBufferedWidths.positive index ε eps r.raw actual)

theorem Root.within (r : Root b) (actual : r.raw∈forest) (x : Site (plain r.shell)) (a : Operation q)
    (listed : a∈NativeVariableCenters.occurrences q)
    (both : embed q a.fromPort∈(item r.shell x).raw.leaves ∧ embed q a.toPort∈(item r.shell x).raw.leaves) :
    OrderedCuts.permits (a.demand.fee ε (NativeRadialCompiler.parameters q.addresses.size).guard
      (NativeRoles.table (NativeGroupedSolve.geometry q (NativeRadialCompiler.parameters q.addresses.size))))
      (r.site x a.fromPort) (r.site x a.toPort) := by
  obtain ⟨t,sh,eq,tree,built⟩ := r
  subst tree
  apply NativeZeroGraft.internal
  change OrderedCuts.permits _ (NativeAtomPockets.atRole (item sh x).cell _) (NativeAtomPockets.atRole (item sh x).cell _)
  rw [(item sh x).stored]
  exact NativeAtomPockets.operation b _ ((Root.mk t sh eq _ rfl).kept actual x) a listed both

theorem Root.across (r : Root b) (x y : Site (plain r.shell)) (u v : Vertex q) (fee : ℝ) (apart : x≠y)
    (pay : OrderedCuts.permits fee x y) : OrderedCuts.permits fee (r.site x u) (r.site y v) := by
  obtain ⟨t,sh,eq,tree,built⟩ := r
  subst tree
  exact NativeZeroGraft.external Zone.tree sh none x y _ _ apart pay

structure Forest (b : Bank q limit p index ε) where
  roots : Array (Root b)
  actual : roots.toList=(forest).map (install b)

def build (b : Bank q limit p index ε) : Forest b :=
  let roots := ((NativeBufferedForest.run q limit).map (install b)).toArray
  ⟨roots,List.toList_toArray⟩

theorem Forest.sources (f : Forest b) : f.roots.toList.map Root.raw=forest := by
  rw [f.actual,List.map_map]
  change (forest).map id=forest
  exact List.map_id _

theorem Forest.member (f : Forest b) (r : Fin f.roots.size) : f.roots[r].raw∈forest := by
  rw [←f.sources]
  exact List.mem_map_of_mem (Array.getElem_mem_toList r.isLt)

theorem Forest.find (f : Forest b) (v : Vertex q) :
    ∃(r : Fin f.roots.size) (x : Site (plain f.roots[r].shell)),embed q v∈(item f.roots[r].shell x).raw.leaves := by
  have seen := (NativeBufferedForest.partition q limit).mem_iff.mpr (List.mem_finRange (embed q v))
  rw [←f.sources,List.flatMap_map] at seen
  obtain ⟨r,there,inside⟩ := List.mem_flatMap.mp seen
  obtain ⟨i,bound,atI⟩ := List.mem_iff_getElem.mp there
  let pos : Fin f.roots.size := ⟨i,by simpa using bound⟩
  have load : f.roots[pos]=r := atI
  rw [←load] at inside
  change embed q v∈f.roots[pos].raw.leaves at inside
  have part := NativeForestVolume.cut_names (fun h => decide (h<1)) (f.roots[pos].raw)
  rw [←part,←(f.roots[pos]).pockets,List.flatMap_map] at inside
  obtain ⟨z,entry,inZ⟩ := List.mem_flatMap.mp inside
  obtain ⟨x,same⟩ := NativeZeroGraft.reached _ _ entry
  exact ⟨pos,x,same ▸ inZ⟩

variable (q) (limit) (ε)
def run :=
  let p := NativeVariableCenters.prepare q (seed q limit) (back q limit)
  let index := NativeAtomCapIndex.build q limit
  let b := NativeAtomBank.build q limit p index ε
  build b

end UndirectedSSSP.NativeGraftedClocks
