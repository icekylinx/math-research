import NativeLargeGateSeeds
import NativeMergeObserver
import NativeAtomBlock
import NativeAtomRouting

/-! Assemble all local variable-gate subatoms by one union pass over
the genuine qualifying arcs. The joins save the physical row that
connected them. A shared leaf directory and once-bucketed outgoing
rows serve all subsequent local compilers. -/
noncomputable section
namespace UndirectedSSSP.NativeLargeSubatoms
open scoped NNReal BigOperators
open OriginalSSSP (Edges)
open TruncatedPrim (Connected)
open NativeLargePivots (Stage)
open NativeLargeGateGeometry (bank mac Price positions projected)
open NativeLargeGateSeeds (input gates)
open NativeWideBlocks (index price reset)
open NativeMergeHierarchy (Link Tree)
open LocalCopies (Arc)
open Bottleneck (Path)
variable {n m j : Nat} {es : Edges n m} {conn : Connected (OriginalLocal.tagged es)} {s : Fin n}
variable (p : Stage es conn s j) (pos : ∀i,0<(es.get i).weight)
variable (out : NativeSmallBranchInput.Result (NativeAuxiliaryForest.input p pos))

def taken : List (Arc n m) :=
  let names := positions p pos out
  let amounts := gates p pos out
  let classifier := mac p pos out
  (bank p pos out).filter (fun a =>
    let x := index a.tail
    let y := index a.head
    !(reset classifier a) && decide (names.get x=names.get y ∧ (price es a:Price)<max (amounts.get x) (amounts.get y)))

theorem selected (a : Arc n m) : a∈taken p pos out ↔ a∈bank p pos out ∧
    ShadowCompiler.sameRow (input p pos out) (projected (es:=es) (mac p pos out) a) := by
  simp only [taken,List.mem_filter,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq,NativeLargeGateSeeds.read]
  rfl

def link (a : Arc n m) : Link (4*n) (Arc n m) Nat := ⟨index a.tail,index a.head,a,0⟩
def links := (taken p pos out).map link
theorem ordered : (links p pos out).Pairwise (fun a b => a.height≤b.height) := by
  apply List.pairwise_iff_getElem.mpr
  intro i h j k _
  simp [links,link]

def events : List (NativeMergeObserver.Event (4*n) (Arc n m) Nat Unit) := (links p pos out).map .link
def run := NativeMergeObserver.run (NativeMergeHierarchy.initial (4*n)) (events p pos out)
abbrev state := (run p pos out).state

theorem built : state p pos out=NativeMergeHierarchy.build (links p pos out) := by
  let cast := NativeMergeObserver.Event.link (n:=4*n) (Q:=Unit) (I:=Arc n m) (W:=Nat)
  have take_ (ls : List (Link (4*n) (Arc n m) Nat)) (st : NativeMergeHierarchy.State (4*n) (Arc n m) Nat) :
      (NativeMergeObserver.run st (ls.map cast)).state=ls.foldl NativeMergeHierarchy.step st := by
    induction ls generalizing st with
    | nil => rfl
    | cons e more ih => exact ih _
  exact take_ _ _

theorem valid : NativeMergeHierarchy.Valid (state p pos out) := built p pos out ▸ NativeMergeHierarchy.build_valid _

abbrev Step := ThresholdComponents.arc (ShadowCompiler.atoms (input p pos out))
abbrev Node (n m : Nat) := Tree (4*n) (Arc n m) Nat

theorem arc (x y : Fin (4*n)) : NativeMergeHierarchy.Arc (links p pos out) (fun _ => True) x y ↔ Step p pos out x y := by
  rw [show Step p pos out x y ↔ _ from ShadowCompiler.atom_iff _]
  constructor
  · rintro ⟨e,found,_,way⟩
    obtain ⟨a,stored,rfl⟩ := List.mem_map.mp found
    obtain ⟨real,allowed⟩ := (selected p pos out a).mp stored
    refine ⟨projected (es:=es) (mac p pos out) a,List.mem_map.mpr ⟨a,real,rfl⟩,allowed,?_⟩
    exact way.elim (fun h => .inl ⟨h.1.symm,h.2.symm⟩) (fun h => .inr ⟨h.2.symm,h.1.symm⟩)
  · rintro ⟨e,listed,qualifies,way⟩
    obtain ⟨a,real,rfl⟩ := List.mem_map.mp listed
    refine ⟨link a,List.mem_map.mpr ⟨a,(selected p pos out a).mpr ⟨real,qualifies⟩,rfl⟩,trivial,?_⟩
    exact way.elim (fun h => .inl ⟨h.1.symm,h.2.symm⟩) (fun h => .inr ⟨h.2.symm,h.1.symm⟩)

theorem materialized (x y : Fin (4*n)) : Path (Step p pos out) x y ↔ ∃r t,
    (state p pos out).trees.get r=some t ∧ x∈t.leaves ∧ y∈t.leaves := by
  rw [built]
  have exact_ := NativeMergeHierarchy.build_exact (links p pos out) (ordered p pos out) (fun _ => True) (fun _ _ => trivial) x y
  constructor
  · intro path
    obtain ⟨r,t,read,cut⟩ := exact_.mpr (path.mono (fun e => (arc p pos out _ _).mpr e))
    exact ⟨r,t,read,t.cut_inside _ cut⟩
  · rintro ⟨r,t,read,atX,atY⟩
    exact (exact_.mp ⟨r,t,read,t.cut_whole _ (fun _ _ => trivial) atX atY⟩).mono (fun e => (arc p pos out _ _).mp e)

theorem original {r : Fin (4*n)} {t : Node n m} (read : (state p pos out).trees.get r=some t)
    {e} (inside : e∈t.links) : ∃a∈taken p pos out,e=link a := by
  rw [built] at read
  have found := NativeMergeHierarchy.forest_link (ordered p pos out) ((NativeMergeHierarchy.mem_forest _ _).mpr ⟨r,read⟩) inside
  obtain ⟨a,mem,eq⟩ := List.mem_map.mp found
  exact ⟨a,mem,eq.symm⟩

def directory := NativeLeafBlocks.build (state p pos out)

def batches :=
  let parts := directory p pos out
  NativeAtomRouting.batches parts (fun a : Arc n m => index a.tail) (bank p pos out)

theorem leaves : (∑ r : Fin (4*n),((directory p pos out).data.get r).size)=4*n := by
  rw [(directory p pos out).proper]
  exact NativeLeafBlocks.cells _ (valid p pos out)

theorem row_volume : (∑r : Fin (4*n),((batches p pos out).get r).length)=(bank p pos out).length :=
  NativeAtomRouting.volume ..

theorem work : (run p pos out).reads≤16*(8*m+4*n)+(4*n)*(Accounting.L (4*n)+3) := by
  have bound := NativeMergeObserver.linear_queries (events p pos out)
  have size := NativeLargeShellBank.size p pos out
  have raw := List.length_filter_le (l:=bank p pos out) (p:=fun a => !(reset (mac p pos out) a) && decide
    ((positions p pos out).get (index a.tail)=(positions p pos out).get (index a.head) ∧
      (price es a:Price)<max ((gates p pos out).get (index a.tail)) ((gates p pos out).get (index a.head))))
  change (taken p pos out).length≤(bank p pos out).length at raw
  simp only [events,links,List.length_map] at bound
  exact bound.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 16 (raw.trans size)) _)

end UndirectedSSSP.NativeLargeSubatoms
