import NativeSparseGroupGraph
import NativeShadowRouting

/-! Instantiate the sparse child graph on every actual directed planning
occurrence. Zero boundaries have no cheap nonnegative row; positive grid
boundaries and the final infinity boundary use the proved shadow quotient. -/
noncomputable section
namespace UndirectedSSSP.NativeShadowGroups
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeShadowMerge (records)
open NativeGateIndex (table)
open NativeShadowSeeds (input)
open NativeShadowGeometry (Price)
open NativeWideDefining (Vertex)
open NativeShadowRouting (planning)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s} (q : mask.Quotient)
set_option quotPrecheck false
local notation "N" => q.addresses.size
local notation "V" => 4*(8*N)
local notation "H" => (NativeRadialCompiler.referenceGraph q).reference.index.size
local notation "P" => H+V+V

def embed (x : Vertex q) : Fin P := x.natAdd (H+V)

def height (limit : Nat) (h : Fin ((table q limit).values.size+2)) : Price :=
  if h.val=0 then 0 else
    if h.val<(table q limit).values.size+1 then ((table q limit).value (h.val-1):Price) else ⊤

theorem original (limit : Nat) (i : NativeShadowRouting.Occurrence q limit) :
    (planning q limit).get i∈(input q limit).rows := by
  simp [planning,Vector.get]

theorem classes (limit : Nat) (h : Fin ((table q limit).values.size+2))
    (cheap : ∃i,((planning q limit).get i).cost<height q limit h) (x y : Vertex q) :
    NativeMergeHierarchy.Class (NativeIntegerRouting.state (records q limit)) (·<h.val) (embed q x) (embed q y) ↔
      ShadowCompiler.identify (input q limit) (height q limit h) x=
        ShadowCompiler.identify (input q limit) (height q limit h) y := by
  by_cases zero : h.val=0
  · obtain ⟨i,low⟩ := cheap
    have price : height q limit h=0 := by simp [height,zero]
    rw [price] at low
    exact ((not_lt_of_ge (show (0:Price)≤((planning q limit).get i).cost from bot_le)) low).elim
  · by_cases small : h.val<(table q limit).values.size+1
    · let j : Fin (table q limit).values.size := ⟨h.val-1,by omega⟩
      have atJ : j.val+1=h.val := by dsimp [j];omega
      have value : height q limit h=((table q limit).value j.val:Price) := by simp [height,zero,small,j]
      have exact_ := NativeShadowRouting.classes (Q:=Unit) q limit [] j x y
      unfold NativeShadowRouting.place at exact_
      rw [NativeBucketReceipts.same] at exact_
      rw [atJ] at exact_
      rw [value]
      exact exact_
    · have last : h.val=(table q limit).values.size+1 := by have bound := h.isLt;omega
      have value : height q limit h=⊤ := by simp [height,zero,small]
      have exact_ := NativeShadowRouting.root_classes (Q:=Unit) q limit [] x y
      unfold NativeShadowRouting.place at exact_
      rw [NativeBucketReceipts.same] at exact_
      rw [last,value]
      exact exact_

def arcs (limit : Nat) := NativeSparseGroupGraph.run (records q limit) (embed q) (height q limit) (planning q limit)
def graph (limit : Nat) := NativeSparseGroupGraph.graph (records q limit) (embed q) (height q limit) (planning q limit)

theorem acyclic (limit : Nat) : NativeMergeHierarchy.Acyclic (NativeCheapSiblingOrder.indexed (graph q limit) false) :=
  NativeSparseGroupGraph.acyclic (records q limit) (embed q) (height q limit) (planning q limit) (input q limit)
    (NativeShadowGeometry.geometry q (NativeShadowSeeds.seed q limit) (NativeShadowSeeds.back q limit))
    (original q limit) (classes q limit)

theorem edge_count (limit : Nat) : (graph q limit).length≤512*q.packed.size+40*N := by
  exact (NativeSparseGroupGraph.count (records q limit) (embed q) (height q limit) (planning q limit)).trans
    (NativeShadowSeeds.rows_bound q limit)

end UndirectedSSSP.NativeShadowGroups
