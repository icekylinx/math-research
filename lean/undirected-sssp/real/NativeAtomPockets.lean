import NativeAtomBank
import NativeBufferedCuts
import NativeZeroGraft

/-! Select one stored local clock for each maximal zero pocket of
the actual scheduled outer forest. A residual zero-gate pocket uses
one physical leaf, to which every contained real role may be marked. -/

noncomputable section
set_option maxHeartbeats 2200000
set_option quotPrecheck false
namespace UndirectedSSSP.NativeAtomPockets
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeWideDefining (Vertex)
open NativeShadowSeeds (seed back)
open NativeVariableCenters (Prepared Operation)
open NativeAtomBank (Bank Entry)
open NativeCappedForest (ClockTree)
open NativeShadowMerge (number unnumber)
open NativeShadowGroups (embed)
open NativeCertificateOrder (start)
open MarkTree (Site)
open NativeMergeHierarchy (Tree)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s} (q : mask.Quotient)
abbrev Pocket := Tree ((NativeRadialCompiler.referenceGraph q).reference.index.size+4*(8*q.addresses.size)+4*(8*q.addresses.size)) Unit Nat
variable {q} {limit : Nat} {p : Prepared q (seed q limit) (back q limit)} {index : NativeAtomCapIndex.Compiled q limit}
  {ε : ℝ≥0} (b : Bank q limit p index ε) (z : Pocket q)
local notation "forest" => NativeBufferedForest.run q limit
local notation "price" => ShadowCompiler.price (NativeShadowSeeds.input q limit)

def chosen : Option (Entry q limit p index ε) :=
  match unnumber q (start z).val with
  | .inl _ => none
  | .inr x => if index.values.get x=0 then none else b.atSite x

def clock : Option (Entry q limit p index ε)→ClockTree
  | none => .vertex false
  | some e => e.out.clock.tree

def atRole : (cell : Option (Entry q limit p index ε))→Vertex q→Site (clock cell)
  | none,_ => .vertex false
  | some e,x => e.port x

theorem positive (v : Option (Entry q limit p index ε)) : CompleteNativeGrid.PositiveWidths (clock v) := by
  cases v with
  | none => trivial
  | some e => exact e.out.clock.positive

theorem hierarchy (v : Option (Entry q limit p index ε)) : OrderedCuts.Hierarchy (clock v) := by
  cases v with
  | none => trivial
  | some e => exact e.out.clock.ordered

theorem picked {e : Entry q limit p index ε} (read : chosen b z=some e) :
    ∃x : Vertex q,embed q x∈z.leaves ∧ price x≠0 ∧ x∈e.tree.leaves := by
  unfold chosen at read
  cases label : unnumber q (start z).val with
  | inl shadow => rw [label] at read;contradiction
  | inr x =>
    rw [label] at read
    by_cases free : index.values.get x=0
    · simp [free] at read
    · simp only [ite_eq_right free] at read
      obtain ⟨other,lookup,inside⟩ := b.total x
      obtain rfl := Option.some.inj (lookup.symm.trans read)
      have same : embed q x=(start z).val := (congrArg (number q) label).symm.trans (NativeShadowMerge.number_unnumber q _)
      exact ⟨x,same ▸ (start z).property,fun h => free ((index.actual x).trans h),inside⟩

theorem contains (kept : z∈NativeCutComponents.cuts forest 1) {e : Entry q limit p index ε}
    (read : chosen b z=some e) (v : Vertex q) (member : embed q v∈z.leaves) : v∈e.tree.leaves := by
  obtain ⟨x,atX,warm,own⟩ := picked b z read
  have stored := NativeVariableCenters.actual_read q p e.stored
  obtain ⟨y,inside,eq⟩ := (NativeBufferedCuts.closed stored z kept own atX warm (.inr v)).mp member
  exact Sum.inr.inj eq ▸ inside

theorem installed (kept : z∈NativeCutComponents.cuts forest 1) {x : Vertex q}
    (atX : embed q x∈z.leaves) {r : Vertex q} {t : NativeVariableCertificates.Node q}
    (read : p.state.trees.get r=some t) (own : x∈t.leaves) (warm : price x≠0) :
    chosen b z=some (NativeAtomBank.save q limit p index ε r t read) := by
  have stored := NativeVariableCenters.actual_read q p read
  have tip : number q (unnumber q (start z).val)∈z.leaves := by
    rw [NativeShadowMerge.number_unnumber]
    exact (start z).property
  obtain ⟨y,atY,eq⟩ := (NativeBufferedCuts.closed stored z kept own atX warm _).mp tip
  have common := NativeVariableGates.common q (seed q limit) (back q limit) stored own atY
  have paid : index.values.get y≠0 := fun zero => warm (common.trans ((index.actual y).symm.trans zero))
  simp only [chosen,eq,ite_eq_right paid]
  exact b.stored r t read y atY

theorem residual (kept : z∈NativeCutComponents.cuts forest 1) (empty : chosen b z=none)
    (x : Vertex q) (inside : embed q x∈z.leaves) : price x=0 := by
  by_contra warm
  obtain ⟨e,_,own⟩ := b.total x
  exact (by rw [installed b z kept inside e.stored own warm] at empty;contradiction)

theorem operation (kept : z∈NativeCutComponents.cuts forest 1) (a : Operation q)
    (listed : a∈NativeVariableCenters.occurrences q)
    (both : embed q a.fromPort∈z.leaves ∧ embed q a.toPort∈z.leaves) :
    OrderedCuts.permits (a.demand.fee ε (NativeRadialCompiler.parameters q.addresses.size).guard
      (NativeRoles.table (NativeGroupedSolve.geometry q (NativeRadialCompiler.parameters q.addresses.size))))
      (atRole (chosen b z) a.fromPort) (atRole (chosen b z) a.toPort) := by
  cases h : chosen b z with
  | none => trivial
  | some e => exact e.legal a listed ⟨contains b z kept h _ both.1,contains b z kept h _ both.2⟩

end UndirectedSSSP.NativeAtomPockets
