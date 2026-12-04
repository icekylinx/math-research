import NativeVariableCertificates
import NativeAtomAssembly
import NativeVariableRun

/-! Compile all genuine variable-gate atoms using one shared leaf
directory and one sparse occurrence partition. Runtime local blocks and
stubs consume those cached arrays rather than rebuilding per edge. -/
noncomputable section
namespace UndirectedSSSP.NativeVariableCenters
set_option maxHeartbeats 2000000
open scoped NNReal BigOperators
open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (geometry)
open NativeRadialCompiler (parameters)
open NativeWideRows (edges mesh macroRow)
open NativeWideDefining (Row Vertex role)
open NativeShadowGeometry (Price blocks)
open NativeVariableCertificates (Node)
open NativeLocalCenters (Occurrence)
open NativeAtomBlock (Block)
open NativeAtomPorts (Atom)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s} (q : mask.Quotient)
set_option quotPrecheck false
local notation "N" => q.addresses.size
local notation "P" => parameters N
local notation "G" => geometry q P
local notation "E" => edges q 4
local notation "M" => mesh q 4
local notation "mac" => macroRow q
abbrev Operation := Occurrence G (role q) (P).guard
def occurrences : List (Operation q) :=
  (NativeWideBlocks.bank E M mac).filterMap (NativeWideDefining.occurrence q)
variable (front back : Vector Price (blocks q))

structure Prepared where
  state : NativeMergeHierarchy.State (4*(8*N)) (NativeVariableAtoms.Handle q) ℝ≥0
  actual : state=NativeVariableAtoms.state q front back
  valid : NativeMergeHierarchy.Valid state
  directory : NativeLeafBlocks.Compiled state
  rows : Vector (List (Operation q)) (4*(8*N))
  partition : rows=NativeAtomRouting.batches directory Occurrence.fromPort (occurrences q)

def prepare : Prepared q front back :=
  let state := NativeVariableRun.build q front back
  let directory := NativeLeafBlocks.build state
  let rows := NativeAtomRouting.batches directory Occurrence.fromPort (occurrences q)
  ⟨state,NativeVariableRun.exact q front back,NativeVariableRun.valid q front back,directory,rows,rfl⟩

structure Local (t : Node q) where
  block : Block (4*(8*N))
  names : block.names.toList=t.leaves
  atom : Atom G (role q ∘ block.names.get) 1 (P).guard

variable {front back} (p : Prepared q front back)

theorem actual_read {r : Vertex q} {t : Node q} (read : p.state.trees.get r=some t) :
    (NativeVariableAtoms.state q front back).trees.get r=some t := by
  rw [←p.actual]
  exact read

def compile (r : Vertex q) (t : Node q) (read : p.state.trees.get r=some t) : Local q t :=
  let block := NativeAtomBlock.build p.directory p.valid r t read
  let names := NativeAtomBlock.exact p.directory p.valid r t read
  ⟨block,names,NativeAtomAssembly.compile t (p.valid.joined r t read) block names (·.height)
    (NativeVariableCertificates.physical q front back (actual_read q p read)) (p.rows.get r)⟩

theorem covered (r : Vertex q) (t : Node q) (read : p.state.trees.get r=some t)
    (e : Operation q) (present : e∈occurrences q) (inside : e.fromPort∈t.leaves ∧ e.toPort∈t.leaves) :
    let local_ := compile q p r t read
    ∃f∈local_.atom.rows,f.demand=e.demand ∧ local_.block.names.get f.fromPort=e.fromPort ∧
      local_.block.names.get f.toPort=e.toPort := by
  have batch := NativeAtomRouting.covered p.directory p.valid Occurrence.fromPort (occurrences q)
    r t read e present inside.1
  rw [←p.partition] at batch
  exact NativeAtomAssembly.covered t (p.valid.joined r t read)
    (NativeAtomBlock.build p.directory p.valid r t read) (NativeAtomBlock.exact p.directory p.valid r t read)
    (·.height) (NativeVariableCertificates.physical q front back (actual_read q p read))
    (p.rows.get r) e batch inside

theorem numbered (r : Vertex q) (t : Node q) (read : p.state.trees.get r=some t)
    {a : Row q} (present : a∈NativeWideBlocks.bank E M mac) {e : Operation q}
    (selected : NativeWideDefining.occurrence q a=some e) (inside : e.fromPort∈t.leaves ∧ e.toPort∈t.leaves) :
    let local_ := compile q p r t read
    ∃f∈local_.atom.rows,f.demand=e.demand ∧ local_.block.names.get f.fromPort=e.fromPort ∧
      local_.block.names.get f.toPort=e.toPort :=
  covered q p r t read e (List.mem_filterMap.mpr ⟨a,present,selected⟩) inside

theorem row_volume : (∑r : Vertex q,(p.rows.get r).length)=(occurrences q).length := by
  rw [p.partition]
  exact NativeAtomRouting.volume p.directory Occurrence.fromPort (occurrences q)

theorem leaf_volume : (∑r : Vertex q,(p.directory.data.get r).size)=4*(8*N) := by
  rw [p.directory.proper]
  exact NativeLeafBlocks.cells p.state p.valid

theorem sizes (r : Vertex q) (t : Node q) (read : p.state.trees.get r=some t) :
    (compile q p r t read).atom.rows.length≤(p.rows.get r).length ∧
      (compile q p r t read).atom.stubs.length=t.links.length :=
  NativeAtomAssembly.sizes t (p.valid.joined r t read)
    (NativeAtomBlock.build p.directory p.valid r t read) (NativeAtomBlock.exact p.directory p.valid r t read)
    (·.height) (NativeVariableCertificates.physical q front back (actual_read q p read)) (p.rows.get r)

end UndirectedSSSP.NativeVariableCenters
