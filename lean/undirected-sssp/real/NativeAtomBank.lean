import NativeVariableClocks

/-! Inventory the genuine variable-gate atoms once. A vertex reads its
owner in the shared root/ordinal directory and then its stored clipped
clock in the root array. Multiple shadow ports never reconstruct the atom. -/

noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1300000
namespace UndirectedSSSP.NativeAtomBank
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeWideDefining (Vertex)
open NativeVariableCertificates (Node)
open NativeShadowSeeds (seed back)
open NativeVariableClocks (Output)
open NativeVariableCenters (Prepared)
open MarkTree (Site)

variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s}
  (q : mask.Quotient) (limit : Nat) (p : Prepared q (seed q limit) (back q limit))
  (index : NativeAtomCapIndex.Compiled q limit) (ε : ℝ≥0)

structure Entry where
  root : Vertex q
  tree : Node q
  stored : p.state.trees.get root=some tree
  out : Output q tree ε
  exact : out=NativeVariableClocks.build q limit p index root tree stored ε

def save (r : Vertex q) (t : Node q) (read : p.state.trees.get r=some t) : Entry q limit p index ε :=
  ⟨r,t,read,NativeVariableClocks.build q limit p index r t read ε,rfl⟩

def cell (r : Vertex q) : Option (Entry q limit p index ε) :=
  match read : p.state.trees.get r with
  | none => none
  | some t => some (save q limit p index ε r t read)

theorem cell_at (r : Vertex q) (t : Node q) (read : p.state.trees.get r=some t) :
    cell q limit p index ε r=some (save q limit p index ε r t read) := by
  unfold cell
  split <;> rename_i h
  · rw [read] at h
    contradiction
  · obtain rfl := Option.some.inj (read.symm.trans h)
    rfl

structure Bank where
  rows : Vector (Option (Entry q limit p index ε)) (4*(8*q.addresses.size))
  exact : ∀r,rows.get r=cell q limit p index ε r

def build : Bank q limit p index ε := ⟨Vector.ofFn (cell q limit p index ε),fun r => Vector.getElem_ofFn r.isLt⟩

variable {q limit p index ε}
def Bank.atSite (b : Bank q limit p index ε) (x : Vertex q) : Option (Entry q limit p index ε) :=
  (p.directory.back.get x).bind (fun i => b.rows.get i.1)

theorem Bank.stored (b : Bank q limit p index ε) (r : Vertex q) (t : Node q) (read : p.state.trees.get r=some t)
    (x : Vertex q) (seen : x∈t.leaves) : b.atSite x=some (save q limit p index ε r t read) := by
  obtain ⟨i,hit,name⟩ := p.directory.covers p.valid x
  have owned := p.directory.named i
  rw [name] at owned
  have same : i.1=r := ((p.valid.cells _ _).mp owned).symm.trans ((p.valid.cells r x).mp ⟨t,read,seen⟩)
  simp only [Bank.atSite,hit,Option.bind_some,same,b.exact,cell_at q limit p index ε r t read]

theorem Bank.total (b : Bank q limit p index ε) (x : Vertex q) :
    ∃e,b.atSite x=some e ∧ x∈e.tree.leaves := by
  obtain ⟨i,_,name⟩ := p.directory.covers p.valid x
  obtain ⟨t,read,found⟩ := p.directory.named i
  rw [name] at found
  exact ⟨save q limit p index ε i.1 t read,b.stored i.1 t read x found,found⟩

def Entry.port (e : Entry q limit p index ε) (x : Vertex q) : Site e.out.clock.tree :=
  e.out.clock.addresses.get (e.out.piece.block.index x)

theorem Entry.legal (e : Entry q limit p index ε) (a : NativeVariableCenters.Operation q)
    (exists_ : a∈NativeVariableCenters.occurrences q) (inside : a.fromPort∈e.tree.leaves ∧ a.toPort∈e.tree.leaves) :
    OrderedCuts.permits (a.demand.fee ε (NativeRadialCompiler.parameters q.addresses.size).guard
      (NativeRoles.table (NativeGroupedSolve.geometry q (NativeRadialCompiler.parameters q.addresses.size))))
      (e.port a.fromPort) (e.port a.toPort) := by
  rcases e with ⟨r,t,read,out,proper⟩
  subst out
  exact NativeVariableClocks.covered q limit p index r t read ε a exists_ inside

end UndirectedSSSP.NativeAtomBank
