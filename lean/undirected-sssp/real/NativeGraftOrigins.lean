import NativeCallbackOrigins
import NativeGraftInventory
import NativeCappedMemory

/-! Recover each installed callback's original wide-state occurrence.
The source table is built from the same stable scatter as its role
table, so equal roles at different occurrences are never identified.
Its physical host and vertical phase agree with the actual callback. -/

noncomputable section
set_option maxHeartbeats 1800000
set_option quotPrecheck false
namespace UndirectedSSSP.NativeGraftOrigins
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeWideDefining (Vertex role)
open NativeShadowSeeds (seed back)
open NativeVariableCenters (Prepared)
open NativeAtomBank (Bank)
open NativeGraftedClocks (Root Forest)
open NativeGraftedNames (Book Directory rows destination)
open NativeMemoryGraft (Fees Piece)
open NativeCappedForest (ClockTree)
open MarkTree (Site)
open OrderedCuts (rank)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s} {q : mask.Quotient}
  {limit : Nat} {p : Prepared q (seed q limit) (back q limit)} {index : NativeAtomCapIndex.Compiled q limit}
  {ε : ℝ≥0} {b : Bank q limit p index ε}

abbrev sources (one : Book b) (j : Nat) := NativeGraftSourceRows.sources one j

theorem aligned (fees : Fees q ε) (one : Book b) (j : Nat) :
    (sources one j).map (role q)=(NativeMemoryGraft.row fees one j).names := by
  unfold sources NativeGraftSourceRows.sources NativeMemoryGraft.row
  rw [one.stored]
  simp only [NativeGraftedNames.bins,Vector.toArray_map,Array.getElem?_map]
  cases hit : (BusinessIndex.bucketed (destination (rank.lpack one.root.tree)) (rows one.root)).toArray[j]? with
  | none => simp
  | some xs => simp [Function.comp_def]

abbrev pieceOrigin (z : Piece fees b) := z.source

theorem piece_named (z : Piece fees b) (u : Site z.tree) :
    (pieceOrigin z u).map (role q)=z.name u := by
  obtain ⟨one,shell,placed,t,built⟩ := z
  subst t
  subst shell
  exact NativeCallbackOrigins.named _ (sources one) (role q) (aligned fees one) one.root.tree 0 u

abbrev optOrigin (o : Option (Piece fees b)) := NativeMemoryGraft.optSource o

theorem opt_named (o : Option (Piece fees b)) (u : Site (NativeMemoryGraft.optTree o)) :
    (optOrigin o u).map (role q)=NativeMemoryGraft.optName o u := by
  cases o with
  | none => rfl
  | some z => exact piece_named z u

variable {f : Forest b} {d : Directory b f} {fees : Fees q ε}
  (out : NativeMemoryGraft.Output f d fees) (eps : 0<ε)

def origin (i : Nat) (u : Site ((out.forest eps).trees i)) : Option (Vertex q) := optOrigin out.roots[i]? u

theorem named (i : Nat) (u : Site ((out.forest eps).trees i)) :
    (origin out eps i u).map (role q)=(out.forest eps).names i u := opt_named _ u

theorem found (i : Nat) (u : Site ((out.forest eps).trees i)) (a : NativeRoles.Address q.addresses.size)
    (read : (out.forest eps).names i u=some a) :
    ∃v,origin out eps i u=some v ∧ role q v=a := by
  have got := (named out eps i u).trans read
  exact Option.map_eq_some_iff.mp got

theorem physical (i : Nat) (u : Site ((out.forest eps).trees i))
    (a : NativeMemoryJobs.Handle q (out.forest eps))
    (read : (out.forest eps).names i u=some a.role) :
    ∃v,origin out eps i u=some v ∧
      (NativePlanningLegs.points q).site (NativeShadowGroups.embed q v)=
        (NativeCappedMemory.anchors q (NativeRadialCompiler.parameters q.addresses.size) (out.forest eps)).site a ∧
      (NativePlanningLegs.points q).offset (NativeShadowGroups.embed q v)=
        (NativeCappedMemory.anchors q (NativeRadialCompiler.parameters q.addresses.size) (out.forest eps)).offset a := by
  obtain ⟨v,located,tag⟩ := found out eps i u a.role read
  have exact_ := NativePlanningLegs.at_target q v
  have real_ := NativeCappedMemory.projection q (out.forest eps) a
  refine ⟨v,located,?_,?_⟩
  · rw [exact_.1,real_.1]
    change ((NativeRoles.table (NativeGroupedSolve.geometry q (NativeRadialCompiler.parameters q.addresses.size))).get
      (role q v).site).host=_
    rw [tag]
    rfl
  · rw [exact_.2,real_.2,tag]

end UndirectedSSSP.NativeGraftOrigins
