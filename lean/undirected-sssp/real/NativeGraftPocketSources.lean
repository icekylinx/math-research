import NativeGraftOrigins

/-! Invert the actual stable source scatter. A named physical occurrence
belongs to the particular zero pocket which supplied its old terminal. -/

noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1600000
namespace UndirectedSSSP.NativeGraftPocketSources
open NativeZeroGraft (Shell plain item)
open NativeCappedForest (ClockTree)
open MarkTree (Site)
open NativeGraftRanks (scan offset size)
open OrderedCuts (rank)
variable {A X : Type*} (patch : A→ClockTree) (labels : A→List X) (atLeaf : (a : A)→X→Site (patch a))

theorem trace (s : Shell A) (lo : Nat) (tail : List (X×Nat)) (v : X) (j : Nat)
    (found : (v,j)∈(scan patch labels atLeaf s lo tail).2) :
    (v,j)∈tail ∨ ∃x : Site (plain s),v∈labels (item s x) ∧
      j=lo+offset patch s x+rank (atLeaf (item s x) v) := by
  induction s generalizing lo tail with
  | pocket a =>
    rw [scan,NativeGraftRanks.emitted] at found
    rcases List.mem_append.mp found with emit|old
    · obtain ⟨z,seen,eq⟩ := List.mem_map.mp emit
      obtain rfl := congrArg Prod.fst eq
      refine .inr ⟨.vertex false,seen,?_⟩
      change j=lo+0+rank (atLeaf a z)
      rw [Nat.add_zero];exact (congrArg Prod.snd eq).symm
    · exact .inl old
  | branch l h r il ir =>
    rcases ir _ _ found with prior|⟨y,seen,same⟩
    · rcases il _ _ prior with old|⟨x,seen,same⟩
      · exact .inl old
      · exact .inr ⟨.left x,seen,same⟩
    · refine .inr ⟨.right y,seen,?_⟩
      change j=lo+(size patch l+offset patch r y)+rank (atLeaf (item r y) v)
      simpa only [NativeGraftRanks.extent,Nat.add_assoc] using same

open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeShadowSeeds (seed back)
open NativeVariableCenters (Prepared)
open NativeAtomBank (Bank)
open NativeGraftedClocks (Zone Root)
open NativeWideDefining (Vertex)
open NativeGraftedNames (Book rows destination)
open NativeMemoryGraft (Fees)
open NativeShadowGroups (embed)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s} {q : mask.Quotient}
  {limit : Nat} {p : Prepared q (seed q limit) (back q limit)} {index : NativeAtomCapIndex.Compiled q limit}
  {ε : ℝ≥0} {b : Bank q limit p index ε}

theorem row (r : Root b) (u : Site r.tree) (v : Vertex q) (found : (v,rank u)∈rows r) :
    ∃x : Site (plain r.shell),embed q v∈(item r.shell x).raw.leaves ∧ r.site x v=u := by
  rcases r with ⟨t,sh,e,tree,built⟩
  subst tree
  obtain old|⟨x,seen,eq⟩ := trace Zone.tree NativeGraftedNames.labels Zone.site sh 0 [] v _ found
  · cases old
  · refine ⟨x,(NativeGraftedNames.label _ _).mp seen,NativeGraftRanks.injective _ ?_⟩
    change rank (NativeZeroGraft.port Zone.tree sh none x ((item sh x).site v))=rank u
    rw [NativeGraftRanks.quote]
    simpa only [Nat.zero_add] using eq.symm

theorem bucket (one : Book b) (u : Site one.root.tree) (v : Vertex q) (i : Nat)
    (found : (NativeGraftOrigins.sources one (rank u))[i]?=some v) : (v,rank u)∈rows one.root := by
  let slot : Fin (rank.lpack one.root.tree) := ⟨rank u,OrderedCuts.rank_lt u⟩
  let table := BusinessIndex.bucketed (destination (rank.lpack one.root.tree)) (rows one.root)
  have load : table.toArray[rank u]?=some (table.get slot) := Array.getElem?_eq_getElem (by simpa using OrderedCuts.rank_lt u)
  change ((table.toArray[rank u]?.getD []).toArray.map Prod.fst)[i]?=some v at found
  rw [load] at found
  have mem : v∈(table.get slot).map Prod.fst := by
    apply List.mem_iff_getElem?.mpr
    exact ⟨i,by simpa using found⟩
  obtain ⟨⟨x,j⟩,stored,eq⟩ := List.mem_map.mp mem
  change x=v at eq
  subst x
  rw [show table.get slot=((rows one.root).filter fun z => decide (destination (rank.lpack one.root.tree) z=some slot)) from BusinessIndex.bucketed_at ..] at stored
  obtain ⟨seen,key⟩ := List.mem_filter.mp stored
  have bound := NativeGraftInventory.row_bound one.root (v,j) seen
  have same := of_decide_eq_true key
  rw [destination,dite_eq_left bound] at same
  have eqj : j=rank u := congrArg Fin.val (Option.some.inj same)
  rw [←eqj];exact seen

theorem physical (fees : Fees q ε) (one : Book b)
    (u : Site (NativeMemoryGraft.install fees one).tree) (v : Vertex q)
    (found : (NativeMemoryGraft.install fees one).source u=some v) :
    let data := fun j => NativeMemoryGraft.row fees one j
    let pos := NativePocketOrigin.find NativeCallbackLeaves.Slot.tree (NativeCallbackLeaves.number data one.root.tree 0).2 none u
    let old := NativeCallbackOrigins.old data one.root.tree 0 pos.1
    ∃x : Site (plain one.root.shell),embed q v∈(item one.root.shell x).raw.leaves ∧ one.root.site x v=old := by
  dsimp only
  exact row one.root _ v (bucket one _ v _ (by simpa only [NativeMemoryGraft.install,NativeMemoryGraft.Piece.source,
    NativeCallbackOrigins.read,Nat.zero_add] using found))

end UndirectedSSSP.NativeGraftPocketSources
