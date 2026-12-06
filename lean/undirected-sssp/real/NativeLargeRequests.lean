import NativeLargeOwners
import NativeParallelNames
import DictionaryStretch

/-! Form the cross-owner local dictionary on actual numbered planning
rows that survive the tree test. Name parallel owner-pair requests
before building the dictionary while keeping every physical ordinal.
Each support walk expands to a genuine walk between its physical pivots. -/
noncomputable section
namespace UndirectedSSSP.NativeLargeRequests
open scoped NNReal
open NativeLargePivots (Stage)
open NativeLargeOwners (Pivot sites arms)
open TruncatedPrim (Connected)
open OriginalSSSP (Edges)
open OriginalOutput (OriginalWalk Incident)
variable {n m j : Nat} {es : Edges n m} {conn : Connected (OriginalLocal.tagged es)} {s : Fin n} (p : Stage es conn s j)

def requested : List (Fin m) :=
  let all := arms p
  let live := p.keep
  (List.finRange m).filter (fun i => live.get i && decide ((all (es.get i).left).owner≠(all (es.get i).right).owner))

abbrev Id := Fin (requested p).length
def originals : Vector (Fin m) (requested p).length := ⟨(requested p).toArray,by simp⟩
theorem id_at (i : Id p) : (originals p).get i=(requested p).get i := by simp [originals,Vector.get]

theorem issued (i : Fin m) : i∈requested p ↔ p.keep.get i=true ∧ (arms p (es.get i).left).owner≠(arms p (es.get i).right).owner := by
  simp [requested]

def inverse :=
  let rows := originals p
  NativeMergePointers.scatter (List.ofFn (fun i : Id p => (rows.get i,i)))

theorem address (i : Id p) : (inverse p).get ((originals p).get i)=some i := by
  apply NativeMergePointers.scatter_read
  · exact List.mem_ofFn.mpr ⟨i,rfl⟩
  · intro k has
    obtain ⟨r,eq⟩ := List.mem_ofFn.mp has
    obtain ⟨where_,rfl⟩ := Prod.mk.inj eq
    rw [id_at,id_at] at where_
    exact ((List.nodup_finRange _).filter _).get_inj_iff.mp where_

theorem present {i : Fin m} (live : p.keep.get i=true) (cross : (arms p (es.get i).left).owner≠(arms p (es.get i).right).owner) :
    ∃r : Id p,(inverse p).get i=some r ∧ (originals p).get r=i := by
  obtain ⟨a,ok,atA⟩ := List.mem_iff_getElem.mp ((issued p i).mpr ⟨live,cross⟩)
  let r : Id p := ⟨a,ok⟩
  have eq : (originals p).get r=i := (id_at p r).trans atA
  exact ⟨r,eq ▸ address p r,eq⟩

def raw : Edges p.selection.pivots.length (requested p).length :=
  let owner := arms p
  (originals p).map (fun i =>
    let e := es.get i
    let x := owner e.left
    let y := owner e.right
    ⟨x.owner,y.owner,x.cost+e.weight+y.cost⟩)

theorem endpoints (r : Id p) :
    let i := (originals p).get r
    let e := es.get i
    (raw p).get r=⟨(arms p e.left).owner,(arms p e.right).owner,(arms p e.left).cost+e.weight+(arms p e.right).cost⟩ :=
  Vector.getElem_map _ r.isLt

theorem physical (r : Id p) : OriginalWalk (OriginalSSSP.Graph es)
    ((sites p).get ((raw p).get r).left) ((sites p).get ((raw p).get r).right) ((raw p).get r).weight := by
  let i := (originals p).get r
  let e := es.get i
  have hop : Incident (OriginalSSSP.Graph es) i e.left e.weight e.right := ⟨e,rfl,rfl,.inl ⟨rfl,rfl⟩⟩
  rw [endpoints]
  exact (OriginalOutput.Walk.snoc (NativeLargeOwners.attained p e.left) hop trivial).append
    (ZeroContraction.reverse_walk (NativeLargeOwners.attained p e.right))

def reduced (pos : ∀i,0<(es.get i).weight) : DictionaryRun.Input p.selection.pivots.length (HostReferencePairs.runs (raw p)).length where
  edges := NativeParallelNames.edges (raw p)
  positive := by
    intro r; rw [NativeParallelNames.row,endpoints]
    exact lt_of_lt_of_le (pos _) ((le_add_of_nonneg_left zero_le).trans (le_add_of_nonneg_right zero_le))
  nonloop := by
    intro r; rw [NativeParallelNames.row,endpoints]
    apply ((issued p _).mp _).2
    rw [id_at]; exact List.get_mem ..

theorem representative (pos : ∀i,0<(es.get i).weight) (r : Fin (HostReferencePairs.runs (raw p)).length) :
    OriginalWalk (OriginalSSSP.Graph es) ((sites p).get ((reduced p pos).edges.get r).left) ((sites p).get ((reduced p pos).edges.get r).right)
      ((reduced p pos).edges.get r).weight := by
  simp only [reduced,NativeParallelNames.row]
  exact physical p _

theorem support (pos : ∀i,0<(es.get i).weight) (S : Finset (Fin (HostReferencePairs.runs (raw p)).length)) {x y d}
    (walk : OriginalWalk (PhysicalSpanner.mask (reduced p pos).edges S) x y d) :
    OriginalWalk (OriginalSSSP.Graph es) ((sites p).get x) ((sites p).get y) d := by
  induction walk with
  | nil => exact .nil
  | @snoc x y c w i _ edge _ ih =>
    obtain ⟨e,read,price,ends⟩ := edge
    unfold PhysicalSpanner.mask at read
    split at read
    · obtain rfl := Option.some.inj read
      have hop := representative p pos i
      rcases ends with ⟨a,b⟩|⟨a,b⟩
      · exact ih.append (a ▸ b ▸ price ▸ hop)
      · exact ih.append (b ▸ a ▸ price ▸ ZeroContraction.reverse_walk hop)
    · contradiction

theorem bounded : (HostReferencePairs.runs (raw p)).length≤p.selection.pivots.length*p.selection.pivots.length :=
  NativeParallelNames.size _

end UndirectedSSSP.NativeLargeRequests
