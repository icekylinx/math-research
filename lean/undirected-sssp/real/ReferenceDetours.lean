import ReferenceCorridors
import DictionaryStretch

/-! Compile one physical pivot-to-pivot request for each original reference
row with distinct recovered owners. Parallel original rows remain distinct.
Dictionary witness walks expand into their exact reference walks and then
into original input walks. -/

noncomputable section

namespace UndirectedSSSP.ReferenceDetours

open scoped NNReal
open OriginalOutput (Edge Incident OriginalWalk)

variable {n m k : Nat} {s : Fin n} {es : OriginalMarks.Original n m}
  {p : OriginalMarks.Prepared es s k} {g : HardeningPipeline.Geometry es p}
  {included : ∀ x, OriginalMarks.selected p x=true → g.stage.hard.get x=true}

local notation "Result" => ReferencePivots.Result g included

abbrev Pivot (out : Result) := Fin out.selection.pivots.length

abbrev FullId (out : Result) := Fin out.reference.rows.length

abbrev Host (out : Result) := HostReference.Vertex out.reference.index

def pivotSites (out : Result) : Vector (Fin n) out.selection.pivots.length :=
  ⟨out.selection.pivots.toArray,by simp⟩

theorem pivot_mem (out : Result) (j : Pivot out) :
    (pivotSites out).get j∈out.selection.pivots :=
  List.getElem_mem (l := out.selection.pivots) j.isLt

/-- Resolve a dense pivot ID through the actual selected physical ID and
the already prepared reference host number. -/
def pivotHost (out : Result) : Pivot out → Host out :=
  let sites := pivotSites out
  fun j => HostReference.address out.reference.index (sites.get j) (out.hard_pivot (pivot_mem out j))

theorem pivot_host_site (out : Result) (j : Pivot out) :
    HostReference.site out.reference.index (pivotHost out j)=(pivotSites out).get j :=
  HostReference.site_address _ _ (out.hard_pivot (pivot_mem out j))

/-- A known host-to-owner arm keeps its true pivot and attained reference
price. The route witness is erased and adds no data to the runtime row. -/
structure Arm (out : Result) (x : Host out) where
  owner : Pivot out
  length : ℝ≥0
  attained : OriginalWalk out.reference.graph (pivotHost out owner) x length

abbrev Arms (out : Result) := (x : Host out) → Option (Arm out x)

structure Request (out : Result) where
  id : FullId out
  left : Arm out (out.reference.edges.get id).left
  right : Arm out (out.reference.edges.get id).right
  distinct : left.owner≠right.owner

def Request.edge {out : Result} (r : Request out) : Edge (Pivot out) ℝ≥0 :=
  ⟨r.left.owner,r.right.owner,r.left.length+(out.reference.edges.get r.id).weight+r.right.length⟩

theorem row_walk (out : Result) (i : FullId out) :
    OriginalWalk out.reference.graph (out.reference.edges.get i).left
      (out.reference.edges.get i).right (out.reference.edges.get i).weight := by
  let row := out.reference.edges.get i
  have e : Incident out.reference.graph i row.left row.weight row.right :=
    ⟨row,rfl,rfl,.inl ⟨rfl,rfl⟩⟩
  simpa only [zero_add] using (OriginalOutput.Walk.snoc (.nil) e trivial : OriginalWalk _ _ _ _)

theorem Request.attained {out : Result} (r : Request out) :
    OriginalWalk out.reference.graph (pivotHost out r.edge.left) (pivotHost out r.edge.right) r.edge.weight :=
  (r.left.attained.append (row_walk out r.id)).append (HostReference.reverse_walk r.right.attained)

def register (out : Result) (arms : Arms out) (i : FullId out) : Option (Request out) :=
  match arms (out.reference.edges.get i).left,arms (out.reference.edges.get i).right with
  | some a,some b => if diff : a.owner≠b.owner then some ⟨i,a,b,diff⟩ else none
  | _,_ => none

theorem register_crossing (out : Result) (arms : Arms out) (i : FullId out)
    {a : Arm out (out.reference.edges.get i).left}
    {b : Arm out (out.reference.edges.get i).right}
    (ha : arms (out.reference.edges.get i).left=some a)
    (hb : arms (out.reference.edges.get i).right=some b) (diff : a.owner≠b.owner) :
    ∃ r, register out arms i=some r ∧ r.id=i ∧ r.edge.left=a.owner ∧ r.edge.right=b.owner := by
  exact ⟨⟨i,a,b,diff⟩,by simp [register,ha,hb,diff],rfl,rfl,rfl⟩

def requests (out : Result) (arms : Arms out) : List (Request out) :=
  (List.finRange out.reference.rows.length).filterMap (register out arms)

theorem request_count (out : Result) (arms : Arms out) :
    (requests out arms).length≤out.reference.rows.length :=
  (List.length_filterMap_le _ _).trans_eq List.length_finRange

structure Batch (out : Result) where
  count : Nat
  jobs : Vector (Request out) count
  keys : DictionaryRun.Input out.selection.pivots.length count
  exactRow : ∀ i, keys.edges.get i=(jobs.get i).edge

def prepare (out : Result) (arms : Arms out) (positive : ∀ i, 0<(es i).cost) : Batch out :=
  let rows := requests out arms
  let jobs : Vector (Request out) rows.length := ⟨rows.toArray,by simp⟩
  let input := jobs.map Request.edge
  let read : ∀ i, input.get i=(jobs.get i).edge := fun i => Vector.getElem_map _ i.isLt
  ⟨rows.length,jobs,⟨input,fun i => by
    rw [read]
    change 0<(jobs.get i).left.length+(out.reference.edges.get (jobs.get i).id).weight+(jobs.get i).right.length
    have hp := out.reference.positive positive (jobs.get i).id
    exact lt_of_lt_of_le hp (le_add_right (le_add_left le_rfl)),
    fun i => by rw [read]; exact (jobs.get i).distinct⟩,read⟩

theorem batch_support {out : Result} (batch : Batch out)
    (keep : Finset (Fin batch.count)) {id x y w}
    (row : Incident (PhysicalSpanner.mask batch.keys.edges keep) id x w y) :
    OriginalWalk out.reference.graph (pivotHost out x) (pivotHost out y) w := by
  obtain ⟨e,found,weight,ends⟩ := row
  have view : e=(batch.jobs.get id).edge := by
    unfold PhysicalSpanner.mask at found
    split at found
    · exact (Option.some.inj found).symm.trans (batch.exactRow id)
    · contradiction
  subst e
  obtain ⟨left,right⟩ | ⟨left,right⟩ := ends
  · exact left ▸ right ▸ weight ▸ (batch.jobs.get id).attained
  · exact left ▸ right ▸ weight ▸ HostReference.reverse_walk (batch.jobs.get id).attained

theorem batch_walk {out : Result} (batch : Batch out)
    (keep : Finset (Fin batch.count)) {x y w}
    (walk : OriginalWalk (PhysicalSpanner.mask batch.keys.edges keep) x y w) :
    OriginalWalk out.reference.graph (pivotHost out x) (pivotHost out y) w := by
  induction walk with
  | nil => exact .nil
  | snoc _ row _ ih => exact ih.append (batch_support batch keep row)

def multiplier {out : Result} (batch : Batch out) : ℝ≥0 :=
  (31496000000000*(CoarseDictionary.width out.selection.pivots.length batch.count)^10 : Nat)

def detour {out : Result} (batch : Batch out) (i : Fin batch.count) : ℝ≥0 :=
  multiplier batch * CoarseDictionary.name batch.keys i

theorem detour_walk {out : Result} (batch : Batch out) (i : Fin batch.count) :
    ∃ w, OriginalWalk out.reference.graph
      (pivotHost out (batch.keys.edges.get i).left) (pivotHost out (batch.keys.edges.get i).right) w ∧
      w≤detour batch i := by
  obtain ⟨_,_,_,w,path,short⟩ := DictionaryStretch.named_detour batch.keys i
  exact ⟨w,batch_walk batch _ path,short⟩

theorem detour_physical {out : Result} (batch : Batch out) (i : Fin batch.count) :
    ∃ w, OriginalWalk (OriginalRows.graph (HardeningPipeline.edges es))
      ((pivotSites out).get (batch.keys.edges.get i).left) ((pivotSites out).get (batch.keys.edges.get i).right) w ∧
      w≤detour batch i := by
  obtain ⟨w,path,short⟩ := detour_walk batch i
  refine ⟨w,?_,short⟩
  simpa only [pivot_host_site] using HostReference.lift_walk out.reference path

open TruncatedPrim (head tail eligible)
open ReferenceCorridors (Cut Trail)

private abbrev Reduced (out : Result) := HostReferencePairs.reduce out.reference.edges
private abbrev Tagged (out : Result) := ReferenceMarkedForest.graph (Reduced out)

private theorem trail_keeps {W : Type*} {G : TruncatedPrim.Graph n m W} {ids : List (Fin m)}
    {pivot : Fin n → Bool} {a b ds} (walk : Trail G ids pivot a ds b) :
    ∀ d∈ds,d.1∈ids := by
  induction walk with
  | start => simp
  | @step ds d path inside retained ih =>
    intro edge found
    rcases List.mem_cons.mp found with rfl | before
    · exact retained
    · exact ih edge before

theorem corridor_kept (out : Result) {c} (emitted : c∈ReferenceCorridors.compile out) :
    c.edge.1∈ReferenceMarkedForest.unionIds out.first out.connected := by
  obtain ⟨r,_,_,_,on,_,checked⟩ := ReferenceCorridors.compiled_cut out emitted
  exact trail_keeps checked.2.2 _ on

private theorem reduced_price_le (out : Result)
    {a b : TruncatedPrim.Dart (HostReferencePairs.representatives out.reference.edges).length}
    (order : TruncatedPrim.price (Tagged out) a≤TruncatedPrim.price (Tagged out) b) :
    ReferenceCorridors.price out a≤ReferenceCorridors.price out b := by
  change toLex (((Reduced out).get a.1).weight,a.1) ≤ toLex (((Reduced out).get b.1).weight,b.1) at order
  rcases Prod.Lex.toLex_le_toLex.mp order with ht | ⟨eq,_⟩
  · exact ht.le
  · exact eq.le

/-- A numerical cut witness for an emitted corridor cut. Its validity
extends from the deduplicated graph to all the original reference rows. -/
structure Barrier (out : Result) (c : Cut (Host out)
    (TruncatedPrim.Dart (HostReferencePairs.representatives out.reference.edges).length)) where
  side : Finset (Host out)
  direction :
    ((Reduced out).get c.edge.1).right∈side ∧ ((Reduced out).get c.edge.1).left∉side ∨
    ((Reduced out).get c.edge.1).left∈side ∧ ((Reduced out).get c.edge.1).right∉side
  crossing : ∀ i : FullId out, (out.reference.edges.get i).left∈side →
    (out.reference.edges.get i).right∉side →
    ReferenceCorridors.price out c.edge≤(out.reference.edges.get i).weight
  crossing_back : ∀ i : FullId out, (out.reference.edges.get i).right∈side →
    (out.reference.edges.get i).left∉side →
    ReferenceCorridors.price out c.edge≤(out.reference.edges.get i).weight

theorem cut_barrier (out : Result) {c} (emitted : c∈ReferenceCorridors.compile out) :
    Nonempty (Barrier out c) := by
  obtain ⟨side,d,equal,openCut,least⟩ :=
    ReferenceMarkedForest.union_cuts out.first out.connected c.edge.1 (corridor_kept out emitted)
  have minimum (x : TruncatedPrim.Dart (HostReferencePairs.representatives out.reference.edges).length)
      (crosses : eligible (Tagged out) side x) :
      ReferenceCorridors.price out c.edge≤ReferenceCorridors.price out x := by
    have numerical := reduced_price_le out (least x crosses)
    change ((Reduced out).get d.1).weight≤_ at numerical
    rwa [equal] at numerical
  have any (i : FullId out) (x y : Host out)
      (inside : x∈side) (outside : y∉side)
      (ends : ((out.reference.edges.get i).left=x ∧ (out.reference.edges.get i).right=y) ∨
        ((out.reference.edges.get i).right=x ∧ (out.reference.edges.get i).left=y)) :
      ReferenceCorridors.price out c.edge≤(out.reference.edges.get i).weight := by
    obtain ⟨j,representative,hp⟩ := HostReferencePairs.reduced_ends out.reference.edges i
    have forward (left : ((Reduced out).get j).left=x) (right : ((Reduced out).get j).right=y) :=
      (minimum (j,false) (show ((Reduced out).get j).left∈side ∧ ((Reduced out).get j).right∉side by
        rw [left,right]; exact ⟨inside,outside⟩)).trans hp
    have back (right : ((Reduced out).get j).right=x) (left : ((Reduced out).get j).left=y) :=
      (minimum (j,true) (show ((Reduced out).get j).right∈side ∧ ((Reduced out).get j).left∉side by
        rw [right,left]; exact ⟨inside,outside⟩)).trans hp
    rcases representative with ⟨l,r⟩ | ⟨l,r⟩ <;> rcases ends with ⟨xx,yy⟩ | ⟨xx,yy⟩
    · exact forward (l.trans xx) (r.trans yy)
    · exact back (r.trans xx) (l.trans yy)
    · exact back (r.trans xx) (l.trans yy)
    · exact forward (l.trans xx) (r.trans yy)
  refine ⟨⟨side,?_,fun i x y => any i _ _ x y (.inl ⟨rfl,rfl⟩),
    fun i x y => any i _ _ x y (.inr ⟨rfl,rfl⟩)⟩⟩
  rcases d with ⟨id,turned⟩
  cases turned
  · right
    change ((Reduced out).get id).left∈side ∧ ((Reduced out).get id).right∉side at openCut
    simpa only [show id=c.edge.1 from equal] using openCut
  · left
    change ((Reduced out).get id).right∈side ∧ ((Reduced out).get id).left∉side at openCut
    simpa only [show id=c.edge.1 from equal] using openCut

theorem Barrier.walk_bound {out : Result} {c} (barrier : Barrier out c) {x y : Host out} {w : ℝ≥0}
    (walk : OriginalWalk out.reference.graph x y w)
    (inside : x∈barrier.side) (toward : y∉barrier.side) :
    ReferenceCorridors.price out c.edge≤w := by
  induction walk with
  | nil => exact (toward inside).elim
  | @snoc a b before after id walk edge ok ih =>
    by_cases prior : a∈barrier.side
    · obtain ⟨row,read,weight,ends⟩ := edge
      have actual : out.reference.edges.get id=row := Option.some.inj read
      rw [←actual] at weight ends
      rcases ends with ⟨left,right⟩ | ⟨left,right⟩
      · exact (barrier.crossing id (left ▸ prior) (right ▸ toward)).trans (weight ▸ le_add_left le_rfl)
      · exact (barrier.crossing_back id (right ▸ prior) (left ▸ toward)).trans (weight ▸ le_add_left le_rfl)
    · exact (ih prior).trans (le_add_right le_rfl)

theorem Barrier.detour_bound {out : Result} {c} (barrier : Barrier out c)
    (batch : Batch out) (i : Fin batch.count)
    (inside : pivotHost out (batch.keys.edges.get i).left∈barrier.side)
    (toward : pivotHost out (batch.keys.edges.get i).right∉barrier.side) :
    ReferenceCorridors.price out c.edge≤detour batch i := by
  obtain ⟨w,path,short⟩ := detour_walk batch i
  exact (barrier.walk_bound path inside toward).trans short

end UndirectedSSSP.ReferenceDetours
