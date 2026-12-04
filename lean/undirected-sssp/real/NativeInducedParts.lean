import NativeBareComponents
import NativeGroupedSlots
import NativeLocalGatePass

/-! Shared sparse compaction for a family of undirected components. All
parallel physical rows whose endpoints lie in one component retain their
original IDs. The same compaction serves calendar atoms and the
bidirectional blocks of their directed ordinary hierarchy. -/
noncomputable section
namespace UndirectedSSSP.NativeInducedParts
open scoped NNReal BigOperators
open OriginalSSSP (Edges)
open LocalArms (Uses)
open Bottleneck (Path)
variable {n m : Nat} (es : Edges n m) (keep : Vector Bool m)
set_option quotPrecheck false
local notation "Q" => n
local notation "M" => m
local notation "bare" => es
local notation "E" => es
local notation "flags" => keep
local notation "groups" => NativeBareComponents.groups es keep
local notation "parts" => NativeBareComponents.partition es keep
local notation "owner" => NativeBareComponents.block es keep
local notation "Atom" => NativeBareComponents.Block es keep

def key :=
  let owners := (parts).2.owner
  let edge := E
  fun i => let a := owners.get (edge.get i).left
           let b := owners.get (edge.get i).right
           if a=b then some a else none

def buckets := BusinessIndex.bucketed (key es keep) (List.finRange M)
local notation "ids" => buckets es keep

def vertices (a : Atom) := ((groups).get a).length
def edges (a : Atom) := ((ids).get a).length
local notation "V" => vertices es keep
local notation "I" => edges es keep

theorem raw (a : Atom) (i : Fin M) : i∈(ids).get a ↔ owner ((bare).get i).left=a ∧ owner ((bare).get i).right=a := by
  rw [buckets,BusinessIndex.bucketed_at]
  simp only [List.mem_filter,FiniteMetric.member_range,true_and,key]
  change decide ((if owner ((bare).get i).left=owner ((bare).get i).right then some (owner ((bare).get i).left) else none)=some a)=true ↔ _
  rw [decide_eq_true_eq]
  by_cases h : owner ((bare).get i).left=owner ((bare).get i).right <;> simp [h]
  exact fun l r => h (l.trans r.symm)

theorem positiveV (a : Atom) : 0<V a := by
  let x := (parts).2.roots.get a
  have atX : owner x=a := (NativeRadialSCC.valid _).root a
  exact List.length_pos_of_mem ((NativeBareComponents.group_at es flags a x).mpr atX)

def site (a : Atom) (j : Fin (V a)) := ((groups).get a).get j
def row (a : Atom) (j : Fin (I a)) := ((ids).get a).get j
local notation "point" => site es keep
local notation "orig" => row es keep

theorem site_owner (a : Atom) (j : Fin (V a)) : owner (point a j)=a :=
  (NativeBareComponents.group_at es flags a _).mp (List.get_mem _ j)

theorem row_known (a : Atom) (j : Fin (I a)) : owner ((bare).get (orig a j)).left=a ∧ owner ((bare).get (orig a j)).right=a :=
  (raw es keep a _).mp (List.get_mem _ j)

def vSlots := NativeGroupedSlots.slots groups
def iSlots := NativeGroupedSlots.slots ids

def index (a : Atom) := NativeGroupedSlots.index (vSlots es keep) (V a) (positiveV es keep a)
local notation "idx" => index es keep

theorem index_site (a : Atom) (j : Fin (V a)) : idx a (point a j)=j := by
  apply NativeGroupedSlots.index_at
  exact NativeGroupedSlots.read groups (NativeBareComponents.unique (E) flags) (fun i j x hi hj =>
    ((NativeBareComponents.group_at es flags i x).mp hi).symm.trans ((NativeBareComponents.group_at es flags j x).mp hj)) a j

theorem site_index {a : Atom} {x : Fin Q} (which : owner x=a) : point a (idx a x)=x := by
  obtain ⟨j,h⟩ := List.mem_iff_get.mp ((NativeBareComponents.group_at es flags a x).mpr which)
  change point a j=x at h
  exact ((congrArg (fun z => point a (idx a z)) h.symm).trans (congrArg (point a) (index_site es keep a j))).trans h

private theorem i_read (a : Atom) (j : Fin (I a)) : (iSlots es keep).get (orig a j)=j.val := by
  apply NativeGroupedSlots.read ids (fun i => ?_) (fun i j x hi hj => ?_) a j
  · rw [buckets,BusinessIndex.bucketed_at]; exact (List.nodup_finRange _).filter _
  · exact ((raw es keep i x).mp hi).1.symm.trans ((raw es keep j x).mp hj).1

def ordinal (a : Atom) (i : Fin M) (inside : i∈(ids).get a) : Fin (I a) :=
  NativeGroupedSlots.index (iSlots es keep) (I a) (List.length_pos_of_mem inside) i

theorem row_ordinal (a : Atom) (i : Fin M) (inside : i∈(ids).get a) : orig a (ordinal es keep a i inside)=i := by
  obtain ⟨j,h⟩ := List.mem_iff_get.mp inside
  change orig a j=i at h
  subst i
  apply congrArg (orig a)
  exact NativeGroupedSlots.index_at _ _ _ (i_read es keep a j)

/-- The function closes over the one quotient row array, one set of vertex
ranks and all row buckets. Mapping one roster reads each internal row once. -/
def graphs : (a : Atom) → Edges (V a) (I a) :=
  let edge := E
  let slots := vSlots es keep
  let buckets := ids
  fun a =>
    let asLocal := NativeGroupedSlots.index slots (V a) (positiveV es keep a)
    let ls := (buckets.get a).map (fun i : Fin M =>
      let e := edge.get i
      (⟨asLocal e.left,asLocal e.right,e.weight⟩ : OriginalOutput.Edge (Fin (V a)) ℝ≥0))
    ⟨ls.toArray,by simp [ls,buckets,edges]⟩
local notation "graph" => graphs es keep

theorem get (a : Atom) (j : Fin (I a)) : (graph a).get j =
    ⟨idx a ((bare).get (orig a j)).left,idx a ((bare).get (orig a j)).right,((bare).get (orig a j)).weight⟩ := by
  change ((List.map _ ((ids).get a)).toArray)[j.val]'(by rw [List.size_toArray,List.length_map]; exact j.isLt)=_
  rw [List.getElem_toArray,List.getElem_map]
  rfl

theorem endpoints {a : Atom} {x y : Fin Q} {i} (e : Uses bare x i y) (left : owner x=a) (right : owner y=a) :
    i∈(ids).get a := by
  apply (raw es keep a i).mpr
  obtain ⟨r,hit,_,ends⟩ := e
  obtain rfl := Option.some.inj hit
  rcases ends with ⟨u,v⟩|⟨u,v⟩ <;> rw [u,v] <;> first | exact ⟨left,right⟩ | exact ⟨right,left⟩

theorem down (a : Atom) {j : Fin (I a)} {x y : Fin Q} (e : Uses bare x (orig a j) y) :
    Uses (graph a) (idx a x) j (idx a y) := by
  obtain ⟨r,read,_,ways⟩ := e
  obtain rfl := Option.some.inj read
  refine ⟨_,rfl,rfl,?_⟩
  rw [get]
  rcases ways with ⟨u,v⟩|⟨u,v⟩
  · exact .inl ⟨congrArg (idx a) u,congrArg (idx a) v⟩
  · exact .inr ⟨congrArg (idx a) u,congrArg (idx a) v⟩

theorem up (a : Atom) {j : Fin (I a)} {x y : Fin (V a)} (e : Uses (graph a) x j y) :
    Uses bare (point a x) (orig a j) (point a y) := by
  obtain ⟨r,read,_,ways⟩ := e
  obtain rfl := Option.some.inj read
  rw [get] at ways
  have known := row_known es keep a j
  have l := site_index es keep known.1
  have r := site_index es keep known.2
  refine ⟨_,rfl,rfl,?_⟩
  rcases ways with ⟨u,v⟩|⟨u,v⟩
  · exact .inl ⟨l.symm.trans (congrArg (point a) u),r.symm.trans (congrArg (point a) v)⟩
  · exact .inr ⟨l.symm.trans (congrArg (point a) u),r.symm.trans (congrArg (point a) v)⟩

theorem connected (a : Atom) : TruncatedPrim.Connected (OriginalLocal.tagged (graph a)) := by
  have localPath {x y : Fin Q} (p : Path (NativeBareComponents.Step bare flags) x y) (start : owner x=a) :
      Path (fun u v => ∃j,Uses (graph a) u j v) (idx a x) (idx a y) := by
    induction p with
    | nil => exact .nil _
    | @cons x v z edge _ ih =>
      obtain ⟨i,e,yes⟩ := edge
      have atV := ((NativeBareComponents.connected es flags x v).mpr (.cons ⟨i,e,yes⟩ (.nil _))).symm.trans start
      have inside := endpoints es keep e start atV
      let j := ordinal es keep a i inside
      have ij : orig a j=i := row_ordinal es keep a i inside
      exact .cons ⟨j,down es keep a (ij ▸ e)⟩ (ih atV)
  intro cut nonempty proper
  obtain ⟨x,inCut⟩ := nonempty
  have outside : ∃y,y∉cut := by
    by_contra! h
    exact proper (Finset.eq_univ_iff_forall.mpr h)
  obtain ⟨y,apart⟩ := outside
  have ox := site_owner es keep a x
  have oy := site_owner es keep a y
  have original := (NativeBareComponents.connected es flags _ _).mp (ox.trans oy.symm)
  have path := localPath original ox
  rw [index_site,index_site] at path
  obtain ⟨u,v,inside,other,⟨j,e⟩⟩ := Kruskal.path_crosses (s:=fun i => decide (i∈cut)) path (by simp [inCut]) (by simp [apart])
  obtain ⟨r,read,_,dir⟩ := e
  obtain rfl := Option.some.inj read
  rcases dir with ⟨l,r⟩|⟨l,r⟩
  · refine ⟨(j,false),?_,?_⟩
    · change ((graph a).get j).left∈cut
      rw [l]; exact of_decide_eq_true inside
    · change ((graph a).get j).right∉cut
      rw [r]; exact of_decide_eq_false other
  · refine ⟨(j,true),?_,?_⟩
    · change ((graph a).get j).right∈cut
      rw [r]; exact of_decide_eq_true inside
    · change ((graph a).get j).left∉cut
      rw [l]; exact of_decide_eq_false other

theorem mass : (∑ a : Atom,I a)≤M := by
  exact (NativeGroupedSlots.bucket_mass (key es keep) (List.finRange M)).trans_eq List.length_finRange


end UndirectedSSSP.NativeInducedParts
