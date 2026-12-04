import NativeBareAtoms
import NativeGroupedSlots
import NativeLocalStateBank

/-! Pack every actual fine bare atom as a connected numbered graph.
A single bucket pass routes all internal original row IDs, preserving
parallel occurrences. Vertex and row ranks are scattered into shared
direct-address arrays. No atom scans the entire quotient. -/
noncomputable section
namespace UndirectedSSSP.NativeBareCompact

open scoped NNReal BigOperators
open OriginalSSSP (Edges)
open LocalArms (Uses)
open Bottleneck (Path)
variable {n m k : Nat} {s : Fin n} {es : OriginalMarks.Original n m}
    {p : OriginalMarks.Prepared es s k} {g : HardeningPipeline.Geometry es p}
    {included : ∀ v,OriginalMarks.selected p v=true → g.stage.hard.get v=true}
variable (out : ReferencePivots.Result g included) (eta : ℝ≥0) (positive : ∀ i,0<(es i).cost) (limit : Nat) (nonzero : 0<limit)
set_option quotPrecheck false
local notation "F" => ReferenceFineScales.fine out eta positive limit nonzero
local notation "Q" => (ReferenceFinePhysical.index out eta positive limit nonzero).size
local notation "M" => (ReferenceRadialAuxiliary.compile out eta positive).size
local notation "bare" => (F).bare
local notation "E" => NativeBareMetrics.rows out eta positive limit nonzero
local notation "flags" => NativeBareAtoms.internal out eta positive limit nonzero
local notation "groups" => NativeBareAtoms.roster out eta positive limit nonzero
local notation "parts" => NativeBareAtoms.partition out eta positive limit nonzero
local notation "owner" => NativeBareAtoms.atom out eta positive limit nonzero
local notation "Atom" => NativeBareAtoms.Atom out eta positive limit nonzero

def key :=
  let owners := (parts).2.owner
  let edge := E
  fun i => let a := owners.get (edge.get i).left
           let b := owners.get (edge.get i).right
           if a=b then some a else none

def buckets := BusinessIndex.bucketed (key out eta positive limit nonzero) (List.finRange M)
local notation "ids" => buckets out eta positive limit nonzero

def vertices (a : Atom) := ((groups).get a).length
def edges (a : Atom) := ((ids).get a).length
local notation "V" => vertices out eta positive limit nonzero
local notation "I" => edges out eta positive limit nonzero

theorem raw (a : Atom) (i : Fin M) : i∈(ids).get a ↔ owner ((bare).get i).left=a ∧ owner ((bare).get i).right=a := by
  rw [buckets,BusinessIndex.bucketed_at]
  simp only [List.mem_filter,FiniteMetric.member_range,true_and,decide_eq_true_eq,key,NativeBareMetrics.rows_eq]
  change (if owner ((bare).get i).left=owner ((bare).get i).right then some (owner ((bare).get i).left) else none)=some a ↔ _
  by_cases h : owner ((bare).get i).left=owner ((bare).get i).right <;> simp [h]
  exact fun l r => h (l.trans r.symm)

theorem positiveV (a : Atom) : 0<V a := by
  let x := (parts).2.roots.get a
  have atX : owner x=a := (NativeRadialSCC.valid _).root a
  exact List.length_pos_of_mem ((NativeBareAtoms.member out eta positive limit nonzero a x).mpr atX)

def site (a : Atom) (j : Fin (V a)) := ((groups).get a).get j
def row (a : Atom) (j : Fin (I a)) := ((ids).get a).get j
local notation "point" => site out eta positive limit nonzero
local notation "orig" => row out eta positive limit nonzero

theorem site_owner (a : Atom) (j : Fin (V a)) : owner (point a j)=a :=
  (NativeBareAtoms.member out eta positive limit nonzero a _).mp (List.get_mem _ j)

theorem row_known (a : Atom) (j : Fin (I a)) : owner ((bare).get (orig a j)).left=a ∧ owner ((bare).get (orig a j)).right=a :=
  (raw out eta positive limit nonzero a _).mp (List.get_mem _ j)

def vSlots := NativeGroupedSlots.slots groups
def iSlots := NativeGroupedSlots.slots ids

def index (a : Atom) := NativeGroupedSlots.index (vSlots out eta positive limit nonzero) (V a) (positiveV out eta positive limit nonzero a)
local notation "idx" => index out eta positive limit nonzero

theorem index_site (a : Atom) (j : Fin (V a)) : idx a (point a j)=j := by
  apply NativeGroupedSlots.index_at
  exact NativeGroupedSlots.read groups (NativeBareComponents.unique (E) flags) (fun i j x hi hj =>
    ((NativeBareAtoms.member out eta positive limit nonzero i x).mp hi).symm.trans ((NativeBareAtoms.member out eta positive limit nonzero j x).mp hj)) a j

theorem site_index {a : Atom} {x : Fin Q} (which : owner x=a) : point a (idx a x)=x := by
  obtain ⟨j,h⟩ := List.mem_iff_get.mp ((NativeBareAtoms.member out eta positive limit nonzero a x).mpr which)
  change point a j=x at h
  exact ((congrArg (fun z => point a (idx a z)) h.symm).trans (congrArg (point a) (index_site out eta positive limit nonzero a j))).trans h

private theorem i_read (a : Atom) (j : Fin (I a)) : (iSlots out eta positive limit nonzero).get (orig a j)=j.val := by
  apply NativeGroupedSlots.read ids (fun i => ?_) (fun i j x hi hj => ?_) a j
  · rw [buckets,BusinessIndex.bucketed_at]; exact (List.nodup_finRange _).filter _
  · exact ((raw out eta positive limit nonzero i x).mp hi).1.symm.trans ((raw out eta positive limit nonzero j x).mp hj).1

def ordinal (a : Atom) (i : Fin M) (inside : i∈(ids).get a) : Fin (I a) :=
  NativeGroupedSlots.index (iSlots out eta positive limit nonzero) (I a) (List.length_pos_of_mem inside) i

theorem row_ordinal (a : Atom) (i : Fin M) (inside : i∈(ids).get a) : orig a (ordinal out eta positive limit nonzero a i inside)=i := by
  obtain ⟨j,h⟩ := List.mem_iff_get.mp inside
  change orig a j=i at h
  subst i
  apply congrArg (orig a)
  exact NativeGroupedSlots.index_at _ _ _ (i_read out eta positive limit nonzero a j)

/-- The function closes over the one quotient row array, one set of vertex
ranks and all row buckets. Mapping one roster reads each internal row once. -/
def graphs : (a : Atom) → Edges (V a) (I a) :=
  let edge := E
  let slots := vSlots out eta positive limit nonzero
  let buckets := ids
  fun a =>
    let asLocal := NativeGroupedSlots.index slots (V a) (positiveV out eta positive limit nonzero a)
    let ls := (buckets.get a).map (fun i : Fin M =>
      let e := edge.get i
      (⟨asLocal e.left,asLocal e.right,e.weight⟩ : OriginalOutput.Edge (Fin (V a)) ℝ≥0))
    ⟨ls.toArray,by simp [ls,buckets,edges]⟩
local notation "graph" => graphs out eta positive limit nonzero

theorem get (a : Atom) (j : Fin (I a)) : (graph a).get j =
    ⟨idx a ((bare).get (orig a j)).left,idx a ((bare).get (orig a j)).right,((bare).get (orig a j)).weight⟩ := by
  have result : (graph a).get j =
      ⟨idx a ((E).get (orig a j)).left,idx a ((E).get (orig a j)).right,((E).get (orig a j)).weight⟩ := by
    change ((List.map _ ((ids).get a)).toArray)[j.val]'(by rw [List.size_toArray,List.length_map]; exact j.isLt)=_
    rw [List.getElem_toArray,List.getElem_map]
    rfl
  have raw : (E).get (orig a j)=(bare).get (orig a j) := congrArg (fun w : Edges Q M => w.get (orig a j)) (NativeBareMetrics.rows_eq out eta positive limit nonzero)
  rw [raw] at result
  exact result

theorem endpoints {a : Atom} {x y : Fin Q} {i} (e : Uses bare x i y) (left : owner x=a) (right : owner y=a) :
    i∈(ids).get a := by
  apply (raw out eta positive limit nonzero a i).mpr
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
  have known := row_known out eta positive limit nonzero a j
  have l := site_index out eta positive limit nonzero known.1
  have r := site_index out eta positive limit nonzero known.2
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
      have atV := ((NativeBareAtoms.connected out eta positive limit nonzero x v).mpr (.cons ⟨i,e,yes⟩ (.nil _))).symm.trans start
      have inside := endpoints out eta positive limit nonzero e start atV
      let j := ordinal out eta positive limit nonzero a i inside
      have ij : orig a j=i := row_ordinal out eta positive limit nonzero a i inside
      exact .cons ⟨j,down out eta positive limit nonzero a (ij ▸ e)⟩ (ih atV)
  intro cut nonempty proper
  obtain ⟨x,inCut⟩ := nonempty
  have outside : ∃y,y∉cut := by
    by_contra! h
    exact proper (Finset.eq_univ_iff_forall.mpr h)
  obtain ⟨y,apart⟩ := outside
  have ox := site_owner out eta positive limit nonzero a x
  have oy := site_owner out eta positive limit nonzero a y
  have original := (NativeBareAtoms.connected out eta positive limit nonzero _ _).mp (ox.trans oy.symm)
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
  exact (NativeGroupedSlots.bucket_mass (key out eta positive limit nonzero) (List.finRange M)).trans_eq List.length_finRange

end UndirectedSSSP.NativeBareCompact
