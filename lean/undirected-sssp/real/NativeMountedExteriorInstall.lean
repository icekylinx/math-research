import NativeExteriorPortExtrema
import NativeMountedExteriorRows
import NativeMountedInteriorSweep

/-! Install the exterior discoveries on the emitted mounted forest. All roots
share one source-node extrema directory and one candidate table. Each actual
DFS child slot selects its two exposed ports by the original child node ID. -/
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1600000
namespace UndirectedSSSP.NativeMountedExteriorInstall
open scoped NNReal BigOperators
open ExecutableFrontend (InputEdges SourceMask)
open NativeExteriorPortExtrema (Entry Pair Cell Covers)
open NativeMountedExteriorRows (Ends issue)
open NativeClippedBoundaryTape (Row)
open NativeWideDefining (Vertex)
open NativeGroupProjection (address)
open NativeShadowGroups (embed)
open NativeShadowSeeds (seed back)
open NativeGraftedClocks (Forest Root)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s} {q : mask.Quotient}
  {limit : Nat} {p : NativeVariableCenters.Prepared q (seed q limit) (back q limit)}
  {index : NativeAtomCapIndex.Compiled q limit} {ε : ℝ≥0} {bank : NativeAtomBank.Bank q limit p index ε}
local notation "rows" => NativeShadowMerge.records q limit
local notation "G" => NativeSelectedPaths.graph q.numerical
local notation "P" => NativeOrdinaryGraftedMetric.points q
local notation "Mem" => NativeGroupKeys.Member rows

structure Book (q : mask.Quotient) (limit : Nat) where
  input : List (Entry (Vertex q))
  values : Array (Cell (Vertex q))
  saved : ∀ a : NativeGroupKeys.Member (NativeShadowMerge.records q limit),
    Covers (fun z => z∈input ∧ embed q z.2∈a.val.tree.leaves) ((values[a.val.node]?).join)

def names (f : Forest bank) : List (Entry (Vertex q)) :=
  let tags := f.roots.toList.flatMap (fun r => (NativeOrdinaryGraftedMetric.table r).toList.map (fun ys => ys.head?.map Prod.fst))
  tags.zipIdx.filterMap (fun ⟨v,i⟩ => v.map (fun x => (i,x)))

def book (f : Forest bank) : Book q limit :=
  let xs := names f
  ⟨xs,NativeExteriorPortExtrema.directory rows (embed q) xs,NativeExteriorPortExtrema.actual rows (embed q) xs⟩

variable (B : Book q limit) (idx : NativeRosterDirectory.Compiled (NativeShadowMerge.records q limit))
  (a : NativeGroupKeys.Member (NativeShadowMerge.records q limit)) (l r : NativeRecordLegs.Outer q)
  (e : NativeGraftCombinedForest.Edge q) (fork : a.val.tree=.join l e r)
local notation "layout" => NativeRosterFinish.directory rows idx a l r e fork
local notation "clock" => NativeShadowFinish.build q limit idx a l r e fork
local notation "End" => Ends idx a l r e fork
local notation "count" => (idx.data.get (address rows a)).size
local notation "rank" => Fin (count-1+1)
local notation "ord" => (clock).order
local notation "node" => fun j : rank => (layout).member ((ord).get j).1

private def ends (i : rank) (u : Mem) (child : u=(node) i) : Option End :=
  match hit : (B.values[u.val.node]?).join with
  | none => none
  | some ps => by
    have cover := B.saved u
    rw [hit] at cover
    have raw := (layout).child_tree ((ord).get i).1
    have first := cover.1.2
    have last := cover.2.1.2
    have same : ((layout).children ((ord).get i).1).tree=u.val.tree :=
      raw.trans (congrArg (fun x : Mem => x.val.tree) child.symm)
    exact some ⟨i,ps.first.2,ps.last.2,by
      change _∈((layout).children ((ord).get i).1).tree.leaves
      rw [same];exact first,by
      change _∈((layout).children ((ord).get i).1).tree.leaves
      rw [same];exact last⟩

private theorem indexAt (i : rank) (u : Mem) (child : u=(node) i) (value : End)
    (found : ends B idx a l r e fork i u child=some value) : value.index=i := by
  unfold ends at found
  split at found <;> cases found
  rfl

def residents := (List.finRange (count-1+1)).filterMap (fun i => ends B idx a l r e fork i ((node) i) rfl)

/-- The pair of visible primary vertices at the ends of a ranked port block. -/
def extremes {X : Type*} (xs : List (Entry X)) : Option (X×X) :=
  xs.head?.bind (fun first => xs.getLast?.map (fun last => (first.2,last.2)))

private theorem first_of_min {X : Type*} (rel : X→X→Prop) (xs : List X) (order : xs.Pairwise rel)
    (best : X) (seen : best∈xs) (earliest : ∀x∈xs,¬rel x best) : xs.head?=some best := by
  cases xs with
  | nil => cases seen
  | cons h t =>
    rcases List.mem_cons.mp seen with rfl|after_
    · rfl
    · exact (earliest _ List.mem_cons_self ((List.pairwise_cons.mp order).1 _ after_)).elim

def block (B : Book q limit) (u : Mem) := B.input.filter (fun z => decide (embed q z.2∈u.val.tree.leaves))

private theorem endRead (sort : B.input.Pairwise (fun x y => x.1<y.1)) (i : rank) (u : Mem) (same : u=(node) i) :
    (ends B idx a l r e fork i u same).map (fun z => (z.first,z.last))=extremes (block B u) := by
  let xs := block B u
  have member (x) : x∈xs ↔ x∈B.input ∧ embed q x.2∈u.val.tree.leaves := by simp [xs,block]
  have sorted : xs.Pairwise (fun x y => x.1<y.1) := sort.sublist List.filter_sublist
  have cover := B.saved u
  unfold ends
  split
  next missing =>
    rw [missing] at cover
    have empty : xs=[] := List.eq_nil_iff_forall_not_mem.mpr (fun x h => cover x ((member _).mp h))
    change none=extremes xs
    rw [empty];rfl
  next ps hit =>
    rw [hit] at cover
    have hfirst := first_of_min (fun x y : Entry (Vertex q) => x.1<y.1) xs sorted ps.first
      ((member _).mpr cover.1) (fun x hx => not_lt_of_ge (cover.2.2 x ((member _).mp hx)).1)
    have reverse : xs.reverse.Pairwise (fun x y => y.1<x.1) := List.pairwise_reverse.mpr sorted
    have hlast := first_of_min (fun x y : Entry (Vertex q) => y.1<x.1) xs.reverse reverse ps.last
      (List.mem_reverse.mpr ((member _).mpr cover.2.1))
      (fun x hx => not_lt_of_ge (cover.2.2 x ((member _).mp (List.mem_reverse.mp hx))).2)
    rw [List.head?_reverse] at hlast
    change some (ps.first.2,ps.last.2)=extremes xs
    rw [extremes,hfirst,hlast];rfl

theorem positions (sort : B.input.Pairwise (fun x y => x.1<y.1)) :
    ((residents B idx a l r e fork).map (fun x => (x.first,x.last)))=
      (List.finRange (count-1+1)).filterMap (fun i => extremes (block B ((node) i))) := by
  simp only [residents,List.map_filterMap]
  apply List.filterMap_congr
  intro i _
  exact endRead B idx a l r e fork sort i _ rfl

theorem ordered : (residents B idx a l r e fork).Pairwise (fun x y => x.index<y.index) := by
  apply List.pairwise_filterMap.mpr
  apply (List.pairwise_lt_finRange _).imp
  intro x y less u first v last
  rw [indexAt B idx a l r e fork _ _ _ u first,indexAt B idx a l r e fork _ _ _ v last]
  exact less

def pack (ts : List End) (sorted : ts.Pairwise (fun x y => x.index<y.index)) : List (Row G P) :=
  match ts with
  | [] => []
  | x::xs =>
    let vector : Vector End (xs.length+1) := ⟨(x::xs).toArray,by simp⟩
    have order : StrictMono (fun i => (vector.get i).index) :=
      fun i j ij => List.pairwise_iff_getElem.mp sorted i.val j.val i.isLt j.isLt ij
    issue idx a l r e fork vector order

def crossings {V : Type*} (ends : List (V×V)) :=
  (ends.zip ends.tail).map fun pair => (pair.1.2,pair.2.1)

theorem purchased (ts : List End) (sort : ts.Pairwise (fun x y => x.index<y.index)) :
    (pack idx a l r e fork ts sort).map (fun o => (o.src,o.dst))=
      crossings (ts.map (fun x => (x.first,x.last))) := by
  cases ts with
  | nil => rfl
  | cons x xs =>
    apply List.ext_getElem
    · simp [pack,NativeMountedExteriorRows.issue,crossings]
    · intro i hi hj
      simp only [pack,NativeMountedExteriorRows.issue,List.getElem_map,List.getElem_finRange,
        crossings,List.getElem_zip,List.getElem_tail]
      rfl

def charge (xs : List (Row G P)) : ℝ := (xs.map (fun x => (x.road.amount:ℝ))).sum

theorem charged (ts : List End) (sort : ts.Pairwise (fun x y => x.index<y.index)) :
    charge (pack idx a l r e fork ts sort)≤8*(NativeCatalogTours.localData q limit a).cert.mass+
      2*(NativeShadowFinish.price q limit e.height:ℝ)*count := by
  cases ts with
  | nil =>
    have pos := (NativeCatalogTours.localData q limit a).cert.mass_nonnegative
    change 0≤_
    positivity
  | cons x xs =>
    let v : Vector End (xs.length+1) := ⟨(x::xs).toArray,by simp⟩
    have order : StrictMono (fun i => (v.get i).index) :=
      fun i j lt => List.pairwise_iff_getElem.mp sort i.val j.val i.isLt j.isLt lt
    have cover := NativeMountedExteriorRows.budget idx a l r e fork v order
    change charge (issue idx a l r e fork v order)≤_
    simp only [charge,issue,List.map_map,Function.comp_def]
    rw [←List.sum_toFinset _ (List.nodup_finRange _),List.toFinset_finRange]
    exact cover

def group (B : Book q limit) (idx : NativeRosterDirectory.Compiled (NativeShadowMerge.records q limit))
    (a : NativeGroupKeys.Member (NativeShadowMerge.records q limit)) : List (Row G P) :=
  match raw : a.val.tree with
  | .leaf _ => []
  | .join l e r =>
    if e.height=0 then [] else pack idx a l r e raw (residents B idx a l r e raw) (ordered B idx a l r e raw)

def exterior (f : Forest bank) : List (Row G P) :=
  let B := book f
  let idx := NativeRosterDirectory.build rows
  (NativeCatalogBoundaries.catalog rows).entries.attach.flatMap (group B idx)

def choices (f : Forest bank) (eps : 0<ε) : List (Row G P) :=
  exterior f++f.roots.toList.flatMap (NativeMountedInteriorSweep.inventory eps)

def install (f : Forest bank) (eps : 0<ε) : (r : Root bank)→NativeOrdinaryGraftedMetric.Tape r :=
  let offers := NativeOrdinaryBoundaryMetric.buckets (choices f eps)
  let fare := NativeOrdinaryGraftedMetric.pick (NativeOrdinaryGraftedMetric.base q) offers
  fun r =>
    let bins := NativeOrdinaryGraftedMetric.table r
    let tags := bins.toList.map fun block => block.head?.map Prod.fst
    let sheet := NativeRetimeMixedService.sheet (NativeOrdinaryGraftedMetric.fallbackVertex q) tags fare
    ⟨bins,rfl,sheet,by change tags.length=_;simp [tags]⟩

theorem bought (f : Forest bank) (eps : 0<ε) (r : Row G P) (found : r∈choices f eps) :
    (NativeOrdinaryGraftedMetric.pick (NativeOrdinaryGraftedMetric.base q)
      (NativeOrdinaryBoundaryMetric.buckets (choices f eps)) r.src r.dst).amount≤r.road.amount := by
  obtain ⟨v,read,cheaper⟩ := NativeOrdinaryBoundaryMetric.chosen (choices f eps) r found
  rcases r with ⟨x,y,_,road⟩
  by_cases eq : x=y
  · subst y
    change (NativeOrdinaryGraftedMetric.pick _ _ x x).amount≤road.amount
    simp [NativeOrdinaryGraftedMetric.pick]
  · change (NativeOrdinaryGraftedMetric.pick _ _ x y).amount≤road.amount
    simp only [NativeOrdinaryGraftedMetric.pick,dite_eq_right eq,read]
    split
    · exact le_trans (by assumption) cheaper
    · exact cheaper

theorem purchased_interior (f : Forest bank) (eps : 0<ε) (r : Root bank) (issued : r∈f.roots.toList)
    (o : Row G P) (present : o∈NativeMountedInteriorSweep.inventory eps r) :
    (NativeOrdinaryGraftedMetric.pick (NativeOrdinaryGraftedMetric.base q)
      (NativeOrdinaryBoundaryMetric.buckets (choices f eps)) o.src o.dst).amount≤o.road.amount :=
  bought f eps o (List.mem_append_right _ (List.mem_flatMap.mpr ⟨r,issued,present⟩))

end UndirectedSSSP.NativeMountedExteriorInstall
