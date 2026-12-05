import NativeRetimeItineraryIndex
import NativeQuotedMemoryService
import NativeGraftMixedBoundaries

/-! Install one line metric per actual registered job. A head-handle
bucket stores alternative genuine discovery quotes. Preparing a row
chooses its cheaper matching quote. Every later normalized calendar
query reads the two stored positions in its own root. -/
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1300000
namespace UndirectedSSSP.NativeRetimeMixedService
open scoped NNReal
open NativeClockGaps (Anchors Leg)
open NativeCertificateRouter (Quote)
open NativeCopiedRows (Copy)
open OriginalOutput (Graph)
variable {n c : Nat} {A V J : Type*} {G : Graph V ℝ≥0 J} {pts : Anchors A V}

structure Offer (G : Graph V ℝ≥0 J) (pts : Anchors A V) where
  src : A
  dst : A
  road : Quote G pts src dst

private def castQuote {x y a b : A} (left : x=a) (right : y=b) (q : Quote G pts x y) : Quote G pts a b :=
  ⟨q.amount,by subst a;subst b;exact q.realized⟩

def compare [DecidableEq A] (x y : A) (got : Quote G pts x y) (entry : Offer G pts) : Quote G pts x y :=
  if src : entry.src=x then if dst : entry.dst=y then
    if entry.road.amount<got.amount then castQuote src dst entry.road else got
    else got else got

private theorem decreases [DecidableEq A] (x y : A) (q : Quote G pts x y) (e : Offer G pts) :
    (compare x y q e).amount≤q.amount := by
  unfold compare
  split <;> try exact le_rfl
  split <;> try exact le_rfl
  split <;> first | exact le_rfl | exact le_of_lt (by assumption)

def buckets {p : Anchors (Copy n c) V} (offers : List (Offer G p)) :=
  BusinessIndex.bucketed (fun e : Offer G p => some e.dst.index) offers

def adjacent {p : Anchors (Copy n c) V} (base : ∀x y,Quote G p x y)
    (rows : Vector (List (Offer G p)) (8*n*c)) (x y : Copy n c) : Quote G p x y :=
  if same : x=y then castQuote rfl same (⟨0,⟨NativeCertificateTrace.stationary x,by simp⟩⟩ : Quote G p x x)
  else (rows.get y.index).foldl (compare x y) (base x y)

theorem cheaper {p : Anchors (Copy n c) V} (base : ∀x y,Quote G p x y) (rows : Vector (List (Offer G p)) (8*n*c))
    (x y : Copy n c) : (adjacent base rows x y).amount≤(base x y).amount := by
  have one (xs : List (Offer G p)) (old : Quote G p x y) : (xs.foldl (compare x y) old).amount≤old.amount := by
    induction xs generalizing old with
    | nil => rfl
    | cons e xs ih => exact (ih _).trans (decreases x y old e)
  unfold adjacent
  split
  · exact bot_le
  · exact one _ _

/-- A matching stored offer bounds the winner of a sequential price scan. -/
theorem fold_purchased [DecidableEq A] (xs : List (Offer G pts)) (r : Offer G pts)
    (issued : r∈xs) (initial : Quote G pts r.src r.dst) :
    (xs.foldl (compare r.src r.dst) initial).amount≤r.road.amount := by
  let a := r.src
  let b := r.dst
  have falls (tail : List (Offer G pts)) (old : Quote G pts a b) :
      (tail.foldl (compare a b) old).amount≤old.amount := by
    induction tail generalizing old with
    | nil => rfl
    | cons x xs ih => exact (ih _).trans (decreases a b old x)
  have wins (old : Quote G pts a b) : (compare a b old r).amount≤r.road.amount := by
    by_cases cheap : r.road.amount<old.amount
    · simp [a,b,compare,castQuote,cheap]
    · simpa [a,b,compare,castQuote,cheap] using le_of_not_gt cheap
  have best (tail : List (Offer G pts)) (old : Quote G pts a b) (mem : r∈tail) :
      (tail.foldl (compare a b) old).amount≤r.road.amount := by
    induction tail generalizing old with
    | nil => contradiction
    | cons x tail ih =>
      rcases List.mem_cons.mp mem with rfl|later
      · exact (falls tail _).trans (wins old)
      · exact ih _ later
  exact best xs initial issued

/-- A literal head/tail match bounds the purchased adjacent fare,
even when a different cheaper path is ultimately chosen. -/
theorem purchased {p : Anchors (Copy n c) V} (base : ∀x y,Quote G p x y) (xs : List (Offer G p))
    (r : Offer G p) (issued : r∈xs) :
    (adjacent base (buckets xs) r.src r.dst).amount≤r.road.amount := by
  unfold adjacent
  split
  · exact bot_le
  · apply fold_purchased
    rw [buckets,BusinessIndex.bucketed_at]
    exact List.mem_filter.mpr ⟨issued,by simp⟩

def carry (last : A) : List (Option A)→List A
  | [] => []
  | x::xs => let next := x.getD last; next::carry next xs

private theorem extent (xs : List (Option A)) (last : A) : (carry last xs).length=xs.length := by
  induction xs generalizing last with
  | nil => rfl
  | cons x xs ih => simp [carry,ih]

private theorem retained (xs : List (Option A)) (last a : A) (j : Nat) (found : xs[j]?=some (some a)) :
    (carry last xs)[j]?=some a := by
  induction xs generalizing last j with
  | nil => simp at found
  | cons x xs ih =>
    cases j with
    | zero => have eq : x=some a := Option.some.inj found; simp [carry,eq]
    | succ j => exact ih _ _ found

def stops (fallback : A) (xs : List (Option A)) : Vector A (xs.length+1) :=
  let first := (xs.findSome? id).getD fallback
  ⟨(first::carry first xs).toArray,by simp [extent]⟩

private theorem stop_read (fallback a : A) (xs : List (Option A)) (j : Nat) (found : xs[j]?=some (some a)) :
    let i : Fin (xs.length+1) := ⟨min (j+1) xs.length,Nat.lt_succ_of_le (min_le_right ..)⟩
    (stops fallback xs).get i=a := by
  have small : j<xs.length := (List.getElem?_eq_some_iff.mp found).1
  let first := (xs.findSome? id).getD fallback
  have h := retained xs first a j found
  rw [List.getElem?_eq_getElem (by rw [extent];exact small)] at h
  change (first::carry first xs)[min (j+1) xs.length]'(by simp only [List.length_cons,extent];omega)=a
  simpa only [min_eq_left (Nat.succ_le_iff.mpr small),List.getElem_cons_succ] using Option.some.inj h

structure Sheet (G : Graph V ℝ≥0 J) (pts : Anchors A V) where
  length : Nat
  labels : Vector A (length+1)
  times : Vector ℝ (length+1)
  roads : ∀i j,Quote G pts (labels.get i) (labels.get j)
  prices : ∀i j,((roads i j).amount:ℝ)=|times.get i-times.get j|

def sheet (fallback : A) (xs : List (Option A)) (edge : ∀x y,Quote G pts x y) : Sheet G pts :=
  let names := stops fallback xs
  let pieces (i : Fin xs.length) := edge (names.get i.castSucc) (names.get i.succ)
  let fees := Vector.ofFn (fun i => (pieces i).amount)
  let tape := NativeMixedItineraryMetric.build fees
  ⟨xs.length,names,tape.values,NativeMixedItineraryMetric.quote names pieces tape,fun _ _ => rfl⟩

variable (S : Sheet G pts) (slot : A→Nat)
def pos (a : A) : Fin (S.length+1) := ⟨min (slot a+1) S.length,Nat.lt_succ_of_le (min_le_right ..)⟩
def dist (a b : A) : ℝ≥0 :=
  ⟨|S.times.get (pos S slot a)-S.times.get (pos S slot b)|,abs_nonneg _⟩
theorem triangle (a b c : A) : dist S slot a c≤dist S slot a b+dist S slot b c :=
  abs_sub_le (S.times.get (pos S slot a)) (S.times.get (pos S slot b)) (S.times.get (pos S slot c))

def reader [DecidableEq A] (base : ∀x y,Quote G pts x y) (a b : A) : Quote G pts a b :=
  let i := pos S slot a
  let j := pos S slot b
  if x : S.labels.get i=a then if y : S.labels.get j=b then castQuote x y (S.roads i j) else base a b
  else base a b

theorem valid [DecidableEq A] (base : ∀x y,Quote G pts x y) (a b : A)
    (x : S.labels.get (pos S slot a)=a) (y : S.labels.get (pos S slot b)=b) :
    (reader S slot base a b).amount=dist S slot a b := by
  unfold reader
  rw [dite_eq_left x,dite_eq_left y]
  exact NNReal.coe_injective (S.prices _ _)

open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (Parameters geometry)
open NativeMemoryJobs (Forest Handle capacity)
open NativeMemoryRegistration (micro)
open NativeRetimeItineraryIndex (roots book)
open NativeReserveMetricBounds (names)
open MarkTree (Site)
variable {m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s}
  (q : mask.Quotient) (p : Parameters) (D : Forest q.addresses.size) (δ η : ℝ) (start : Fin (capacity q D))
local notation "F" => NativeMemoryJobs.family q p D δ η (micro q) (NativeMemoryRegistration.micro_positive q)
local notation "T" => NativeRoles.table (geometry q p)
local notation "H" => Handle q D
local notation "E" => OriginalRows.graph (HardeningPipeline.edges q.numerical)
local notation "points" => NativeCappedMemory.anchors q p D
local notation "base" => NativeMemoryPhysicalRoutes.quotes q p D
local notation "L" => NativeMemoryRegistration.raw q p D δ η start

structure Ready (q : mask.Quotient) (D : Forest q.addresses.size) (p : Parameters) where
  rows : Vector (Sheet (OriginalRows.graph (HardeningPipeline.edges q.numerical)) (NativeCappedMemory.anchors q p D)) D.count
  slots : Vector Nat (8*q.addresses.size*(2*capacity q D))

def prepare (offers : List (Offer E points)) : Ready q D p :=
  let rows := roots F T
  let alt := buckets offers
  let choose := adjacent base alt
  ⟨rows.map (fun xs => sheet (L).source xs choose),book rows⟩

variable (offers : List (Offer (OriginalRows.graph (HardeningPipeline.edges q.numerical)) (NativeCappedMemory.anchors q p D)))
local notation "ready" => prepare q p D δ η start offers
local notation "slotOf" => (fun a : NativeMemoryJobs.Handle q D => (ready).slots.get a.index)
variable (j : NativeCopiedForest.Job q.addresses.size (2*capacity q D) D.count)
  (listed : j∈(NativeMemoryRegistration.raw q p D δ η start).jobs)

def quotes (x y : NativeMemoryJobs.Handle q D) : Quote E points x y := reader ((ready).rows.get j.root) slotOf base x y
def metric (x y : NativeMemoryJobs.Handle q D) : ℝ≥0 := dist ((ready).rows.get j.root) slotOf x y

private theorem occurs {A : Type*} (t : NativeCappedForest.ClockTree) (label : Site t→Option A) (a : A)
    (mem : a∈names t label) : ∃u,label u=some a := by
  induction t with
  | vertex b =>
    refine ⟨.vertex b,?_⟩
    symm
    simpa [names,NativeColdLeaves.listed] using mem
  | join l w r il ir =>
    simp only [names,NativeColdLeaves.listed,List.filterMap_append,List.mem_append] at mem
    rcases mem with left|right
    · obtain ⟨u,h⟩ := il _ left;exact ⟨.left u,h⟩
    · obtain ⟨u,h⟩ := ir _ right;exact ⟨.right u,h⟩

include listed in
theorem agrees : NativeAdjacentPhysicalPlan.Agrees
    (fun x y => (quotes q p D δ η start offers j x y).amount) (metric q p D δ η start offers j)
    j.original.tree j.original.location.handle := by
  obtain ⟨i,_,hit⟩ := List.mem_filterMap.mp listed
  obtain ⟨sites,on,rfl⟩ := (NativeFiberJobs.shape ..).mp hit
  let installed := sheet (L).source ((roots F T).get i) (adjacent base (buckets offers))
  have read : (ready).rows.get i=installed := Vector.getElem_map ..
  have present (u : Site ((F).trees i.val)) (a : H) (marked : NativeFiberJobs.handle F T i u=some a) :
      installed.labels.get (pos installed slotOf a)=a := by
    have idx := NativeRetimeItineraryIndex.lookup F T i u a marked
    have raw : ((roots F T).get i)[OrderedCuts.rank u]?=some (some a) := by
      rw [NativeRetimeItineraryIndex.atRoot,List.getElem?_eq_getElem (by rw [NativeColdLeaves.size];exact OrderedCuts.rank_lt u),
        NativeColdLeaves.reads,marked]
    let target : Fin (installed.length+1) := ⟨min (OrderedCuts.rank u+1) installed.length,Nat.lt_succ_of_le (min_le_right ..)⟩
    have same : pos installed slotOf a=target := Fin.ext (congrArg (fun k => min (k+1) installed.length) idx)
    exact (congrArg installed.labels.get same).trans (stop_read _ _ _ _ raw)
  intro a ha b hb
  obtain ⟨u,left⟩ := occurs _ _ _ ha
  obtain ⟨v,right⟩ := occurs _ _ _ hb
  change (reader ((ready).rows.get i) slotOf base a b).amount=dist ((ready).rows.get i) slotOf a b
  rw [read]
  exact valid installed slotOf base a b (present _ _ left) (present _ _ right)

def compile := NativeQuotedMemoryService.compile q p D δ η start (quotes q p D δ η start offers j) j listed

theorem normalized :
    let code := compile q p D δ η start offers j listed
    NativeCappedGridResidency.Normal code.depth code.program none :=
  NativeQuotedMemoryService.normalized_at q p D δ η start (quotes q p D δ η start offers j) j listed
    (metric q p D δ η start offers j) (triangle ((ready).rows.get j.root) slotOf) (agrees q p D δ η start offers j listed)

end UndirectedSSSP.NativeRetimeMixedService
