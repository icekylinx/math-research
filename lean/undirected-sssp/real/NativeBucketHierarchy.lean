import NativeMergeHierarchy
import ReferenceShadows
import BusinessIndex

/-! Scatter attained shadow links by cached integer bucket and pass the actual
nonempty link rows to the ranked merge hierarchy. -/
namespace UndirectedSSSP.NativeBucketHierarchy

open scoped NNReal BigOperators
open NativeMergeHierarchy (Link Tree State Arc Class)
open ReferenceShadows (GateLink CorridorLink TreeLink)
open Bottleneck (Path)

variable {n q e b : Nat}

inductive Source (n q e : Nat)
  | gate (row : GateLink n q)
  | corridor (row : CorridorLink n e)
  | inherited (row : TreeLink n e)

def Source.tail : Source n q e → Fin (n + q)
  | .gate row => row.state.natAdd n
  | .corridor row => row.tail.castAdd q
  | .inherited row => row.child.castAdd q

def Source.head : Source n q e → Fin (n + q)
  | .gate row => row.shadow.castAdd q
  | .corridor row => row.head.castAdd q
  | .inherited row => row.parent.castAdd q

def Source.price : Source n q e → ℝ≥0
  | .gate row => row.price
  | .corridor row => row.price
  | .inherited row => (ofLex row.stamp).1

def Source.event (source : Source n q e) (height : ℝ≥0) :
    Link (n + q) (Source n q e) ℝ≥0 :=
  ⟨source.tail, source.head, source, height⟩

abbrev Registered (n q e b : Nat) := Source n q e × Fin b

noncomputable section

/-- Stable grouping uses only the integer bucket of each attained link.
Bucketing never identifies two physical endpoints or original row IDs. -/
def ordered (heights : Vector ℝ≥0 b) (events : List (Registered n q e b)) :
    List (Link (n + q) (Source n q e) ℝ≥0) :=
  let rows := BusinessIndex.bucketed (fun r => some r.2) events
  (List.finRange b).flatMap (fun slot =>
    (rows.get slot).map (fun r => r.1.event (heights.get slot)))

private theorem bucket_mem (events : List (Registered n q e b))
    (r : Registered n q e b) (slot : Fin b) :
    r ∈ (BusinessIndex.bucketed (fun r => some r.2) events).get slot ↔
      r ∈ events ∧ r.2 = slot := by
  simp [BusinessIndex.bucketed_at]

theorem ordered_mem (heights : Vector ℝ≥0 b) (events : List (Registered n q e b))
    (link : Link (n + q) (Source n q e) ℝ≥0) :
    link ∈ ordered heights events ↔
      ∃ row ∈ events, link = row.1.event (heights.get row.2) := by
  constructor
  · intro mem
    obtain ⟨slot,_,listed⟩ := List.mem_flatMap.1 mem
    obtain ⟨r,hit,rfl⟩ := List.mem_map.1 listed
    obtain ⟨present,rfl⟩ := (bucket_mem events r slot).1 hit
    exact ⟨r,present,rfl⟩
  · rintro ⟨r,mem,rfl⟩
    exact List.mem_flatMap.2 ⟨r.2,List.mem_finRange _,List.mem_map.2
      ⟨r,(bucket_mem events r r.2).2 ⟨mem,rfl⟩,rfl⟩⟩

private theorem order_flat {V T : Type*} {C : V → V → Prop} {D : T → T → Prop}
    (emit : V → List T) {sites : List V} (sorted : sites.Pairwise C)
    (single : ∀ v, (emit v).Pairwise D)
    (across : ∀ a b, C a b → ∀ x ∈ emit a, ∀ y ∈ emit b, D x y) :
    (sites.flatMap emit).Pairwise D := by
  induction sites with
  | nil => simp
  | cons a vs ih =>
    obtain ⟨first,tail⟩ := List.pairwise_cons.1 sorted
    apply List.pairwise_append.2
    refine ⟨single a,ih tail,?_⟩
    intro x hx y hy
    obtain ⟨b,hb,found⟩ := List.mem_flatMap.1 hy
    exact across a b (first b hb) x hx y found

theorem ordered_sorted (heights : Vector ℝ≥0 b) (events : List (Registered n q e b))
    (ascending : ∀ x y, x ≤ y → heights.get x ≤ heights.get y) :
    (ordered heights events).Pairwise (fun a b => a.height ≤ b.height) := by
  let rows := BusinessIndex.bucketed (fun r => some r.2) events
  let emit := fun slot => (rows.get slot).map (fun r => r.1.event (heights.get slot))
  have proper {slot : Fin b} {row} (mem : row ∈ emit slot) : row.height = heights.get slot := by
    obtain ⟨s,_,rfl⟩ := List.mem_map.1 mem
    rfl
  change ((List.finRange b).flatMap emit).Pairwise _
  apply order_flat emit (List.pairwise_lt_finRange b)
  · intro slot
    apply List.pairwise_iff_forall_sublist.2
    intro x y ss
    rw [proper (ss.subset (by simp)), proper (ss.subset (by simp))]
  · intro a b order x hx y hy
    rw [proper hx,proper hy]
    exact ascending a b order.le

private theorem partition_length (events : List (Registered n q e b)) :
    (∑ i : Fin b, (events.filter (fun r => decide (r.2 = i))).length) = events.length := by
  induction events with
  | nil => simp
  | cons r rs ih =>
    have count (i : Fin b) : ((r :: rs).filter (fun o => decide (o.2 = i))).length =
        (rs.filter (fun o => decide (o.2 = i))).length + if r.2 = i then 1 else 0 := by
      by_cases hit : r.2 = i <;> simp [hit]
    simp only [count,Finset.sum_add_distrib,List.length_cons,ih]
    simp

/-- Each registration supplies one row in exactly one bucket, including
multiple occurrences with identical endpoints or prices. -/
theorem ordered_length (heights : Vector ℝ≥0 b) (events : List (Registered n q e b)) :
    (ordered heights events).length = events.length := by
  unfold ordered
  simp only [List.length_flatMap,List.length_map,BusinessIndex.bucketed_at,
    Option.some.injEq]
  rw [← List.sum_toFinset _ (List.nodup_finRange b),List.toFinset_finRange]
  exact partition_length events


def build (heights : Vector ℝ≥0 b) (events : List (Registered n q e b)) :
    State (n + q) (Source n q e) ℝ≥0 :=
  NativeMergeHierarchy.build (ordered heights events)

def atHeight (heights : Vector ℝ≥0 b) (events : List (Registered n q e b))
    (allow : ℝ≥0 → Prop) (x y : Fin (n + q)) : Prop :=
  ∃ r ∈ events, allow (heights.get r.2) ∧
    ((x = r.1.tail ∧ y = r.1.head) ∨ (x = r.1.head ∧ y = r.1.tail))

theorem ordered_arc (heights : Vector ℝ≥0 b) (events : List (Registered n q e b))
    (allow : ℝ≥0 → Prop) (x y : Fin (n + q)) :
    Arc (ordered heights events) allow x y ↔ atHeight heights events allow x y := by
  constructor
  · rintro ⟨link,mem,gate,ends⟩
    obtain ⟨r,registered,rfl⟩ := (ordered_mem heights events link).1 mem
    exact ⟨r,registered,gate,ends⟩
  · rintro ⟨r,registered,gate,ends⟩
    exact ⟨r.1.event _,(ordered_mem heights events _).2 ⟨r,registered,rfl⟩,gate,ends⟩

theorem build_exact (heights : Vector ℝ≥0 b) (events : List (Registered n q e b))
    (ascending : ∀ x y, x ≤ y → heights.get x ≤ heights.get y)
    (allow : ℝ≥0 → Prop) (down : ∀ {u v}, u ≤ v → allow v → allow u) (x y : Fin (n + q)) :
    Class (build heights events) allow x y ↔ Path (atHeight heights events allow) x y := by
  unfold build
  rw [NativeMergeHierarchy.build_exact _ (ordered_sorted heights events ascending) allow down]
  exact ⟨Path.mono (fun h => (ordered_arc heights events allow _ _).1 h),
    Path.mono (fun h => (ordered_arc heights events allow _ _).2 h)⟩

/-- A merge genuinely stores an attained row with its certified numeric
bracket. The exact link ID is retained for the physical certificate. -/
theorem forest_attained (heights : Vector ℝ≥0 b) (events : List (Registered n q e b))
    (ascending : ∀ x y, x ≤ y → heights.get x ≤ heights.get y)
    (bracket : ∀ r ∈ events, heights.get r.2 ≤ r.1.price ∧ r.1.price ≤ 2 * heights.get r.2)
    {t : Tree (n + q) (Source n q e) ℝ≥0} (present : t ∈ NativeMergeHierarchy.forest (build heights events))
    {link : Link (n + q) (Source n q e) ℝ≥0} (inside : link ∈ t.links) :
    link.height ≤ link.id.price ∧ link.id.price ≤ 2 * link.height := by
  have mem := NativeMergeHierarchy.forest_link (ordered_sorted heights events ascending) present inside
  obtain ⟨r,inList,rfl⟩ := (ordered_mem heights events link).1 mem
  exact bracket r inList

variable {num m k : Nat} {s : Fin num} {es : OriginalMarks.Original num m}
  {p : OriginalMarks.Prepared es s k} {g : HardeningPipeline.Geometry es p}
  {included : ∀ x, OriginalMarks.selected p x = true → g.stage.hard.get x = true}

local notation "Pivots" => ReferencePivots.Result g included
private abbrev Edges (out : Pivots) := (HostReferencePairs.representatives out.reference.edges).length

/-- Every actual shadow link is registered with its original physical row.
State and shadow addresses have disjoint dense ranges. -/
def sources (out : Pivots) (batch : ReferenceShadows.Batch out q) :
    List (Source out.reference.index.size q (Edges out)) :=
  batch.gates.map Source.gate ++ batch.corridors.map Source.corridor ++
    batch.inherited.map Source.inherited

theorem source_count (out : Pivots) (batch : ReferenceShadows.Batch out q) :
    (sources out batch).length =
      batch.gates.length + batch.corridors.length + batch.inherited.length := by
  simp [sources, Nat.add_assoc]

theorem source_gate (out : Pivots) (batch : ReferenceShadows.Batch out q)
    (r : GateLink out.reference.index.size q) : .gate r ∈ sources out batch ↔ r ∈ batch.gates := by
  simp [sources]

theorem source_corridor (out : Pivots) (batch : ReferenceShadows.Batch out q)
    (r : CorridorLink out.reference.index.size (Edges out)) :
    .corridor r ∈ sources out batch ↔ r ∈ batch.corridors := by
  simp [sources]

theorem source_inherited (out : Pivots) (batch : ReferenceShadows.Batch out q)
    (r : TreeLink out.reference.index.size (Edges out)) :
    .inherited r ∈ sources out batch ↔ r ∈ batch.inherited := by
  simp [sources]

/-- Register only actual rows. Thus an empty stream can use an empty
price table even when native state or shadow addresses are present. -/
def register (out : Pivots) (batch : ReferenceShadows.Batch out q)
    (bucket : ∀ r, r ∈ sources out batch → Fin b) :
    List (Registered out.reference.index.size q (Edges out) b) :=
  (sources out batch).attach.map (fun r => (r.val,bucket r.val r.property))

theorem register_mem (out : Pivots) (batch : ReferenceShadows.Batch out q)
    (bucket : ∀ r, r ∈ sources out batch → Fin b) (r : Source out.reference.index.size q (Edges out))
    (i : Fin b) : (r,i) ∈ register out batch bucket ↔ ∃ h, bucket r h = i := by
  constructor
  · intro mem
    obtain ⟨row,_,eq⟩ := List.mem_map.1 mem
    obtain ⟨site,registered⟩ := row
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    exact ⟨registered,rfl⟩
  · rintro ⟨h,rfl⟩
    exact List.mem_map.2 ⟨⟨r,h⟩,List.mem_attach _ _,rfl⟩

def batchForest (out : Pivots) (batch : ReferenceShadows.Batch out q)
    (heights : Vector ℝ≥0 b) (bucket : ∀ r, r ∈ sources out batch → Fin b) :=
  build heights (register out batch bucket)

/-- The actual gate, corridor and inherited rows give the exact cut classes
on their registered nonempty integer buckets. -/
theorem batchForest_strict (out : Pivots) (batch : ReferenceShadows.Batch out q)
    (heights : Vector ℝ≥0 b) (bucket : ∀ r, r ∈ sources out batch → Fin b)
    (ascending : ∀ x y, x ≤ y → heights.get x ≤ heights.get y) (a : ℝ≥0)
    (x y : Fin (out.reference.index.size + q)) :
    Class (batchForest out batch heights bucket) (· < a) x y ↔
      Path (atHeight heights (register out batch bucket) (· < a)) x y :=
  build_exact heights (register out batch bucket) ascending _ (fun h t => h.trans_lt t) x y

theorem batchForest_inclusive (out : Pivots) (batch : ReferenceShadows.Batch out q)
    (heights : Vector ℝ≥0 b) (bucket : ∀ r, r ∈ sources out batch → Fin b)
    (ascending : ∀ x y, x ≤ y → heights.get x ≤ heights.get y) (a : ℝ≥0)
    (x y : Fin (out.reference.index.size + q)) :
    Class (batchForest out batch heights bucket) (· ≤ a) x y ↔
      Path (atHeight heights (register out batch bucket) (· ≤ a)) x y :=
  build_exact heights (register out batch bucket) ascending _ (fun h t => h.trans t) x y

end

end UndirectedSSSP.NativeBucketHierarchy
