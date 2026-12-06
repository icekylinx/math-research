import HostReferencePairs
import HardHosts
import HandledPrimMST
import MSTCutReplacement

/-! The old-mark contraction used by the first reference MST. Quotient
edges retain their original reference IDs. Lifting stops at the first
marked site when it reaches the identified root. -/

noncomputable section

namespace UndirectedSSSP.ReferenceMarkedForest

open scoped NNReal
open TruncatedPrim (Connected Walk Dart)
open Finset
open Discovery (Record)

variable {n m : Nat}

abbrev Edges (n m : Nat) := OriginalRows.Input n m ℝ≥0

def graph (edges : Edges n m) := TruncatedPrim.tagged (NativeGrid.record edges)

private def representatives (name : Fin n → Fin n) : Vector (Option (Fin n)) n :=
  Vector.ofFn (fun x => some (name x))

def dense (name : Fin n → Fin n) := NativeBodies.dense (representatives name)

abbrev Slot (name : Fin n → Fin n) := Fin (dense name).size

private theorem find_index (name : Fin n → Fin n) (x : Fin n) :
    ∃ i, (dense name).owner.get x=some i ∧ (dense name).roots.get i=name x :=
  ((dense name).maps x (name x)).mp (Vector.getElem_ofFn x.isLt)

def number (name : Fin n → Fin n) (x : Fin n) : Slot name :=
  ((dense name).owner.get x).get (by obtain ⟨i,h,_⟩ := find_index name x; simp [h])

theorem number_read (name : Fin n → Fin n) (x : Fin n) : (dense name).owner.get x=some (number name x) :=
  (Option.some_get _).symm

theorem number_rep (name : Fin n → Fin n) (x : Fin n) : (dense name).roots.get (number name x)=name x := by
  obtain ⟨i,atX,answer⟩ := find_index name x
  have eq := Option.some.inj ((number_read name x).symm.trans atX)
  exact (congrArg (dense name).roots.get eq).trans answer

theorem number_surjective (name : Fin n → Fin n) : Function.Surjective (number name) := by
  intro i
  obtain ⟨x,h⟩ := (dense name).occupied i
  exact ⟨x,Option.some.inj ((number_read name x).symm.trans h)⟩

theorem number_eq (name : Fin n → Fin n) (x y : Fin n) : number name x=number name y ↔ name x=name y := by
  constructor
  · intro same
    simpa only [number_rep] using congrArg (dense name).roots.get same
  · intro same
    exact (dense name).unique (by simp only [number_rep,same])

def initialName (marked : Fin n → Bool) (root : Fin n) (x : Fin n) : Fin n :=
  if marked x then root else x

def initialNumber (marked : Fin n → Bool) (root : Fin n) := number (initialName marked root)

def firstGraph (edges : Edges n m) (marked : Fin n → Bool) (root : Fin n) :=
  TruncatedPrim.quotient (graph edges) (initialNumber marked root)

theorem first_connected (edges : Edges n m) (marked : Fin n → Bool) (root : Fin n)
    (connected : Connected (graph edges)) : Connected (firstGraph edges marked root) :=
  TruncatedPrim.connected_quotient _ connected _ (number_surjective (initialName marked root))

/-- These are the original reference IDs picked by the actual handled MST on
the graph with all old marks identified. -/
def first (edges : Edges n m) (marked : Fin n → Bool) (root : Fin n) (connected : Connected (graph edges)) :=
  HandledPrimMST.four (firstGraph edges marked root) (first_connected edges marked root connected)

private theorem isolate_unmarked (marked : Fin n → Bool) (root : Fin n) (rootMark : marked root=true)
    {x y : Fin n} (unmarked : marked x=false) (same : initialNumber marked root x=initialNumber marked root y) :
    x=y := by
  have eq := (number_eq (initialName marked root) x y).mp same
  by_cases mark : marked y=true
  · have conflict : x=root := by simpa [initialName,unmarked,mark] using eq
    exact False.elim (by rw [conflict,rootMark] at unmarked; contradiction)
  · simpa [initialName,unmarked,mark] using eq

private theorem marked_number (marked : Fin n → Bool) (root : Fin n) {x : Fin n} (mark : marked x=true) :
    initialNumber marked root x=initialNumber marked root root := by
  apply (number_eq (initialName marked root) x root).mpr
  simp [initialName,mark]

private theorem tail_covered {W : Type*} {b : Nat} (g : TruncatedPrim.Graph n m W) (name : Fin n → Fin b) (d : Dart m) :
    TruncatedPrim.tail (TruncatedPrim.quotient g name) d = name (TruncatedPrim.tail g d) := by
  cases h : d.2 <;> simp [TruncatedPrim.tail,TruncatedPrim.quotient,h]

private theorem head_covered {W : Type*} {b : Nat} (g : TruncatedPrim.Graph n m W) (name : Fin n → Fin b) (d : Dart m) :
    TruncatedPrim.head (TruncatedPrim.quotient g name) d = name (TruncatedPrim.head g d) := by
  cases h : d.2 <;> simp [TruncatedPrim.head,TruncatedPrim.quotient,h]

/-- A quotient walk toward the identified root lifts to an original-ID walk
ending at the first old marked site it reaches. -/
theorem stops_at_mark (edges : Edges n m) (marked : Fin n → Bool) (root : Fin n) (rootMark : marked root=true)
    {ids : List (Fin m)} {u v : Slot (initialName marked root)}
    (path : Walk (firstGraph edges marked root) ids u v)
    (finish : v=initialNumber marked root root) (x : Fin n) (start : initialNumber marked root x=u) :
    ∃ mark, marked mark=true ∧ Walk (graph edges) ids x mark := by
  induction path generalizing x with
  | nil y =>
    by_cases has : marked x=true
    · exact ⟨x,has,.nil _⟩
    · have same := isolate_unmarked marked root rootMark (Bool.eq_false_of_not_eq_true has) (start.trans finish)
      exact (has (same ▸ rootMark)).elim
  | @cons u mid v arc path ih =>
    by_cases has : marked x=true
    · exact ⟨x,has,.nil _⟩
    · obtain ⟨d,retained,src,dst⟩ := arc
      change TruncatedPrim.tail (TruncatedPrim.quotient (graph edges) (initialNumber marked root)) d=u at src
      change TruncatedPrim.head (TruncatedPrim.quotient (graph edges) (initialNumber marked root)) d=mid at dst
      rw [tail_covered] at src
      rw [head_covered] at dst
      have atX := isolate_unmarked marked root rootMark (Bool.eq_false_of_not_eq_true has) (start.trans src.symm)
      obtain ⟨old,mark,route⟩ := ih finish (TruncatedPrim.head (graph edges) d) dst
      exact ⟨old,mark,.cons ⟨d,retained,atX.symm,rfl⟩ route⟩

theorem first_reaches_mark (edges : Edges n m) (marked : Fin n → Bool) (root : Fin n)
    (rootMark : marked root=true) (connected : Connected (graph edges)) (x : Fin n) :
    ∃ mark, marked mark=true ∧ Walk (graph edges) (first edges marked root connected).kept x mark :=
  stops_at_mark edges marked root rootMark
    (HandledPrimMST.spanning (firstGraph edges marked root) (first_connected edges marked root connected)
      (initialNumber marked root x) (initialNumber marked root root)) rfl x rfl

private def bitmap (ids : List (Fin m)) : Vector Bool m :=
  ids.foldr (fun i flags => flags.set i.val true i.isLt) (Vector.replicate m false)

private theorem bitmap_read (ids : List (Fin m)) (x : Fin m) : (bitmap ids).get x=true ↔ x∈ids := by
  induction ids with
  | nil =>
    have empty : (bitmap ([] : List (Fin m))).get x=false := Vector.getElem_replicate x.isLt
    simp [empty]
  | cons h tail ih =>
    by_cases same : h=x
    · subst h
      have atX : (bitmap (x::tail)).get x=true := Vector.getElem_set_self x.isLt
      simp [atX]
    · have away : (bitmap (h::tail)).get x=(bitmap tail).get x :=
        Vector.getElem_set_ne h.isLt x.isLt (fun eq => same (Fin.ext eq))
      simpa only [away,List.mem_cons,Ne.symm same,false_or] using ih

/-- Marked sites are seeded separately. Scanning an edge into an old mark
cannot replace that mark's root record with a parent. -/
def selectedRows (edges : Edges n m) (ids : List (Fin m)) (marked : Fin n → Bool) : HardHosts.Rows n m :=
  let adj := OriginalRows.build edges
  let keep := bitmap ids
  fun x => (adj.get x).filter (fun p => keep.get p.2 && !(marked p.1))

theorem selected_row (edges : Edges n m) (ids : List (Fin m)) (marked : Fin n → Bool)
    (x y : Fin n) (id : Fin m) : (y,id)∈selectedRows edges ids marked x ↔
      OriginalOutput.Incident (OriginalRows.graph edges) id x (edges.get id).weight y ∧
      id∈ids ∧ marked y=false := by
  rw [selectedRows,List.mem_filter,OriginalRows.incidence]
  simp [bitmap_read]

private theorem incident_arc (edges : Edges n m) (ids : List (Fin m)) {x y : Fin n} {i : Fin m}
    (kept : i∈ids) (edge : OriginalOutput.Incident (OriginalRows.graph edges) i x (edges.get i).weight y) :
    TruncatedPrim.arc (graph edges) ids x y := by
  obtain ⟨row,read,_,orientation⟩ := edge
  cases Option.some.inj read
  rcases orientation with ⟨a,b⟩ | ⟨a,b⟩
  · exact ⟨(i,false),kept,a,b⟩
  · exact ⟨(i,true),kept,b,a⟩

private theorem arc_row (edges : Edges n m) (ids : List (Fin m)) (marked : Fin n → Bool)
    {x y : Fin n} (arc : TruncatedPrim.arc (graph edges) ids x y) (soft : marked y=false) :
    ∃ i, (y,i) ∈ selectedRows edges ids marked x := by
  obtain ⟨⟨i,dir⟩,member,rfl,rfl⟩ := arc
  refine ⟨i,(selected_row edges ids marked ..).mpr ⟨?_,member,soft⟩⟩
  cases dir
  · exact ⟨edges.get i,rfl,rfl,.inl ⟨rfl,rfl⟩⟩
  · exact ⟨edges.get i,rfl,rfl,.inr ⟨rfl,rfl⟩⟩

private theorem reverse_path (edges : Edges n m) (ids : List (Fin m)) {x y : Fin n}
    (path : Walk (graph edges) ids x y) : Walk (graph edges) ids y x := by
  apply Kruskal.reverse_path (r := TruncatedPrim.arc (graph edges) ids) _ path
  rintro a b ⟨⟨id,dir⟩,retained,rfl,rfl⟩
  refine ⟨(id,!dir),retained,?_,?_⟩ <;> cases dir <;> rfl

/-- The first selected parent edges are explored once from the old marks
with the existing bounded direct-address discovery executor. -/
def recover (edges : Edges n m) (ids : List (Fin m)) (marked : Fin n → Bool) : HardHosts.Trace n m :=
  HardHosts.runFor (selectedRows edges ids marked) (n+2*m) (Vector.replicate n false) (HardHosts.seeds marked)

private abbrev Pending (marked : Fin n → Bool) : List (Record (Fin n) (Fin m)) :=
  (HardHosts.seeds marked).map HardHosts.Item.record

theorem recovery_projects (edges : Edges n m) (ids : List (Fin m)) (marked : Fin n → Bool) :
    (recover edges ids marked).items.map HardHosts.Item.record =
      Discovery.run (selectedRows edges ids marked) univ (Pending marked) := by
  let adj := selectedRows edges ids marked
  let seen : Vector Bool n := Vector.replicate n false
  have budget : TightTreeRecovery.pendingWork adj univ (Pending marked) ≤ n+2*m := by
    unfold TightTreeRecovery.pendingWork
    apply Nat.add_le_add
    · simp only [Pending,HardHosts.seeds,List.length_map]
      exact (List.length_filter_le _ _).trans_eq List.length_finRange
    · rw [← OriginalRows.row_mass edges]
      apply Finset.sum_le_sum
      intro v _
      exact List.length_filter_le _ _
  have log := HardHosts.records adj (n+2*m) seen (HardHosts.seeds marked)
  have run := TightTreeRecovery.runFor_spec adj (n+2*m) seen univ (Pending marked)
    (by intro v; change (Vector.replicate n false)[v.val]=false ↔ _; simp) budget
  exact log.1.trans run.1

theorem recovery_complete (edges : Edges n m) (ids : List (Fin m)) (marked : Fin n → Bool)
    (covers : ∀ x, ∃ mark, marked mark=true ∧ Walk (graph edges) ids x mark) (x : Fin n) :
    ∃ item ∈ (recover edges ids marked).items, item.record.site=x := by
  let adj := selectedRows edges ids marked
  let all := Discovery.run adj univ (Pending marked)
  have seeded (v : Fin n) (yes : marked v=true) : v∈Discovery.sites all := by
    let record : Record (Fin n) (Fin m) := ⟨v,none,0⟩
    have mem : record ∈ Pending marked := by
      unfold Pending HardHosts.seeds
      rw [List.map_map]
      exact List.mem_map.mpr ⟨v,List.mem_filter.mpr ⟨List.mem_finRange _,yes⟩,rfl⟩
    exact Discovery.pending adj univ _ record mem (Finset.mem_univ v)
  have along {a b : Fin n} (path : Walk (graph edges) ids a b) :
      a∈Discovery.sites all → b∈Discovery.sites all := by
    induction path with
    | nil => exact id
    | @cons a b c step more ih =>
      intro here
      apply ih
      cases h : marked b with
      | true => exact seeded b h
      | false =>
        obtain ⟨i,edge⟩ := arc_row edges ids marked step h
        obtain ⟨r,found,src⟩ := List.mem_map.mp here
        exact Discovery.closed adj _ _ r found b i (src.symm ▸ edge) (Finset.mem_univ _)
  obtain ⟨mark,yes,path⟩ := covers x
  have reach := along (reverse_path edges ids path) (seeded mark yes)
  change x ∈ Discovery.sites (Discovery.run adj univ (Pending marked)) at reach
  rw [←recovery_projects edges ids marked] at reach
  simp only [Discovery.sites,List.map_map,Function.comp_def] at reach
  exact List.mem_map.mp reach

structure Owned (edges : Edges n m) (ids : List (Fin m)) (marked : Fin n → Bool) (item : HardHosts.Item n m) : Prop where
  old : marked item.host=true
  reaches : Walk (graph edges) ids item.host item.record.site
  ownRoot : marked item.record.site=true → item.host=item.record.site ∧ item.record.parent=none
  realParent : ∀ {x i}, item.record.parent=some (x,i) → i∈ids ∧
    OriginalOutput.Incident (OriginalRows.graph edges) i x (edges.get i).weight item.record.site

private theorem child_owned (edges : Edges n m) (ids : List (Fin m)) (marked : Fin n → Bool)
    {a b : HardHosts.Item n m} (previous : Owned edges ids marked a)
    (new : b ∈ (Discovery.children (selectedRows edges ids marked) a.record).map (fun r => ⟨r,a.host⟩)) :
    Owned edges ids marked b := by
  unfold Discovery.children at new
  rw [List.map_map] at new
  obtain ⟨⟨y,i⟩,edge,rfl⟩ := List.mem_map.mp new
  obtain ⟨actual,retained,notMark⟩ := (selected_row edges ids marked a.record.site y i).mp edge
  refine ⟨previous.old,previous.reaches.append (.cons (incident_arc edges ids retained actual) (.nil _)),?_,?_⟩
  · intro mark
    exact (Bool.false_ne_true (notMark.symm.trans mark)).elim
  · intro x j parent
    change some (a.record.site,i)=some (x,j) at parent
    have eq := Option.some.inj parent
    cases eq
    exact ⟨retained,actual⟩

private theorem run_owned (edges : Edges n m) (ids : List (Fin m)) (marked : Fin n → Bool)
    (fuel : Nat) (seen : Vector Bool n) (pending : List (HardHosts.Item n m))
    (owned : ∀ item ∈ pending, Owned edges ids marked item) :
    ∀ item ∈ (HardHosts.runFor (selectedRows edges ids marked) fuel seen pending).items,
      Owned edges ids marked item := by
  induction fuel generalizing seen pending with
  | zero => simp [HardHosts.runFor]
  | succ fuel ih =>
    cases pending with
    | nil => simp [HardHosts.runFor]
    | cons p rest =>
      simp only [HardHosts.runFor]
      split
      · exact ih _ _ (fun item h => owned item (List.mem_cons_of_mem _ h))
      · intro item found
        rcases List.mem_cons.mp found with rfl | later
        · exact owned _ List.mem_cons_self
        · apply ih _ _ _ _ later
          intro q next
          rcases List.mem_append.mp next with new | old
          · exact child_owned edges ids marked (owned p List.mem_cons_self) new
          · exact owned q (List.mem_cons_of_mem _ old)

theorem recovery_owned (edges : Edges n m) (ids : List (Fin m)) (marked : Fin n → Bool)
    (item : HardHosts.Item n m) (found : item∈(recover edges ids marked).items) : Owned edges ids marked item := by
  apply run_owned edges ids marked _ _ _ _ item found
  intro r seen
  obtain ⟨h,yes,rfl⟩ := List.mem_map.mp seen
  exact ⟨(List.mem_filter.mp yes).2,.nil _,fun _ => ⟨rfl,rfl⟩,fun parent => by contradiction⟩

private def writeSlots (items : List (HardHosts.Item n m)) : Vector (Option (HardHosts.Item n m)) n :=
  items.foldr (fun row bank => bank.set row.record.site.val (some row) row.record.site.isLt)
    (Vector.replicate n none)

private theorem saved_at (items : List (HardHosts.Item n m)) (x : Fin n) :
    (writeSlots items).get x = (items.find? (fun i => i.record.site == x)) := by
  induction items with
  | nil => exact Vector.getElem_replicate x.isLt
  | cons i rest ih =>
    by_cases same : i.record.site=x
    · have hit : (writeSlots (i::rest)).get x=some i := by
        rw [←same]
        exact Vector.getElem_set_self i.record.site.isLt
      simp [hit,same]
    · have miss : (writeSlots (i::rest)).get x=(writeSlots rest).get x :=
        Vector.getElem_set_ne i.record.site.isLt x.isLt (fun eq => same (Fin.ext eq))
      simp [miss,ih,same]

structure FirstForest (edges : Edges n m) (marked : Fin n → Bool) (root : Fin n) where
  ids : List (Fin m)
  cuts : ∀ i ∈ ids, TruncatedPrim.CutWitness (graph edges) i
  table : Vector (Option (HardHosts.Item n m)) n
  complete : ∀ x, ∃ i, table.get x=some i ∧ i.record.site=x ∧ Owned edges ids marked i

/-- The first-stage result stores every original mark as a distinct root and
recovers the recorded native parent edge at every other hard site. -/
def buildFirst (edges : Edges n m) (marked : Fin n → Bool) (root : Fin n)
    (rootMark : marked root=true) (connected : Connected (graph edges)) : FirstForest edges marked root := by
  let run := first edges marked root connected
  let trace := recover edges run.kept marked
  refine ⟨run.kept,fun i here => TruncatedPrim.lift_cut (graph edges) (initialNumber marked root) (run.witnessed i here),
    writeSlots trace.items,?_⟩
  intro x
  obtain ⟨item,mem,hit⟩ := recovery_complete edges run.kept marked
    (first_reaches_mark edges marked root rootMark connected) x
  have h : ∃ v∈trace.items, (v.record.site == x)=true := ⟨item,mem,by simp [hit]⟩
  have hasEntry := List.find?_isSome.mpr h
  cases selected : trace.items.find? (fun v => v.record.site == x) with
  | none => simp [selected] at hasEntry
  | some v =>
    have read : (writeSlots trace.items).get x=some v := (saved_at trace.items x).trans selected
    have accepts := List.find?_some (p := fun item : HardHosts.Item n m => item.record.site == x) (a := v) selected
    have hx : v.record.site=x := beq_iff_eq.mp accepts
    exact ⟨v,read,hx,recovery_owned edges run.kept marked v (List.mem_of_find?_eq_some selected)⟩

def FirstForest.owner {edges : Edges n m} {marked : Fin n → Bool} {root : Fin n}
    (f : FirstForest edges marked root) (x : Fin n) : Fin n :=
  ((f.table.get x).map HardHosts.Item.host).getD root

def FirstForest.parent {edges : Edges n m} {marked : Fin n → Bool} {root : Fin n}
    (f : FirstForest edges marked root) (x : Fin n) : Option (Fin n × Fin m) :=
  (f.table.get x).bind (fun item => item.record.parent)

theorem FirstForest.owner_sound {edges : Edges n m} {marked : Fin n → Bool} {root : Fin n}
    (f : FirstForest edges marked root) (x : Fin n) : marked (f.owner x)=true ∧ Walk (graph edges) f.ids (f.owner x) x := by
  obtain ⟨i,hit,whereAt,proof⟩ := f.complete x
  simpa only [FirstForest.owner,hit,Option.map_some,Option.getD_some,whereAt] using And.intro proof.old proof.reaches

theorem FirstForest.still_root {edges : Edges n m} {marked : Fin n → Bool} {root : Fin n}
    (f : FirstForest edges marked root) (x : Fin n) (old : marked x=true) : f.owner x=x ∧ f.parent x=none := by
  obtain ⟨i,hit,whereAt,proof⟩ := f.complete x
  simpa only [FirstForest.owner,FirstForest.parent,hit,Option.map_some,Option.getD_some,Option.bind_some,whereAt] using
    proof.ownRoot (whereAt ▸ old)

theorem FirstForest.parent_sound {edges : Edges n m} {marked : Fin n → Bool} {root : Fin n}
    (f : FirstForest edges marked root) {x y : Fin n} {i : Fin m} (chosen : f.parent x=some (y,i)) :
    i∈f.ids ∧ OriginalOutput.Incident (OriginalRows.graph edges) i y (edges.get i).weight x := by
  obtain ⟨item,hit,whereAt,proof⟩ := f.complete x
  simpa only [whereAt] using proof.realParent (by simpa only [FirstForest.parent,hit,Option.bind_some] using chosen)

def FirstForest.contraction {edges : Edges n m} {marked : Fin n → Bool} {root : Fin n}
    (f : FirstForest edges marked root) : TruncatedPrim.Contraction (graph edges) (dense f.owner).size f.ids := by
  let table := dense f.owner
  refine ⟨number f.owner,table.roots.get,?_,?_⟩
  · intro representative
    obtain ⟨x,hit⟩ := number_surjective f.owner representative
    have read : table.roots.get representative=f.owner x := (congrArg table.roots.get hit).symm.trans (number_rep f.owner x)
    have fixes := (f.still_root (f.owner x) (f.owner_sound x).1).1
    apply (table.unique _)
    rw [number_rep,read,fixes]
  · intro x
    rw [number_rep]
    exact reverse_path edges f.ids (f.owner_sound x).2

def secondGraph {edges : Edges n m} {marked : Fin n → Bool} {root : Fin n} (f : FirstForest edges marked root) :=
  TruncatedPrim.quotient (graph edges) f.contraction.owner

theorem second_connected {edges : Edges n m} {marked : Fin n → Bool} {root : Fin n}
    (f : FirstForest edges marked root) (connected : Connected (graph edges)) : Connected (secondGraph f) :=
  TruncatedPrim.connected_quotient _ connected _ (fun i => ⟨_,f.contraction.inverse i⟩)

/-- Contract each recovered marked tree, then run the second handled MST
with the same original reference IDs. -/
def second {edges : Edges n m} {marked : Fin n → Bool} {root : Fin n}
    (f : FirstForest edges marked root) (connected : Connected (graph edges)) :=
  HandledPrimMST.four (secondGraph f) (second_connected f connected)

def unionIds {edges : Edges n m} {marked : Fin n → Bool} {root : Fin n}
    (f : FirstForest edges marked root) (connected : Connected (graph edges)) : List (Fin m) :=
  (second f connected).kept++f.ids

theorem union_spans {edges : Edges n m} {marked : Fin n → Bool} {root : Fin n}
    (f : FirstForest edges marked root) (connected : Connected (graph edges)) (x y : Fin n) :
    Walk (graph edges) (unionIds f connected) x y := by
  let c := f.contraction
  let new := (second f connected).kept
  have middle := HandledPrimMST.spanning (secondGraph f) (second_connected f connected) (c.owner x) (c.owner y)
  have armX := TruncatedPrim.widen (List.subset_append_right new f.ids) (c.path x)
  have armY := TruncatedPrim.widen (List.subset_append_right new f.ids) (c.path y)
  exact (armX.append (TruncatedPrim.lift_walk _ c middle)).append (reverse_path edges (unionIds f connected) armY)

theorem union_cuts {edges : Edges n m} {marked : Fin n → Bool} {root : Fin n}
    (f : FirstForest edges marked root) (connected : Connected (graph edges)) (i : Fin m)
    (kept : i ∈ unionIds f connected) : TruncatedPrim.CutWitness (graph edges) i := by
  rcases List.mem_append.mp kept with new | old
  · exact TruncatedPrim.lift_cut _ f.contraction.owner ((second f connected).witnessed i new)
  · exact f.cuts i old

/-- The actual union of both passes is exactly the fixed Kruskal MST of
the reference graph, interpreted as a set of original reference IDs. -/
theorem union_fixed {edges : Edges n m} {marked : Fin n → Bool} {root : Fin n}
    (f : FirstForest edges marked root) (connected : Connected (graph edges)) (i : Fin m) :
    i∈unionIds f connected ↔ (graph edges).edge i∈Kruskal.forest (TruncatedPrim.input (graph edges)) := by
  apply ForestCuts.fixed (graph edges) (unionIds f connected) _ (fun _ => union_spans f connected _ _) i
  intro j member
  obtain ⟨S,d,rfl,crossing,least⟩ := union_cuts f connected j member
  exact TruncatedPrim.safe_minimum _ S d crossing least

/-- Every reference edge has a replacement through the actual two-stage
union at threshold equal to that edge's tagged key. -/
theorem union_bottleneck {edges : Edges n m} {marked : Fin n → Bool} {root : Fin n}
    (f : FirstForest edges marked root) (connected : Connected (graph edges)) (i : Fin m) :
    MSTCutReplacement.Reach (graph edges)
      ((unionIds f connected).toFinset.filter (fun j => ((graph edges).edge j).cost≤((graph edges).edge i).cost))
      ((graph edges).edge i).x ((graph edges).edge i).y := by
  apply MSTCutReplacement.replacement
  · intro j h
    exact union_cuts f connected j (List.mem_toFinset.mp h)
  · exact (union_spans f connected _ _).mono (fun ⟨d,h,a,b⟩ => ⟨d,List.mem_toFinset.mpr h,a,b⟩)

theorem union_numerical {edges : Edges n m} {marked : Fin n → Bool} {root : Fin n}
    (f : FirstForest edges marked root) (connected : Connected (graph edges)) (i : Fin m) :
    MSTCutReplacement.Reach (graph edges)
      ((unionIds f connected).toFinset.filter (fun j => (edges.get j).weight≤(edges.get i).weight))
      (edges.get i).left (edges.get i).right := by
  apply (union_bottleneck f connected i).mono
  rintro x y ⟨d,admissible,src,dst⟩
  obtain ⟨kept,key⟩ := Finset.mem_filter.mp admissible
  change toLex ((edges.get d.1).weight,d.1) ≤ toLex ((edges.get i).weight,i) at key
  have price : (edges.get d.1).weight≤(edges.get i).weight := by
    rcases Prod.Lex.toLex_le_toLex.mp key with lt | ⟨eq,_⟩
    · exact lt.le
    · exact eq.le
  exact ⟨d,Finset.mem_filter.mpr ⟨kept,price⟩,src,dst⟩

/-- The cheapest representative also transfers the two-stage bottleneck
bound back to each full original reference row. -/
theorem full_reference_bottleneck (edges : Edges n m) {marked : Fin n → Bool} {root : Fin n}
    (f : FirstForest (HostReferencePairs.reduce edges) marked root)
    (connected : Connected (graph (HostReferencePairs.reduce edges))) (i : Fin m) :
    let reduced := HostReferencePairs.reduce edges
    MSTCutReplacement.Reach (graph reduced)
      ((unionIds f connected).toFinset.filter (fun j => (reduced.get j).weight≤(edges.get i).weight))
      (edges.get i).left (edges.get i).right := by
  let reduced := HostReferencePairs.reduce edges
  let live := (unionIds f connected).toFinset.filter (fun j => (reduced.get j).weight≤(edges.get i).weight)
  obtain ⟨j,ends,low⟩ := HostReferencePairs.reduced_ends edges i
  have route : MSTCutReplacement.Reach (graph reduced) live (reduced.get j).left (reduced.get j).right := by
    apply (union_numerical f connected j).mono
    rintro x y ⟨d,bounded,src,dst⟩
    obtain ⟨present,price⟩ := Finset.mem_filter.mp bounded
    exact ⟨d,Finset.mem_filter.mpr ⟨present,price.trans low⟩,src,dst⟩
  rcases ends with ⟨left,right⟩ | ⟨left,right⟩
  · exact left ▸ right ▸ route
  · have back := Kruskal.reverse_path (r := MSTCutReplacement.Arc (graph reduced) live) ?_ route
    · exact left ▸ right ▸ back
    · rintro x y ⟨⟨id,dir⟩,retained,rfl,rfl⟩
      refine ⟨(id,!dir),retained,?_,?_⟩ <;> cases dir <;> rfl

/-- Paths between vertices with the same recovered owner can be replaced
using only first-stage IDs. -/
theorem first_bottleneck {edges : Edges n m} {marked : Fin n → Bool} {root : Fin n}
    (f : FirstForest edges marked root) (i : Fin m) (same : f.owner ((graph edges).edge i).x=f.owner ((graph edges).edge i).y) :
    MSTCutReplacement.Reach (graph edges)
      (f.ids.toFinset.filter (fun j => ((graph edges).edge j).cost≤((graph edges).edge i).cost))
      ((graph edges).edge i).x ((graph edges).edge i).y := by
  have coming := reverse_path edges f.ids (f.owner_sound ((graph edges).edge i).x).2
  have toward := (f.owner_sound ((graph edges).edge i).y).2
  rw [same] at coming
  have path := coming.append toward
  apply MSTCutReplacement.replacement
  · intro j kept
    exact f.cuts j (List.mem_toFinset.mp kept)
  · exact path.mono (fun ⟨d,h,a,b⟩ => ⟨d,List.mem_toFinset.mpr h,a,b⟩)

structure Result (edges : Edges n m) (marked : Fin n → Bool) (root : Fin n) where
  first : FirstForest edges marked root
  second : HandledPrimMST.State (secondGraph first)

def Result.ids {edges : Edges n m} {marked : Fin n → Bool} {root : Fin n} (out : Result edges marked root) : List (Fin m) :=
  out.second.kept++out.first.ids

section Geometry
variable {k : Nat} {s : Fin n} {es : OriginalMarks.Original n m} {p : OriginalMarks.Prepared es s k}

def oldMarks {g : HardeningPipeline.Geometry es p} (out : HostReference.Reference g)
    (h : HostReference.Vertex out.index) : Bool := OriginalMarks.selected p (HostReference.site out.index h)

def oldSource {g : HardeningPipeline.Geometry es p} (out : HostReference.Reference g)
    (included : ∀ x, OriginalMarks.selected p x=true → g.stage.hard.get x=true) : HostReference.Vertex out.index :=
  HostReference.address out.index s (included s p.pick.source)

theorem source_marked {g : HardeningPipeline.Geometry es p} (out : HostReference.Reference g)
    (included : ∀ x, OriginalMarks.selected p x=true → g.stage.hard.get x=true) :
    oldMarks out (oldSource out included)=true := by
  simp only [oldMarks,oldSource,HostReference.site_address]
  exact p.pick.source

/-- Both handled MST runs on the actual reduced reference built from the
input's real old marks and role operations. The underlying full reference
row provenance stays available through `HostReferencePairs.representativeIds`. -/
def compileReference (g : HardeningPipeline.Geometry es p) (factor : ℝ≥0) (positive : ∀ i, 0<(es i).cost)
    (included : ∀ x, OriginalMarks.selected p x=true → g.stage.hard.get x=true)
    (originalConnected : Connected (TruncatedPrim.tagged es)) :=
  let out := HostReference.compile g factor included
  let edges := HostReferencePairs.reduce out.edges
  let marked := oldMarks out
  let root := oldSource out included
  let conn : Connected (graph edges) := HostReferencePairs.reference_connected g factor positive included originalConnected
  let rooted := buildFirst edges marked root (source_marked out included) conn
  (⟨rooted,second rooted conn⟩ : Result edges marked root)

def fromGeometry (p : OriginalMarks.Prepared es s k) (positive : ∀ i, 0<(es i).cost) (hk : 0<k)
    (d : Nat) (hd : 0<d) (G A multiplier : ℝ≥0) (scale : ℝ≥0 → ℝ≥0) (factor : ℝ≥0)
    (originalConnected : Connected (TruncatedPrim.tagged es)) :=
  let g := HardeningPipeline.geometry p positive hk d hd G A multiplier scale
  compileReference g factor positive
    (fun x mark => HostReference.geometry_old_hard p positive hk d hd G A multiplier scale x mark) originalConnected

end Geometry
end UndirectedSSSP.ReferenceMarkedForest
