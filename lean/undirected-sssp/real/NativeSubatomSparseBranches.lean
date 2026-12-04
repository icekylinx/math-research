import NativeSubatomSparseDivergence

/-! Restrict the physical and ordinal forest invariants to a positive
child. Both boundaries of the child can be used interchangeably on a
true occurrence and its compact zero-component name. -/
noncomputable section
namespace UndirectedSSSP.NativeSubatomSparseBranches
open scoped NNReal
open OriginalSSSP (Edges)
open TruncatedPrim (Connected)
open NativeMergeHierarchy (Tree)
open NativeSubatomIsolatedReplay (priced)
open NativeSubatomOrdinalBands (record stamp)
open NativeSubatomSparseDivergence (combined)
open NativeSubatomPhysicalForest (Branch Row Slot)
open NativeSubatomMergeEdges (Point)
variable {n m : Nat} (es : Edges n m) (conn : Connected (OriginalLocal.tagged es)) (s : Fin n) (j : Nat)
set_option quotPrecheck false
local notation "base" => NativeSubatomPhysicalForest.forest es conn s j
local notation "E" => NativeSubatomPhysicalForest.rows es conn s j
local notation "H" => NativeSubatomPricedForest.fee es conn s j
local notation "P" => NativeSubatomSparseInput.price es conn s j
local notation "K" => NativeSubatomZeroNames.cell es conn s j
local notation "L" => NativeSubatomPositiveProjection.length es conn s j
local notation "stage" => combined K P L
local notation "T" => Branch es conn s j
local notation "R" => Row es conn s j
local notation "S" => Slot es conn s j

structure Facts (p : Option S) (t : T) : Prop where
  joined : t.Joined
  ordinal : t.Ordered
  ordered : (priced H t).Ordered
  input : t.links⊆E
  unique : (stage p t).leaves.Nodup
  ranked : (stage p t).Ordered

theorem actual (t : T) (mem : t∈base) : Facts es conn s j none t := by
  have prep := mem
  change t∈NativeMergeHierarchy.forest (NativeMergeCost.build _).1 at prep
  rw [NativeMergeCost.exact] at prep
  have src := NativeSubatomPhysicalForest.ordered es conn s j
  have member : stage none t∈NativeSubatomSparseInput.forest es conn s j :=
    NativeSubatomSparseDivergence.forest es conn s j ▸ List.mem_map.mpr ⟨t,mem,rfl⟩
  have clean := (NativeSubatomSparseInput.names es conn s j).nodup_iff.mpr (List.nodup_finRange _)
  exact ⟨NativeSubatomPhysicalForest.joined es conn s j t mem,NativeMergeHierarchy.forest_ordered _ src prep,
    NativeSubatomPricedForest.ordered es conn s j t mem,fun _ occurs => NativeMergeHierarchy.forest_link src prep occurs,
    (List.nodup_flatMap.mp clean).1 _ member,NativeSubatomSparseInput.ordered es conn s j _ member⟩

theorem free {e : R} (mem : e∈E) (cheap : H e=0) : K e.tail=K e.head := by
  have atE := NativeSubatomPricedForest.registered es conn s j e mem
  rw [NativeSubatomPricedForest.actual] at atE
  rw [atE.1,atE.2.1]
  exact NativeSubatomZeroNames.pair es conn s j e.id cheap

theorem children (p : Option S) (l r : T) (e : R) (positive : 0<H e) :
    stage p (.join l e r)=.join (stage (some (stamp P p e.id)) l) ⟨K e.tail,K e.head,e.id,stamp P p e.id⟩ (stage (some (stamp P p e.id)) r) := by
  unfold combined
  change 0<P e.id at positive
  rw [NativeSubatomPositiveProjection.metric,dite_eq_left positive]
  rfl

theorem inheritFacts (p : Option S) (l r : T) (e : R) (f : Facts es conn s j p (.join l e r)) (pos : 0<H e) :
    Facts es conn s j (some (stamp P p e.id)) l ∧ Facts es conn s j (some (stamp P p e.id)) r := by
  have one := f.unique
  have ranked := f.ranked
  rw [children es conn s j p l r e pos] at one ranked
  obtain ⟨ul,ur,_⟩ := List.nodup_append.mp one
  exact ⟨⟨f.joined.2.2.1,f.ordinal.1,f.ordered.1,fun _ h => f.input (List.mem_cons_of_mem _ (List.mem_append_left _ h)),ul,ranked.1⟩,
    ⟨f.joined.2.2.2,f.ordinal.2.1,f.ordered.2.1,fun _ h => f.input (List.mem_cons_of_mem _ (List.mem_append_right _ h)),ur,ranked.2.1⟩⟩

theorem original (p : Option S) (l r : T) (e : R) (f : Facts es conn s j p (.join l e r)) (pos : 0<H e)
    (x : Point n) (mem : x∈(Tree.join l e r).leaves) :
    (K x∈(stage (some (stamp P p e.id)) l).leaves ↔ x∈l.leaves) ∧ (K x∈(stage (some (stamp P p e.id)) r).leaves ↔ x∈r.leaves) := by
  obtain ⟨lf,rf⟩ := inheritFacts es conn s j p l r e f pos
  have lc := NativeSubatomSparseDivergence.covers K P L (some (stamp P p e.id)) l lf.joined lf.ordered (fun _ h => free es conn s j (lf.input h)) x
  have rc := NativeSubatomSparseDivergence.covers K P L (some (stamp P p e.id)) r rf.joined rf.ordered (fun _ h => free es conn s j (rf.input h)) x
  have unique := f.unique
  rw [children es conn s j p l r e pos] at unique
  have apart := (List.nodup_append.mp unique).2.2
  exact ⟨⟨fun h => (List.mem_append.mp mem).resolve_right (fun z => apart _ h _ (rc z) rfl),lc⟩,
    ⟨fun h => (List.mem_append.mp mem).resolve_left (fun z => apart _ (lc z) _ h rfl),rc⟩⟩

theorem prior (p : Option S) (l r : T) (e : R) (f : Facts es conn s j p (.join l e r)) (a : R) (mem : a∈l.links++r.links) : H a≤H e := by
  apply f.ordered.2.2 ⟨a.tail,a.head,a.id,H a⟩
  rw [NativeSubatomIsolatedReplay.links,NativeSubatomIsolatedReplay.links,←List.map_append]
  exact List.mem_map.mpr ⟨a,mem,rfl⟩

end UndirectedSSSP.NativeSubatomSparseBranches
