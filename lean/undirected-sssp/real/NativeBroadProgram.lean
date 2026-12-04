import NativeBroadQueries
import NativeRootRanks

/-! One labelled traversal from each component minimum selects a spanning
forest of physical wide-near links. Only selected parent links incur a
numerical translation. The final array stores every short tree's global
origin rank. -/
noncomputable section
namespace UndirectedSSSP.NativeBroadProgram
open scoped NNReal BigOperators
open ExecutableFrontend (InputEdges SourceMask)
open NativeBroadSites (Class packed)
open NativeBroadRows (Row)
open NativeBroadTables (input block ideal)
open NativeBroadQueries (Label rows ask)
open NativeParentRanks (Task)
variable {n m h : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s} (q : mask.Quotient)
variable (bank : Vector (Row q.addresses.size) h)
set_option quotPrecheck false
local notation "N" => q.addresses.size
local notation "P" => (packed q).size
local notation "G" => input q bank
local notation "J" => 2*NativeRoundedWide.exponent N

def seeds : List (Task P (Label h)) :=
  NativeRootRanks.seeds (NativeClassSpans.roots (G))

def trace := NativeParentRanks.run (rows q bank).get (ask q bank) (P+2*h) (Vector.replicate P false) (seeds q bank)
def records := (trace q bank).entries.map Prod.fst

def forest := NativeParentRanks.selected (trace q bank).entries
def offsets := NativeParentRanks.scatter (trace q bank).entries

private theorem clean (x : Class q) : (Vector.replicate P false).get x=false ↔ x∈(Finset.univ : Finset (Class q)) := by
  rw [show (Vector.replicate P false).get x=false from Vector.getElem_replicate _]; simp

private theorem enough : TightTreeRecovery.pendingWork (rows q bank).get Finset.univ ((seeds q bank).map Task.record)≤P+2*h := by
  simp only [TightTreeRecovery.pendingWork,List.length_map,seeds,NativeRootRanks.seeds,List.length_ofFn,NativeBroadQueries.row_mass]
  exact Nat.add_le_add (NativeClassSpans.blocks_le (G)) (Nat.mul_le_mul_left 2 (NativeBroadRows.visit_count q bank).1)

theorem projection : records q bank=Discovery.run (rows q bank).get Finset.univ ((seeds q bank).map Task.record) := by
  apply (NativeParentRanks.project (rows q bank).get (ask q bank) (P+2*h) (Vector.replicate P false) (seeds q bank)).1.trans
  exact (TightTreeRecovery.runFor_spec _ _ _ _ _ (clean q) (enough q bank)).1

theorem complete (x : Class q) : x∈Discovery.sites (records q bank) := by
  rw [projection]
  let adj := (rows q bank).get
  let todo := (seeds q bank).map Task.record
  let seen := fun u => u∈Discovery.sites (Discovery.run adj Finset.univ todo)
  have started (c : NativeClassSpans.Block (G)) : seen ((NativeClassSpans.roots (G)).get c) := by
    let t : Task P (Label h) := ⟨⟨(NativeClassSpans.roots (G)).get c,none,0⟩,0⟩
    have placed : t∈seeds q bank := List.mem_ofFn.mpr ⟨c,rfl⟩
    exact Discovery.pending adj Finset.univ todo t.record (List.mem_map_of_mem placed) (Finset.mem_univ _)
  have travels {u v : Class q} (path : Bottleneck.Path (NativeRadialEnvelope.Directed (NativeBroadRows.links q bank)) u v) (arrived : seen u) : seen v := by
    induction path with
    | nil => exact arrived
    | @cons u v w e _ ih =>
      obtain ⟨r,placed,atU⟩ := List.mem_map.mp arrived
      obtain ⟨name,used⟩ := (NativeBroadTables.directed q bank u v).mp e
      apply ih (Discovery.closed adj Finset.univ todo r placed v name _ (Finset.mem_univ _))
      rw [atU]; exact (NativeBroadQueries.row q bank u v name).mpr used
  exact travels ((NativeBroadRows.same q bank _ _).mp (NativeClassSpans.minimum (G) (block q bank x)).1) (started _)

theorem once : (Discovery.sites (records q bank)).Nodup := projection q bank ▸ Discovery.unique _ _ _

theorem entries : (trace q bank).entries.length=P := by
  let ls := Discovery.sites (records q bank)
  have one : ls⊆List.finRange P := fun ⦃x⦄ _ => FiniteMetric.member_range x
  have all : List.finRange P⊆ls := fun ⦃x⦄ _ => complete q bank x
  have same := le_antisymm (List.subperm_of_subset (once q bank) one).length_le
    (List.subperm_of_subset (List.nodup_finRange P) all).length_le
  simpa only [ls,Discovery.sites,records,List.length_map,List.length_finRange] using same

set_option maxHeartbeats 3200000 in
private theorem root_zero (c : NativeClassSpans.Block (G)) : NativeOctaveBounds.index (G) ((NativeClassSpans.roots (G)).get c)=0 :=
  NativeOctaveBounds.root (q:=input q bank) (c:=c) (positive:=NativeBroadTables.positive q bank)

set_option maxHeartbeats 2400000 in
private theorem seed_valid (u : Task P (Label h)) (queued : u∈seeds q bank) :
    NativeParentRanks.Good (rows q bank).get (NativeOctaveBounds.index (G)) u :=
  NativeRootRanks.valid (NativeClassSpans.roots (G)) (rows q bank).get (NativeOctaveBounds.index (G))
    (root_zero q bank) u queued

theorem values (r : Discovery.Record (Class q) (Label h) × Nat) (inside : r∈(trace q bank).entries) : r.2=ideal q bank r.1.site :=
  NativeParentRanks.sound (rows q bank).get (ask q bank) (ideal q bank) (NativeBroadQueries.exact q bank)
    (P+2*h) (Vector.replicate P false) (seeds q bank) (seed_valid q bank) r inside

theorem offset (a : Class q) : (offsets q bank).get a=ideal q bank a := by
  apply NativeParentRanks.at_site _ (values q bank)
  obtain ⟨r,mem,site⟩ := List.mem_map.mp (complete q bank a)
  obtain ⟨p,present,rfl⟩ := List.mem_map.mp mem
  exact ⟨p,present,site⟩

theorem links : (forest q bank).length≤P-1 := by
  have h := NativeParentRanks.links_le (rows q bank).get (ask q bank) (P+2*h) (seeds q bank) (by
    intro u mem; obtain ⟨a,rfl⟩ := List.mem_ofFn.mp mem; rfl)
  change (forest q bank).length≤(trace q bank).entries.length-1 at h
  rwa [entries] at h

theorem work : (trace q bank).pops≤P+2*h ∧ (trace q bank).scans≤2*h ∧ (trace q bank).comparisons≤2*(J)*(forest q bank).length := by
  have p := NativeParentRanks.project (rows q bank).get (ask q bank) (P+2*h) (Vector.replicate P false) (seeds q bank)
  have scans := (TightTreeRecovery.scans_le _ _ _ _ _ (clean q) (enough q bank)).trans
    ((NativeBroadQueries.row_mass q bank).le.trans (Nat.mul_le_mul_left 2 (NativeBroadRows.visit_count q bank).1))
  exact ⟨p.2.1.le.trans (TightTreeRecovery.pops_le ..),p.2.2.le.trans scans,
    NativeParentRanks.comparisons _ _ _ (NativeBroadQueries.comparisons q bank) _ _ _⟩

end UndirectedSSSP.NativeBroadProgram
