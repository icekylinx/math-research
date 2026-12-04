import NativeNeighborQuery
import NativeShellTraversal

/-! The attained root of each near component seeds a single shared DFS.
It writes every original vertex once. The counters include discarded
frontier tasks and every row inspected by the successful discoveries. -/
noncomputable section
namespace UndirectedSSSP.NativeShellDiscovery

open scoped NNReal BigOperators
open NativeNearComponents NativeNearTables
open NativeShellTraversal (Task Rows Result)
open NativeRadialEnvelope (Directed)
open Bottleneck (Path)
variable {n m : Nat} (q : Input n m)

def roots :=
  let cc := parts q
  let groups := BusinessIndex.bucketed (fun x => some (cc.2.owner.get x)) (List.finRange n)
  Vector.ofFn (fun a : Fin cc.1 =>
    (Geometry.cheapest (fun _ => true) (r q) (groups.get a)).getD (cc.2.roots.get a))

theorem root_read (a : Block q) : (roots q).get a=minimum q a := Vector.getElem_ofFn a.isLt

def seeds : List (Task n) :=
  let rs := roots q
  List.ofFn (fun a : Block q => ⟨⟨rs.get a,none,0⟩,none⟩)

def adjacentRows : Vector (List (Fin n × Unit)) n :=
  (RadialCondensation.outgoing (links q)).map (List.map (fun x => (x,())))

theorem row (x y : Fin n) : (y,())∈(adjacentRows q).get x ↔ Directed (links q) x y := by
  change (y,())∈((RadialCondensation.outgoing (links q)).map (List.map (fun x => (x,())))).get x ↔ _
  rw [show ((RadialCondensation.outgoing (links q)).map (List.map (fun x => (x,())))).get x =
      ((RadialCondensation.outgoing (links q)).get x).map (fun u => (u,())) from Vector.getElem_map _ x.isLt]
  simpa using RadialCondensation.outgoing_iff (links q) x y

theorem row_mass : (∑ x : Fin n,((adjacentRows q).get x).length)=(links q).length := by
  have lengths (x : Fin n) : ((adjacentRows q).get x).length=((RadialCondensation.outgoing (links q)).get x).length := by
    have eq : (adjacentRows q).get x=((RadialCondensation.outgoing (links q)).get x).map (fun u => (u,())) := Vector.getElem_map _ x.isLt
    rw [eq,List.length_map]
  simp_rw [lengths]
  exact (NativeRadialEnvelope.reverseRows_mass _).trans (List.length_map _)

def trace := NativeShellTraversal.run (adjacentRows q).get (NativeNeighborQuery.query q) (n+2*m)
  (Vector.replicate n false) (seeds q)

def records := (trace q).entries.map Prod.fst

private theorem zero_agrees (x : Fin n) : (Vector.replicate n false).get x=false ↔ x∈(Finset.univ : Finset (Fin n)) := by
  rw [show (Vector.replicate n false).get x=false from Vector.getElem_replicate _]
  simp

theorem count_le : (parts q).1≤n := by
  have injective : Function.Injective (minimum q) := by
    intro a b same
    exact (minimum_spec q a).1.symm.trans ((congrArg (block q) same).trans (minimum_spec q b).1)
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective _ injective

private theorem enough : TightTreeRecovery.pendingWork (adjacentRows q).get Finset.univ ((seeds q).map Task.record)≤n+2*m := by
  simp only [TightTreeRecovery.pendingWork,List.length_map,seeds,List.length_ofFn,row_mass]
  exact Nat.add_le_add (count_le q) (link_count q)

theorem projection : records q=Discovery.run (adjacentRows q).get Finset.univ ((seeds q).map Task.record) := by
  apply (NativeShellTraversal.project (adjacentRows q).get (NativeNeighborQuery.query q) (n+2*m) (Vector.replicate n false) (seeds q)).1.trans
  exact (TightTreeRecovery.runFor_spec _ _ _ _ _ zero_agrees (enough q)).1

theorem complete (x : Fin n) : x∈Discovery.sites (records q) := by
  rw [projection]
  let adj := (adjacentRows q).get
  let todo := (seeds q).map Task.record
  let output := Discovery.run adj Finset.univ todo
  let Has := fun u => u∈Discovery.sites output
  have root_mem (a : Block q) : Has (minimum q a) := by
    let t : Task n := ⟨⟨(roots q).get a,none,0⟩,none⟩
    have seed : t∈seeds q := List.mem_ofFn.mpr ⟨a,rfl⟩
    have found := Discovery.pending adj Finset.univ todo t.record (List.mem_map_of_mem seed) (Finset.mem_univ _)
    simpa only [t,root_read] using found
  have travels {u v : Fin n} (p : Path (Directed (links q)) u v) (start : Has u) : Has v := by
    induction p with
    | nil => exact start
    | @cons u v z e _ ih =>
      obtain ⟨r,reg,site⟩ := List.mem_map.mp start
      apply ih
      apply Discovery.closed adj Finset.univ todo r reg v () _ (Finset.mem_univ _)
      rw [site]
      exact (row q u v).mpr e
  exact travels ((same q _ _).mp (minimum_spec q (block q x)).1) (root_mem _)

theorem values (hp : 0<q.exponent) (x) (h : x∈(trace q).entries) : x.2=ideal q hp x.1.site := by
  apply NativeShellTraversal.sound (adjacentRows q).get (NativeNeighborQuery.query q) (ideal q hp)
    (fun u v e => NativeNeighborQuery.exact q hp ((row q u v).mp e)) _ _ _ _ x h
  intro u hu
  obtain ⟨a,rfl⟩ := List.mem_ofFn.mp hu
  change ideal q hp ((roots q).get a)=0
  rw [root_read,root]

theorem once : (Discovery.sites (records q)).Nodup := projection q ▸ Discovery.unique _ _ _

theorem entries_length : (trace q).entries.length=n := by
  let f := Discovery.sites (records q)
  have first : f⊆List.finRange n := fun ⦃x⦄ _ => FiniteMetric.member_range x
  have second : List.finRange n⊆f := fun ⦃x⦄ _ => complete q x
  have eq := le_antisymm (List.subperm_of_subset (once q) first).length_le
    (List.subperm_of_subset (List.nodup_finRange n) second).length_le
  simpa [f,Discovery.sites,records] using eq

theorem work : (trace q).pops≤n+2*m ∧ (trace q).scans≤2*m ∧ (trace q).comparisons≤3*n := by
  have proj := NativeShellTraversal.project (adjacentRows q).get (NativeNeighborQuery.query q) (n+2*m) (Vector.replicate n false) (seeds q)
  have scans := (TightTreeRecovery.scans_le _ _ _ _ _ zero_agrees (enough q)).trans ((row_mass q).le.trans (link_count q))
  have numerical := NativeShellTraversal.comparison_count (adjacentRows q).get (NativeNeighborQuery.query q)
    (fun x j => NativeNeighborQuery.comparisons _ _ _) (n+2*m) (Vector.replicate n false) (seeds q)
  change (trace q).comparisons≤3*(trace q).entries.length at numerical
  rw [entries_length] at numerical
  exact ⟨proj.2.1.le.trans (TightTreeRecovery.pops_le ..),proj.2.2.le.trans scans,numerical⟩

def scatter (ls : List (Discovery.Record (Fin n) Unit × Nat)) :=
  ls.foldr (fun p t => t.set p.1.site.val p.2 p.1.site.isLt) (Vector.replicate n 0)

private theorem scatter_read {ls : List (Discovery.Record (Fin n) Unit × Nat)} (level : Fin n → Nat)
    (valid : ∀ p∈ls,p.2=level p.1.site) {x : Fin n} (has : ∃p∈ls,p.1.site=x) : (scatter ls).get x=level x := by
  induction ls with
  | nil => simp at has
  | cons p ps ih =>
    by_cases eq : p.1.site=x
    · subst x
      exact (Vector.getElem_set_self _).trans (valid p List.mem_cons_self)
    · have skip : (scatter (p::ps)).get x=(scatter ps).get x := Vector.getElem_set_ne p.1.site.isLt x.isLt (fun h => eq (Fin.ext h))
      apply skip.trans (ih (fun v hv => valid v (List.mem_cons_of_mem _ hv)) _)
      obtain ⟨v,hit,site⟩ := has
      exact ⟨v,(List.mem_cons.mp hit).resolve_left (fun h => eq (h ▸ site)),site⟩

def levels := scatter (trace q).entries

theorem level_read (hp : 0<q.exponent) (x : Fin n) : (levels q).get x=ideal q hp x := by
  apply scatter_read _ (values q hp)
  obtain ⟨r,mem,site⟩ := List.mem_map.mp (complete q x)
  obtain ⟨p,found,rfl⟩ := List.mem_map.mp mem
  exact ⟨p,found,site⟩

end UndirectedSSSP.NativeShellDiscovery
