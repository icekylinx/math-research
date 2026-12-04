import NativeDiscoveryOccurrences

/-! Materialize the finite-body searches at real catalog addresses.
An occupied body enters at its first registered child. Empty slots
and the external bucket do not run a physical sweep. -/
noncomputable section
set_option quotPrecheck false
namespace UndirectedSSSP.NativeDiscoveryTables
open scoped NNReal BigOperators
open NativeMergeHierarchy (Link)
open NativeRosterDirectory (Parent)
open NativeDiscoveryDirectory (Cache)
open NativeGroupProjection (address)
open NativeGroupKeys (Member)
variable {n v w b : Nat} {I D : Type*} [LinearOrder D]
variable (rs : List (Link n I (Fin b))) (embed : Fin v→Fin n) (height : Fin (b+1)→D)
  (planning : Vector (ShadowCompiler.Row (Fin v) D) w) (price : Fin w→ℝ≥0) (fee : Link n I Nat→ℝ≥0)
variable (cache : Cache rs embed height planning price fee)
local notation "idx" => cache.ready.idx
local notation "cat" => NativeCatalogBoundaries.catalog rs
local notation "pre" => (NativePhysicalPreorder.run (NativeIntegerRouting.state rs)).sites
local notation "exec" => NativeDiscoveryDirectory.run rs embed height planning price fee cache

def origin (fallback : Fin n) (p : Parent rs) :=
  if fits : 0<((idx).data.get p).size then cache.label ⟨p,⟨0,fits⟩⟩ else fallback

structure Cell (n : Nat) where
  marks : List (Nat × Fin n × ℝ≥0)
  last : ℝ≥0
  ops : Nat

def atParent (p : Parent rs) : Option (Cell n) :=
  if p.val=(cat).slots then none else
    if fits : 0<((idx).data.get p).size then
      let start := cache.label ⟨p,⟨0,fits⟩⟩
      let out := exec p start
      some ⟨out.marks.map (fun q => (q.1.val,q.2)),out.clock,out.ops+out.marks.length⟩
    else none

def table := Vector.ofFn (atParent rs embed height planning price fee cache)

theorem written (p : Parent rs) (finite : p.val≠(cat).slots) (fits : 0<((idx).data.get p).size) :
    (table rs embed height planning price fee cache).get p=
      let out := exec p (cache.label ⟨p,⟨0,fits⟩⟩)
      some ⟨out.marks.map (fun q => (q.1.val,q.2)),out.clock,out.ops+out.marks.length⟩ := by
  rw [table,show (Vector.ofFn _).get p=_ from Vector.getElem_ofFn p.isLt]
  simp [atParent,finite,fits]

def work := let cells := table rs embed height planning price fee cache
  (cells.toList.map (fun x => 1+x.elim 0 Cell.ops)).sum

theorem local_count (full : (pre).Perm (List.finRange n)) (p : Parent rs) (x : Fin n) :
    (exec p x).marks.length=((idx).data.get p).size := by
  let seeds := NativeDiscoveryDirectory.roots rs embed height planning price fee cache p
  let rows := NativeDiscoveryDirectory.outgoing rs embed height planning price fee cache p
  have size := NativeDiscoveryVolume.seed_count rs embed height planning price fee cache full p
  change seeds.length=((idx).data.get p).size at size
  have all (i) : i∈seeds.map NativePricedDiscovery.Arc.target := by
    rw [show seeds.map NativePricedDiscovery.Arc.target=_ from NativeDiscoveryDirectory.seeds rs embed height planning price fee cache p,
      cache.ready.located,NativeRootDispatch.read_at]
    exact List.mem_flatMap.mpr ⟨_,full.mem_iff.mpr (List.mem_finRange _),List.mem_filter.mpr ⟨List.mem_finRange i,decide_eq_true rfl⟩⟩
  have t := NativeDiscoveryOrder.recorded rows cache.dist x seeds (by omega)
  have perm := (List.perm_ext_iff_of_nodup (NativeFinishSearch.unique t) (List.nodup_finRange _)).mpr
    (fun i => ⟨fun _ => List.mem_finRange _,fun _ => (t.post_mem i).mpr ⟨t.tasks (all i),by simp [NativeSCCDFS.Seen]⟩⟩)
  change (NativePricedDiscovery.run rows cache.dist x seeds).marks.length=_
  simpa only [List.length_map,List.length_finRange] using perm.length_eq

theorem measured (full : (pre).Perm (List.finRange n)) (fallback : Fin n) :
    work rs embed height planning price fee cache≤
      6*cache.ready.data.arcs.length+13*(cat).entries.length+3*((cat).slots+1) := by
  let T := table rs embed height planning price fee cache
  let x := origin rs embed height planning price fee cache fallback
  let charge := fun q : Option (Cell n) => 1+q.elim 0 Cell.ops
  have one (p) : charge (T.get p)≤1+(exec p (x p)).ops+((idx).data.get p).size := by
    change charge ((Vector.ofFn _).get p)≤_
    rw [show (Vector.ofFn _).get p=atParent rs embed height planning price fee cache p from Vector.getElem_ofFn p.isLt]
    unfold atParent
    split
    · exact (Nat.le_add_right ..).trans (Nat.le_add_right ..)
    · split
      next yes =>
        simp only [x,origin,dite_eq_left yes,charge,Option.elim_some]
        rw [local_count rs embed height planning price fee cache full]
        omega
      next => exact (Nat.le_add_right ..).trans (Nat.le_add_right ..)
  have bill : work rs embed height planning price fee cache=∑p,charge (T.get p) := by
    have list : (List.finRange ((cat).slots+1)).map T.get=T.toList := by
      apply List.ext_getElem
      · simp
      · intro i hi hj
        simp only [List.getElem_map,List.getElem_finRange,Vector.getElem_toList]
        rfl
    change (T.toList.map charge).sum=_
    rw [←list,List.map_map,←List.sum_toFinset _ (List.nodup_finRange _),List.toFinset_finRange]
    rfl
  have all := Finset.sum_le_sum (s:=Finset.univ) (fun p _ => one p)
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_one] at all
  rw [bill]
  have dfs := NativeDiscoveryVolume.work rs embed height planning price fee cache full x
  exact all.trans ((add_le_add (add_le_add (le_refl ((cat).slots+1)) dfs) (idx).cells.le).trans_eq (by ring))

end UndirectedSSSP.NativeDiscoveryTables
