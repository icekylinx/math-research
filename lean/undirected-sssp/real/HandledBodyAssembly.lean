import HandledBodyDijkstra
import BodyAssembly

/-! A local body solver can choose any actual minimum. The indexed heap
run has the exact body labels even when its ties differ from the scan. -/

noncomputable section

namespace UndirectedSSSP.HandledBodyAssembly

open scoped NNReal
open RawRetirement (MinimumSpec eligible retire)
open BodyAssembly (MinimumTrace SeedWalk)

variable {n : Nat}

theorem pending_eq (s : HandledBodyDijkstra.State n ℝ≥0) (v : Fin n) :
    s.pending v = eligible s.bank BodyAssembly.always v := by
  cases done : s.done.get v <;> cases raw : s.raw.get v <;>
    simp [HandledBodyDijkstra.State.pending,HandledBodyDijkstra.State.bank,eligible,
      BodyAssembly.always,done,raw]

/-- The executed handled solver computes exact minima over original
body walks starting at its actual exterior seeds. -/
theorem local_exact (rows : Fin n → List (Fin n × ℝ≥0)) (seed : Fin n → Option ℝ≥0) :
    (∀ {v d}, (HandledBodyDijkstra.solve rows seed).get v = some d →
      SeedWalk rows seed v d ∧ ∀ {p}, SeedWalk rows seed v p → d ≤ p) ∧
    (∀ v, (HandledBodyDijkstra.solve rows seed).get v = none ↔ ¬ ∃ p, SeedWalk rows seed v p) := by
  let sites := List.finRange n
  let s := HandledBodyDijkstra.seeded seed
  let out := HandledBodyDijkstra.run rows n s
  have base : MinimumTrace rows seed sites s.bank := by
    rw [HandledBodyDijkstra.seeded_bank]
    exact .start
  have step (state : HandledBodyDijkstra.State n ℝ≥0) (v : Fin n) (d : ℝ≥0)
      (prior : MinimumTrace rows seed sites state.bank)
      (least : MinimumSpec state.pending sites (some (v,d))) :
      MinimumTrace rows seed sites (retire state.bank rows v d) := by
    apply MinimumTrace.step prior
    rw [← show state.pending = eligible state.bank BodyAssembly.always from funext (pending_eq state)]
    exact least
  have trace : MinimumTrace rows seed sites out.bank :=
    HandledBodyDijkstra.run_preserves rows n (MinimumTrace rows seed sites) step
      (HandledBodyDijkstra.seeded_spec seed).1 base
  have drained : MinimumSpec (eligible out.bank BodyAssembly.always) sites none := by
    intro v _
    exact (pending_eq out v).symm.trans (HandledBodyDijkstra.solve_drained rows seed v)
  exact trace.exact (fun {_ _} _ => by simp [sites]) (fun {_ _ _} _ _ => by simp [sites]) drained

theorem local_eq_scan (rows : Fin n → List (Fin n × ℝ≥0)) (seed : Fin n → Option ℝ≥0) (v : Fin n) :
    (HandledBodyDijkstra.solve rows seed).get v = BodyAssembly.solve rows seed (List.finRange n) v := by
  have fast := local_exact rows seed
  have old := BodyAssembly.solve_spec rows seed (List.finRange n) (fun {_ _} _ => by simp)
    (fun {_ _ _} _ _ => by simp)
  cases solved : (HandledBodyDijkstra.solve rows seed).get v with
  | none => exact ((old.2 v).mpr ((fast.2 v).mp solved)).symm
  | some d =>
    have walker := fast.1 solved
    cases ref : BodyAssembly.solve rows seed (List.finRange n) v with
    | none => exact False.elim ((old.2 v).mp ref ⟨d,walker.1⟩)
    | some w =>
      have other := old.1 ref
      exact congrArg some (le_antisymm (walker.2 other.1) (other.2 walker.1))

section Dense

variable {m b : Nat}

private def rankPass (sites : Vector (List (Fin n)) b) (ids : List (Fin b)) (start : Vector Nat n) :
    Vector Nat n := ids.foldl (fun table j => TruncatedPrim.numberRoots table 0 (sites.get j)) start

private theorem rankPass_get (body : Fin n → Option (Fin b)) (ids : List (Fin b))
    (start : Vector Nat n) {j : Fin b} {x : Fin n} (owner : body x = some j) :
    (rankPass (BodyAssembly.bodySites body) ids start).get x =
      if j ∈ ids then ((BodyAssembly.bodySites body).get j).idxOf x else start.get x := by
  induction ids generalizing start with
  | nil => simp [rankPass]
  | cons q qs ih =>
    let sites := BodyAssembly.bodySites body
    let now := TruncatedPrim.numberRoots start 0 (sites.get q)
    change (rankPass sites qs now).get x = _
    rw [ih]
    have current : now.get x = if x ∈ sites.get q then (sites.get q).idxOf x else start.get x := by
      change now[x.val] = if x ∈ sites.get q then (sites.get q).idxOf x else start[x.val]
      simpa only [now,Nat.zero_add] using
        TruncatedPrim.numbered start 0 (sites.get q) (BodyAssembly.bodySites_nodup body q) x
    rw [current]
    by_cases same : j = q
    · subst q
      have inBody := (BodyAssembly.bodySites_mem body j x).mpr owner
      simp [inBody,sites]
    · have outside : x ∉ sites.get q := by
        intro present
        exact same (Option.some.inj (owner.symm.trans ((BodyAssembly.bodySites_mem body q x).mp present)))
      simp [same,outside,List.mem_cons]

/-- The grouped vertex lists and the single direct-address array of local
indices. Soft vertices occupy exactly one of the numbered body lists. -/
structure Packing (body : Fin n → Option (Fin b)) where
  sites : Vector (List (Fin n)) b
  sites_eq : sites = BodyAssembly.bodySites body
  ranks : Vector Nat n
  ranked : ∀ j x, body x = some j → ranks.get x = (sites.get j).idxOf x

def pack (body : Fin n → Option (Fin b)) : Packing body :=
  let sites := BodyAssembly.bodySites body
  ⟨sites,rfl,rankPass sites (List.finRange b) (Vector.replicate n 0),
    fun j x owner => by simpa [sites] using rankPass_get body (List.finRange b) (Vector.replicate n 0) owner⟩

variable {body : Fin n → Option (Fin b)}

def Packing.size (p : Packing body) (j : Fin b) := (p.sites.get j).length

theorem Packing.mem_iff (p : Packing body) (j : Fin b) (x : Fin n) :
    x ∈ p.sites.get j ↔ body x = some j := by
  rw [p.sites_eq]
  exact BodyAssembly.bodySites_mem body j x

theorem Packing.nodup (p : Packing body) (j : Fin b) : (p.sites.get j).Nodup := by
  rw [p.sites_eq]
  exact BodyAssembly.bodySites_nodup body j

theorem bodySites_length_eq_filter (body : Fin n → Option (Fin b)) (j : Fin b) :
    ((BodyAssembly.bodySites body).get j).length =
      ((List.finRange n).filter (fun x => decide (body x = some j))).length := by
  apply List.Perm.length_eq
  apply (List.perm_ext_iff_of_nodup (BodyAssembly.bodySites_nodup body j) ((List.nodup_finRange n).filter _)).mpr
  intro x
  simp [BodyAssembly.bodySites_mem]

def Packing.coord (p : Packing body) (j : Fin b) (x : Fin n) (owner : body x = some j) : Fin (p.size j) :=
  ⟨p.ranks.get x,by
    change p.ranks.get x < (p.sites.get j).length
    rw [p.ranked j x owner]
    exact List.idxOf_lt_length_iff.mpr ((p.mem_iff j x).mpr owner)⟩

def Packing.reverse (p : Packing body) (j : Fin b) : Vector (Fin n) (p.size j) :=
  ⟨(p.sites.get j).toArray,by simp [Packing.size]⟩

def Packing.vertex (p : Packing body) (j : Fin b) (localSite : Fin (p.size j)) : Fin n :=
  (p.reverse j).get localSite

theorem Packing.vertex_get (p : Packing body) (j : Fin b) (i : Fin (p.size j)) :
    p.vertex j i = (p.sites.get j)[i.val]'i.isLt := by
  change (p.sites.get j).toArray[i.val] = _
  simp
  rfl

theorem Packing.vertex_owned (p : Packing body) (j : Fin b) (i : Fin (p.size j)) : body (p.vertex j i) = some j := by
  apply (p.mem_iff j _).mp
  rw [p.vertex_get]
  exact List.getElem_mem _

theorem Packing.vertex_coord (p : Packing body) (j : Fin b) (x : Fin n) (owner : body x = some j) :
    p.vertex j (p.coord j x owner) = x := by
  rw [p.vertex_get]
  simp only [Packing.coord,p.ranked j x owner,List.getElem_idxOf]

theorem Packing.coord_vertex (p : Packing body) (j : Fin b) (i : Fin (p.size j)) :
    p.coord j (p.vertex j i) (p.vertex_owned j i) = i := by
  apply Fin.ext
  change p.ranks.get (p.vertex j i) = i.val
  rw [p.ranked _ _ (p.vertex_owned j i),p.vertex_get]
  exact List.Nodup.idxOf_getElem (p.nodup j) i.val i.isLt

theorem Packing.vertex_injective (p : Packing body) (j : Fin b) : Function.Injective (p.vertex j) := by
  intro x y equal
  apply Fin.ext
  have xr := congrArg Fin.val (p.coord_vertex j x)
  have yr := congrArg Fin.val (p.coord_vertex j y)
  change p.ranks.get (p.vertex j x) = x.val at xr
  change p.ranks.get (p.vertex j y) = y.val at yr
  exact xr.symm.trans ((congrArg p.ranks.get equal).trans yr)

private def compactRowsFrom (p : Packing body) (es : OriginalRows.Input n m ℝ≥0) (native : OriginalRows.Adj n m)
    (j : Fin b) (reverse : Vector (Fin n) (p.size j)) : Vector (List (Fin (p.size j) × ℝ≥0)) (p.size j) :=
  Vector.ofFn fun x => ((native.get (reverse.get x)).filterMap fun (y,id) =>
    if owner : body y = some j then some (p.coord j y owner,(es.get id).weight) else none)

/-- Materialize the internal rows for one body, reading edge weights by the
original input IDs. Only this body's dense coordinates enter its queue. -/
def compactRows (p : Packing body) (es : OriginalRows.Input n m ℝ≥0) (native : OriginalRows.Adj n m)
    (j : Fin b) : Vector (List (Fin (p.size j) × ℝ≥0)) (p.size j) :=
  compactRowsFrom p es native j (p.reverse j)

theorem compactRows_get (p : Packing body) (es : OriginalRows.Input n m ℝ≥0) (native : OriginalRows.Adj n m)
    (j : Fin b) (x : Fin (p.size j)) :
    (compactRows p es native j).get x = ((native.get (p.vertex j x)).filterMap fun (y,id) =>
      if owner : body y = some j then some (p.coord j y owner,(es.get id).weight) else none) :=
  Vector.getElem_ofFn x.isLt

theorem compactRows_mem (p : Packing body) (es : OriginalRows.Input n m ℝ≥0)
    (j : Fin b) (x y : Fin (p.size j)) (w : ℝ≥0) :
    (y,w) ∈ (compactRows p es (OriginalRows.build es) j).get x ↔
      (p.vertex j y,w) ∈ BodyAssembly.inducedRows (BodyAssembly.weightedRows es) body (some j) (p.vertex j x) := by
  rw [compactRows_get, List.mem_filterMap, BodyAssembly.mem_inducedRows]
  constructor
  · rintro ⟨⟨z,id⟩,present,hit⟩
    change (if owner : body z = some j then some (p.coord j z owner,(es.get id).weight) else none) = some (y,w) at hit
    by_cases owner : body z = some j
    · rw [dite_eq_left owner] at hit
      have rendered := Option.some.inj hit
      have index : p.coord j z owner = y := congrArg Prod.fst rendered
      have length : (es.get id).weight = w := congrArg Prod.snd rendered
      have atVertex : p.vertex j y = z := by rw [← index,p.vertex_coord]
      refine ⟨p.vertex_owned j x,atVertex.symm ▸ owner,?_⟩
      rw [atVertex,← length]
      exact List.mem_map.mpr ⟨(z,id),present,rfl⟩
    · simp [owner] at hit
  · rintro ⟨_,owner,original⟩
    obtain ⟨⟨z,id⟩,present,drawn⟩ := List.mem_map.mp original
    have atVertex := congrArg Prod.fst drawn
    have length := congrArg Prod.snd drawn
    change z = p.vertex j y at atVertex
    subst z
    refine ⟨(p.vertex j y,id),present,?_⟩
    change (if owner : body (p.vertex j y) = some j then
      some (p.coord j (p.vertex j y) owner,(es.get id).weight) else none) = some (y,w)
    rw [dite_eq_left owner]
    exact congrArg some (Prod.ext (p.coord_vertex j y) length)

private theorem localWalk_to_global (p : Packing body) (es : OriginalRows.Input n m ℝ≥0)
    (exterior : Fin n → Option ℝ≥0) (j : Fin b) {y : Fin (p.size j)} {d : ℝ≥0}
    (walk : SeedWalk (compactRows p es (OriginalRows.build es) j).get (fun x => exterior (p.vertex j x)) y d) :
    SeedWalk (BodyAssembly.inducedRows (BodyAssembly.weightedRows es) body (some j))
      (BodyAssembly.inducedSeeds exterior body (some j)) (p.vertex j y) d := by
  induction walk with
  | @start x price entry =>
    exact .start (BodyAssembly.inducedSeeds_some.mpr ⟨p.vertex_owned j x,entry⟩)
  | @step x y price w _ edge ih => exact .step ih ((compactRows_mem p es j x y w).mp edge)

private theorem globalWalk_to_local (p : Packing body) (es : OriginalRows.Input n m ℝ≥0)
    (exterior : Fin n → Option ℝ≥0) (j : Fin b) {v : Fin n} {d : ℝ≥0}
    (walk : SeedWalk (BodyAssembly.inducedRows (BodyAssembly.weightedRows es) body (some j))
      (BodyAssembly.inducedSeeds exterior body (some j)) v d) :
    ∃ i : Fin (p.size j), p.vertex j i = v ∧
      SeedWalk (compactRows p es (OriginalRows.build es) j).get (fun x => exterior (p.vertex j x)) i d := by
  induction walk with
  | @start x price entry =>
    obtain ⟨owner,stored⟩ := BodyAssembly.inducedSeeds_some.mp entry
    let i := p.coord j x owner
    have restored : p.vertex j i = x := p.vertex_coord j x owner
    refine ⟨i,restored,.start ?_⟩
    rw [restored]
    exact stored
  | @step x y price w _ edge ih =>
    obtain ⟨i,tail,previous⟩ := ih
    have owner := (BodyAssembly.mem_inducedRows.mp edge).2.1
    let endSite := p.coord j y owner
    have restored : p.vertex j endSite = y := p.vertex_coord j y owner
    have inside : (endSite,w) ∈ (compactRows p es (OriginalRows.build es) j).get i := by
      apply (compactRows_mem p es j i endSite w).mpr
      rwa [tail,restored]
    exact ⟨endSite,restored,.step previous inside⟩

theorem localWalk_iff (p : Packing body) (es : OriginalRows.Input n m ℝ≥0)
    (exterior : Fin n → Option ℝ≥0) (j : Fin b) (v : Fin n) (owner : body v = some j) (d : ℝ≥0) :
    SeedWalk (compactRows p es (OriginalRows.build es) j).get (fun x => exterior (p.vertex j x))
      (p.coord j v owner) d ↔
    SeedWalk (BodyAssembly.inducedRows (BodyAssembly.weightedRows es) body (some j))
      (BodyAssembly.inducedSeeds exterior body (some j)) v d := by
  constructor
  · intro walk
    simpa only [p.vertex_coord j v owner] using localWalk_to_global p es exterior j walk
  · intro walk
    obtain ⟨i,vertex,compact⟩ := globalWalk_to_local p es exterior j walk
    have same : i = p.coord j v owner := p.vertex_injective j (vertex.trans (p.vertex_coord j v owner).symm)
    exact same ▸ compact

theorem packedBody_eq (p : Packing body) (es : OriginalRows.Input n m ℝ≥0)
    (exterior : Fin n → Option ℝ≥0) (j : Fin b) (v : Fin n) (owner : body v = some j) :
    (HandledBodyDijkstra.solve (compactRows p es (OriginalRows.build es) j).get (fun x => exterior (p.vertex j x))).get
      (p.coord j v owner) =
      BodyAssembly.solveBody (BodyAssembly.weightedRows es) exterior body (some j) (p.sites.get j) v := by
  let gRows := BodyAssembly.inducedRows (BodyAssembly.weightedRows es) body (some j)
  let gSeeds := BodyAssembly.inducedSeeds exterior body (some j)
  let lRows := (compactRows p es (OriginalRows.build es) j).get
  let lSeeds := fun x => exterior (p.vertex j x)
  let coordinate := p.coord j v owner
  have old := BodyAssembly.solve_spec gRows gSeeds (p.sites.get j)
    (fun {x _} entry => (p.mem_iff j x).mpr (BodyAssembly.inducedSeeds_some.mp entry).1)
    (fun {_ y _} _ edge => (p.mem_iff j y).mpr (BodyAssembly.mem_inducedRows.mp edge).2.1)
  have fast := local_exact lRows lSeeds
  have paths : ∀ d, SeedWalk lRows lSeeds coordinate d ↔ SeedWalk gRows gSeeds v d :=
    localWalk_iff p es exterior j v owner
  change (HandledBodyDijkstra.solve lRows lSeeds).get coordinate = BodyAssembly.solve gRows gSeeds (p.sites.get j) v
  cases out : (HandledBodyDijkstra.solve lRows lSeeds).get coordinate with
  | none =>
    apply Eq.symm
    apply (old.2 v).mpr
    rintro ⟨d,walk⟩
    exact (fast.2 coordinate).mp out ⟨d,(paths d).mpr walk⟩
  | some d =>
    obtain ⟨walk,best⟩ := fast.1 out
    cases previous : BodyAssembly.solve gRows gSeeds (p.sites.get j) v with
    | none => exact False.elim ((old.2 v).mp previous ⟨d,(paths d).mp walk⟩)
    | some q =>
      obtain ⟨previousWalk,previousBest⟩ := old.1 previous
      exact congrArg some (le_antisymm (best ((paths q).mpr previousWalk))
        (previousBest ((paths d).mp walk)))

private def answers (p : Packing body) (es : OriginalRows.Input n m ℝ≥0) (native : OriginalRows.Adj n m)
    (exterior : Fin n → Option ℝ≥0) : Vector (Array (Option ℝ≥0)) b :=
  Vector.ofFn fun j =>
    let reverse := p.reverse j
    let rows := compactRowsFrom p es native j reverse
    (HandledBodyDijkstra.solve rows.get (fun x => exterior (reverse.get x))).toArray

/-- Share the original incidence table and the address map across all
bodies. Every soft result is read directly from its immutable local answer. -/
def assemble (es : OriginalRows.Input n m ℝ≥0) (exterior hard : Fin n → Option ℝ≥0)
    (body : Fin n → Option (Fin b)) : Fin n → Option ℝ≥0 :=
  let p := pack body
  let native := OriginalRows.build es
  let result := answers p es native exterior
  fun x => match body x with
    | none => hard x
    | some j => ((result.get j)[p.ranks.get x]?).join

theorem assemble_eq (es : OriginalRows.Input n m ℝ≥0) (exterior hard : Fin n → Option ℝ≥0)
    (body : Fin n → Option (Fin b)) (x : Fin n) :
    assemble es exterior hard body x =
      BodyAssembly.assemble (BodyAssembly.weightedRows es) exterior hard body (BodyAssembly.bodySites body) x := by
  cases owner : body x with
  | none =>
    rw [BodyAssembly.assemble_hard _ _ _ _ _ owner]
    simp [assemble,owner]
  | some j =>
    rw [BodyAssembly.assemble_soft _ _ _ _ _ owner]
    let p := pack body
    let out := HandledBodyDijkstra.solve (compactRows p es (OriginalRows.build es) j).get
      (fun k => exterior (p.vertex j k))
    have found : (answers p es (OriginalRows.build es) exterior).get j = out.toArray := Vector.getElem_ofFn j.isLt
    have inBounds : p.ranks.get x < out.toArray.size := by
      rw [Vector.size_toArray]
      exact (p.coord j x owner).isLt
    simp only [assemble,owner]
    change ((answers p es (OriginalRows.build es) exterior).get j)[p.ranks.get x]?.join = _
    rw [found,Array.getElem?_eq_getElem inBounds,Option.join_some]
    change out.get (p.coord j x owner) = _
    exact packedBody_eq p es exterior j x owner

open scoped BigOperators

private theorem vertex_range (p : Packing body) (j : Fin b) :
    Finset.univ.image (p.vertex j) = (Finset.univ : Finset (Fin n)).filter (fun x => body x = some j) := by
  ext x
  constructor
  · intro present
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp present
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,p.vertex_owned j i⟩
  · intro present
    have owner := (Finset.mem_filter.mp present).2
    exact Finset.mem_image.mpr ⟨p.coord j x owner,Finset.mem_univ _,p.vertex_coord j x owner⟩

private theorem sum_local_coordinates (p : Packing body) (j : Fin b) (charge : Fin n → Nat) :
    (∑ i : Fin (p.size j), charge (p.vertex j i)) =
      ∑ x : Fin n, if body x = some j then charge x else 0 := by
  rw [← Finset.sum_filter,← vertex_range p j]
  rw [Finset.sum_image (fun x _ y _ eq => p.vertex_injective j eq)]

/-- Every soft site gets one write in the shared local-address table. -/
theorem total_sites (p : Packing body) : (∑ j : Fin b, p.size j) ≤ n := by
  have each (j : Fin b) : p.size j = ∑ x : Fin n, if body x = some j then 1 else 0 := by
    simpa using sum_local_coordinates p j (fun _ => 1)
  simp only [each]
  simpa using BodyAssembly.partition_row_mass (fun (x : Fin n) => [(x,(0 : ℝ≥0))]) body

theorem occupied_count_le (p : Packing body) (occupied : ∀ j, ∃ x, body x = some j) : b ≤ n := by
  have charged : (∑ j : Fin b, (1 : Nat)) ≤ ∑ j : Fin b, p.size j := by
    apply Finset.sum_le_sum
    intro j _
    obtain ⟨x,owner⟩ := occupied j
    exact List.length_pos_of_mem ((p.mem_iff j x).mpr owner)
  simpa using charged.trans (total_sites p)

/-- Since body owners are disjoint, each original dart is inspected in
at most one compact row, including darts discarded at body boundaries. -/
theorem total_inspections (p : Packing body) (es : OriginalRows.Input n m ℝ≥0) :
    (∑ j : Fin b, ∑ i : Fin (p.size j), ((OriginalRows.build es).get (p.vertex j i)).length) ≤ 2*m := by
  calc
    _ = ∑ j : Fin b, ∑ x : Fin n, if body x = some j then ((OriginalRows.build es).get x).length else 0 :=
      Finset.sum_congr rfl (fun j _ => sum_local_coordinates p j (fun x => ((OriginalRows.build es).get x).length))
    _ ≤ 2*m := by
      simpa only [BodyAssembly.weightedRows,List.length_map] using BodyAssembly.native_body_row_mass es body

theorem total_compact_rows (p : Packing body) (es : OriginalRows.Input n m ℝ≥0) :
    (∑ j : Fin b, ∑ i : Fin (p.size j), ((compactRows p es (OriginalRows.build es) j).get i).length) ≤ 2*m := by
  apply le_trans _ (total_inspections p es)
  apply Finset.sum_le_sum
  intro j _
  apply Finset.sum_le_sum
  intro i _
  rw [compactRows_get]
  exact List.length_filterMap_le _ _

/-- Each body uses the actual amortized cost of its handled Dijkstra sweep.
The only per-bucket constant remains visible in the sum. -/
def sweepWork (p : Packing body) (es : OriginalRows.Input n m ℝ≥0) (exterior : Fin n → Option ℝ≥0) : Nat :=
  let native := OriginalRows.build es
  ∑ j : Fin b, let reverse := p.reverse j
    HandledBodyDijkstra.solveWork (compactRowsFrom p es native j reverse).get (fun i => exterior (reverse.get i))

theorem sweepWork_le (p : Packing body) (es : OriginalRows.Input n m ℝ≥0) (exterior : Fin n → Option ℝ≥0)
    (t : Nat) (size : ∀ j, p.size j ≤ t) :
    sweepWork p es exterior ≤ 62*m+(16*HeapDegreeHistory.bucketCapacity t+46)*n+b := by
  let coefficient := 16*HeapDegreeHistory.bucketCapacity t+46
  have perBody (j : Fin b) :
      HandledBodyDijkstra.solveWork (compactRows p es (OriginalRows.build es) j).get (fun i => exterior (p.vertex j i)) ≤
        31*(∑ i : Fin (p.size j), ((compactRows p es (OriginalRows.build es) j).get i).length) +
          coefficient*p.size j + 1 := by
    have algorithm := HandledBodyDijkstra.solveWork_le (compactRows p es (OriginalRows.build es) j).get
      (fun i => exterior (p.vertex j i))
    have log := LocalCosts.bits_mono (size j)
    have cap : HeapDegreeHistory.bucketCapacity (p.size j) ≤ HeapDegreeHistory.bucketCapacity t :=
      Nat.mul_le_mul_left 3 log
    have pay := Nat.mul_le_mul_right (p.size j) (show 16*HeapDegreeHistory.bucketCapacity (p.size j)+46 ≤ coefficient by
      dsimp [coefficient]
      omega)
    omega
  have counted := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin b))) (fun j _ => perBody j)
  have rows := Nat.mul_le_mul_left 31 (total_compact_rows p es)
  have sites := Nat.mul_le_mul_left coefficient (total_sites p)
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    Nat.mul_one] at counted
  change sweepWork p es exterior ≤
    31*(∑ j : Fin b, ∑ i : Fin (p.size j), ((compactRows p es (OriginalRows.build es) j).get i).length) +
      coefficient*(∑ j : Fin b, p.size j)+b at counted
  change sweepWork p es exterior ≤ 62*m+coefficient*n+b
  omega

/-- Account for the shared input rows, owner buckets and rank table, the
local reverse arrays and rows, the local heap sweeps, and all output reads. -/
def assemblyWork (es : OriginalRows.Input n m ℝ≥0) (exterior : Fin n → Option ℝ≥0)
    (body : Fin n → Option (Fin b)) : Nat :=
  let p := pack body
  let native := OriginalRows.build es
  16*m+5*n+2*b + sweepWork p es exterior + (∑ j : Fin b, 2*p.size j) +
    ∑ j : Fin b, ∑ i : Fin (p.size j), (native.get (p.vertex j i)).length

theorem assemblyWork_le (es : OriginalRows.Input n m ℝ≥0) (exterior : Fin n → Option ℝ≥0)
    (body : Fin n → Option (Fin b)) (t : Nat) (size : ∀ j, ((BodyAssembly.bodySites body).get j).length ≤ t) :
    assemblyWork es exterior body ≤ 80*m+(16*HeapDegreeHistory.bucketCapacity t+53)*n+3*b := by
  let p := pack body
  have small : ∀ j, p.size j ≤ t := size
  have sweeps := sweepWork_le p es exterior t small
  have input := total_inspections p es
  have sites := Nat.mul_le_mul_left 2 (total_sites p)
  change 16*m+5*n+2*b+sweepWork p es exterior+(∑ j : Fin b,2*p.size j)+
    (∑ j : Fin b,∑ i : Fin (p.size j), ((OriginalRows.build es).get (p.vertex j i)).length) ≤ _
  rw [← Finset.mul_sum]
  rw [show 16*HeapDegreeHistory.bucketCapacity t+53 = (16*HeapDegreeHistory.bucketCapacity t+46)+7 by omega,Nat.add_mul]
  omega

theorem assemblyWork_le_occupied (es : OriginalRows.Input n m ℝ≥0) (exterior : Fin n → Option ℝ≥0)
    (body : Fin n → Option (Fin b)) (t : Nat) (size : ∀ j, ((BodyAssembly.bodySites body).get j).length ≤ t)
    (occupied : ∀ j, ∃ x, body x = some j) :
    assemblyWork es exterior body ≤ 80*m+(16*HeapDegreeHistory.bucketCapacity t+56)*n := by
  have work := assemblyWork_le es exterior body t size
  have count := occupied_count_le (pack body) occupied
  rw [show 16*HeapDegreeHistory.bucketCapacity t+56 = (16*HeapDegreeHistory.bucketCapacity t+53)+3 by omega,
    Nat.add_mul]
  omega

theorem assemblyWork_block_le (es : OriginalRows.Input n m ℝ≥0) (exterior : Fin n → Option ℝ≥0)
    (body : Fin n → Option (Fin b)) (scale : Nat)
    (size : ∀ j, ((BodyAssembly.bodySites body).get j).length ≤ Accounting.blockSize scale)
    (occupied : ∀ j, ∃ x, body x = some j) :
    assemblyWork es exterior body ≤ 152*(m+n*Accounting.L scale) := by
  have work := assemblyWork_le_occupied es exterior body (Accounting.blockSize scale) size occupied
  have positive : 1 ≤ Accounting.L scale := Accounting.iter_pos 4 scale
  have budget : 16*HeapDegreeHistory.bucketCapacity (Accounting.blockSize scale)+56 ≤ 152*Accounting.L scale := by
    rw [HeapDegreeHistory.bucketCapacity,Accounting.block_log]
    omega
  have charge := Nat.mul_le_mul_right n budget
  have fee : (152*Accounting.L scale)*n = 152*(n*Accounting.L scale) := by ac_rfl
  rw [fee] at charge
  rw [Nat.mul_add]
  omega

end Dense

end UndirectedSSSP.HandledBodyAssembly
