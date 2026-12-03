import MemoryBands
import NativeBodyWork
import NativeGeometryFacts

/-! The actual occupied body partition supplies the rows and the output addresses.
Each body sorts its cached radii once and installs its native and next memories. -/
namespace UndirectedSSSP.NativeBodyMemory

open scoped BigOperators NNReal
open SSSP.OrderedGrouping.Costs (sort sort_correct sort_comparisons)
open MemoryBands (Band Entry)

variable {n b : Nat} {R : Type*}

abbrev Cell (n : Nat) (R : Type*) := Entry (Fin n) R × List (Band R)

structure Local (n : Nat) (R : Type*) where
  cells : List (Cell n R)
  comparisons : Nat

structure Table (n : Nat) (R : Type*) where
  cells : Vector (Option (Cell n R)) n
  comparisons : Nat

private def input (radius : Fin n → R) (members : List (Fin n)) : List (Fin n × R) :=
  members.map fun x => (x, radius x)

private def radiusOrder [LE R] [DecidableLE R] (a b : Fin n × R) : Bool :=
  decide (a.2 ≤ b.2)

def ordered [LE R] [DecidableLE R] (radius : Fin n → R) (members : List (Fin n)) :
    List (Fin n × R) :=
  (sort radiusOrder (input radius members)).1

def localTable [LE R] [DecidableLE R] [LT R] [DecidableLT R] [Add R]
    (radius : Fin n → R) (members : List (Fin n)) : Local n R :=
  let result := sort radiusOrder (input radius members)
  ⟨MemoryBands.compile result.1, result.2⟩

private theorem ordered_perm [LE R] [DecidableLE R]
    (radius : Fin n → R) (members : List (Fin n)) :
    (ordered radius members).Perm (input radius members) := by
  rw [ordered, sort_correct]
  exact List.mergeSort_perm _ _

theorem ordered_sorted [LinearOrder R] (radius : Fin n → R) (members : List (Fin n)) :
    (ordered radius members).Pairwise (fun x y => x.2 ≤ y.2) := by
  rw [ordered, sort_correct]
  have trans (x y z : Fin n × R) (a : radiusOrder x y = true) (b : radiusOrder y z = true) :
      radiusOrder x z = true := by
    simp only [radiusOrder, decide_eq_true_eq] at a b ⊢
    exact a.trans b
  have total (x y : Fin n × R) : (radiusOrder x y || radiusOrder y x) = true := by
    simpa only [radiusOrder, Bool.or_eq_true, decide_eq_true_eq] using le_total x.2 y.2
  exact (List.pairwise_mergeSort trans total _).imp (by simp [radiusOrder])

private theorem compiled_records [LT R] [DecidableLT R] [Add R] (xs : List (Fin n × R)) :
    (MemoryBands.compile xs).map (fun c => (c.1.site, c.1.radius)) = xs := by
  simpa only [MemoryBands.compile, List.map_map, Function.comp_def] using (MemoryBands.build_records xs).1

theorem local_rows [LE R] [DecidableLE R] [LT R] [DecidableLT R] [Add R]
    (radius : Fin n → R) (members : List (Fin n)) :
    ((localTable radius members).cells.map (fun c => (c.1.site, c.1.radius))).Perm
      (input radius members) := by
  change ((MemoryBands.compile (ordered radius members)).map _).Perm _
  rw [compiled_records]
  exact ordered_perm _ _

theorem local_sites [LE R] [DecidableLE R] [LT R] [DecidableLT R] [Add R]
    (radius : Fin n → R) (members : List (Fin n)) :
    ((localTable radius members).cells.map (fun c => c.1.site)).Perm members := by
  simpa [List.map_map, Function.comp_def, input] using
    (local_rows radius members).map Prod.fst

theorem local_comparisons [LE R] [DecidableLE R] [LT R] [DecidableLT R] [Add R]
    (radius : Fin n → R) (members : List (Fin n)) (height : Nat) (cap : members.length ≤ 2 ^ height) :
    (localTable radius members).comparisons ≤ members.length * height := by
  simpa [localTable, input] using
    sort_comparisons radiusOrder height (input radius members) (by simpa [input] using cap)

private def write (table : Vector (Option (Cell n R)) n) (c : Cell n R) :
    Vector (Option (Cell n R)) n :=
  table.set c.1.site.val (some c) c.1.site.isLt

private def locals [LE R] [DecidableLE R] [LT R] [DecidableLT R] [Add R]
    (owner : Fin n → Option (Fin b)) (radius : Fin n → R) : List (Local n R) :=
  let members := BodyAssembly.bodySites owner
  (List.finRange b).map fun j => localTable radius (members.get j)

def indexed [LE R] [DecidableLE R] [LT R] [DecidableLT R] [Add R]
    (owner : Fin n → Option (Fin b)) (radius : Fin n → R) : Table n R :=
  let results := locals owner radius
  ⟨(results.flatMap Local.cells).foldl write (Vector.replicate n none),
    (results.map Local.comparisons).sum⟩

private theorem write_read (table : Vector (Option (Cell n R)) n) (c : Cell n R) (x : Fin n) :
    (write table c).get x = if c.1.site = x then some c else table.get x := by
  change (table.set c.1.site.val (some c) c.1.site.isLt)[x.val] = _
  simp only [Vector.getElem_set, Fin.val_inj]
  rfl

private theorem writes_read (entries : List (Cell n R)) (table : Vector (Option (Cell n R)) n)
    (x : Fin n) (target : Option (Cell n R))
    (consistent : ∀ c ∈ entries, c.1.site = x → some c = target)
    (found : table.get x = target ∨ ∃ c ∈ entries, c.1.site = x) :
    (entries.foldl write table).get x = target := by
  induction entries generalizing table with
  | nil => simpa using found
  | cons c rest ih =>
    apply ih _ (fun c h => consistent c (List.mem_cons_of_mem _ h))
    by_cases same : c.1.site = x
    · left
      rw [write_read, ite_eq_left same]
      exact consistent c List.mem_cons_self same
    · rcases found with old | ⟨d,hd,site⟩
      · left
        rwa [write_read, ite_eq_right same]
      · rcases List.mem_cons.mp hd with rfl | tail
        · exact (same site).elim
        · exact .inr ⟨d,tail,site⟩

section Ordered

variable [LE R] [DecidableLE R] [LT R] [DecidableLT R] [Add R]

private theorem local_owner (owner : Fin n → Option (Fin b)) (radius : Fin n → R)
    {j : Fin b} {c : Cell n R}
    (mem : c ∈ (localTable radius ((BodyAssembly.bodySites owner).get j)).cells) :
    owner c.1.site = some j ∧ c.1.radius = radius c.1.site := by
  have pairmem := (local_rows radius ((BodyAssembly.bodySites owner).get j)).mem_iff.mp
    (List.mem_map.mpr ⟨c,mem,rfl⟩)
  obtain ⟨x,hx,heq⟩ := List.mem_map.mp pairmem
  have eq : x = c.1.site := congrArg Prod.fst heq
  exact ⟨(BodyAssembly.bodySites_mem owner j c.1.site).1 (eq ▸ hx), by
    simpa [eq] using (congrArg Prod.snd heq).symm⟩

private theorem global_entries (owner : Fin n → Option (Fin b)) (radius : Fin n → R)
    (c : Cell n R) :
    c ∈ (locals owner radius).flatMap Local.cells ↔
      ∃ j : Fin b, c ∈ (localTable radius ((BodyAssembly.bodySites owner).get j)).cells := by
  simp [locals]

theorem indexed_absent (owner : Fin n → Option (Fin b)) (radius : Fin n → R)
    (x : Fin n) (missing : owner x = none) :
    (indexed owner radius).cells.get x = none := by
  apply writes_read _ _ _ _
  · intro c mem eq
    obtain ⟨j,h⟩ := (global_entries owner radius c).1 mem
    have maps := (local_owner owner radius h).1
    rw [eq, missing] at maps
    contradiction
  · left
    exact Vector.getElem_replicate x.isLt

theorem indexed_cell (owner : Fin n → Option (Fin b)) (radius : Fin n → R)
    {j : Fin b} {c : Cell n R}
    (mem : c ∈ (localTable radius ((BodyAssembly.bodySites owner).get j)).cells) :
    (indexed owner radius).cells.get c.1.site = some c := by
  apply writes_read _ _ _ _
  · intro d present same
    obtain ⟨k,here⟩ := (global_entries owner radius d).1 present
    have eq : k = j := Option.some.inj
      (((local_owner owner radius here).1).symm.trans (same ▸ (local_owner owner radius mem).1))
    subst k
    have nodup := ((local_sites radius ((BodyAssembly.bodySites owner).get j)).nodup_iff).2
      (BodyAssembly.bodySites_nodup owner j)
    rw [List.inj_on_of_nodup_map nodup here mem same]
  · exact .inr ⟨c,(global_entries owner radius c).2 ⟨j,mem⟩,rfl⟩

/-- The actual compiled row at an owned address belongs to the one sorted
body, and its cached radius is the input radius at that address. -/
theorem indexed_owned (owner : Fin n → Option (Fin b)) (radius : Fin n → R)
    (x : Fin n) (j : Fin b) (owned : owner x = some j) :
    ∃ c, (indexed owner radius).cells.get x = some c ∧ c.1.site = x ∧
      c.1.radius = radius x ∧ c ∈ (localTable radius ((BodyAssembly.bodySites owner).get j)).cells := by
  have listed := (local_sites radius ((BodyAssembly.bodySites owner).get j)).mem_iff.mpr
    ((BodyAssembly.bodySites_mem owner j x).2 owned)
  obtain ⟨c,mem,site⟩ := List.mem_map.mp listed
  exact ⟨c, by simpa only [site] using indexed_cell owner radius mem, site,
    by simpa only [site] using (local_owner owner radius mem).2, mem⟩

theorem indexed_comparisons (owner : Fin n → Option (Fin b)) (radius : Fin n → R)
    (height : Nat) (cap : ∀ j, ((BodyAssembly.bodySites owner).get j).length ≤ 2 ^ height) :
    (indexed owner radius).comparisons ≤ n * height := by
  have sumRange (f : Fin b → Nat) : ((List.finRange b).map f).sum = ∑ j : Fin b, f j := by
    rw [← List.sum_toFinset f (List.nodup_finRange b), List.toFinset_finRange]
  simp only [indexed, locals, List.map_map, Function.comp_def, sumRange]
  calc
    _ ≤ ∑ j : Fin b, ((BodyAssembly.bodySites owner).get j).length * height :=
      Finset.sum_le_sum (fun j _ => local_comparisons radius _ height (cap j))
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      exact Nat.mul_le_mul_right height (BodyEnvelopes.owner_mass owner)

/-- Count radius comparisons in the occupied-band sweep. The first radius
starts the initial band; a later radius uses a second test only when it
does not remain in the current band. -/
def sweepComparisons : Band R → List (Fin n × R) → Nat
  | _, [] => 0
  | band, (_,r) :: rest =>
    (if r < MemoryBands.twice band.bottom then 1 else 2) +
      sweepComparisons (MemoryBands.place band r).1 rest

def bandComparisons : List (Fin n × R) → Nat
  | [] => 0
  | (_,r) :: rest => sweepComparisons ⟨r,0,0⟩ rest

omit [LE R] [DecidableLE R] in
private theorem sweepComparisons_le (band : Band R) (xs : List (Fin n × R)) :
    sweepComparisons band xs ≤ 2 * xs.length := by
  induction xs generalizing band with
  | nil => simp [sweepComparisons]
  | cons x xs ih =>
    obtain ⟨site,r⟩ := x
    have rest := ih (MemoryBands.place band r).1
    simp only [sweepComparisons, List.length_cons]
    split <;> omega

omit [LE R] [DecidableLE R] in
private theorem bandComparisons_le (xs : List (Fin n × R)) :
    bandComparisons xs ≤ 2 * xs.length := by
  cases xs with
  | nil => simp [bandComparisons]
  | cons x xs =>
    exact (sweepComparisons_le _ _).trans (by simp)

/-- Count the sort comparisons plus the radius tests in the actual bands.
The per-site writes only compare or inspect integer addresses and segment IDs. -/
def comparisonWork (owner : Fin n → Option (Fin b)) (radius : Fin n → R) : Nat :=
  (indexed owner radius).comparisons +
    ∑ j : Fin b, bandComparisons (ordered radius ((BodyAssembly.bodySites owner).get j))

theorem comparisonWork_le (owner : Fin n → Option (Fin b)) (radius : Fin n → R)
    (height : Nat) (cap : ∀ j, ((BodyAssembly.bodySites owner).get j).length ≤ 2 ^ height) :
    comparisonWork owner radius ≤ n * (height + 2) := by
  have sortWork := indexed_comparisons owner radius height cap
  have bandWork :
      (∑ j : Fin b, bandComparisons (ordered radius ((BodyAssembly.bodySites owner).get j))) ≤ 2 * n := by
    calc
      _ ≤ ∑ j : Fin b, 2 * ((BodyAssembly.bodySites owner).get j).length := by
        apply Finset.sum_le_sum
        intro j _
        have localBound := bandComparisons_le (ordered radius ((BodyAssembly.bodySites owner).get j))
        rw [(ordered_perm _ _).length_eq] at localBound
        simpa [input] using localBound
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        exact Nat.mul_le_mul_left 2 (BodyEnvelopes.owner_mass owner)
  unfold comparisonWork
  rw [Nat.mul_add]
  omega


end Ordered

/-- Hard sites have a single unbanded address. Each occupied soft address
reads its explicit native and same-segment successor slots. -/
def choices (table : Table n R) (x : Fin n) : List (Option (Band R)) :=
  match table.cells.get x with
  | none => [none]
  | some c => c.2.map some

def native (table : Table n R) (x : Fin n) : Option (Band R) :=
  (table.cells.get x).map (fun c => c.1.band)

section Real

noncomputable section

variable {m k : Nat} {s : Fin n} {es : OriginalMarks.Original n m}
  {p : OriginalMarks.Prepared es s k}

def radius (g : HardeningPipeline.Geometry es p) (x : Fin n) : ℝ :=
  (g.stage.radii.label x : ℝ)

def fromGeometry (g : HardeningPipeline.Geometry es p) : Table n ℝ :=
  indexed g.owner.get (radius g)

def bodyOrder (g : HardeningPipeline.Geometry es p) (j : Fin g.bodyCount) :
    List (Fin n × ℝ) :=
  ordered (radius g) ((BodyAssembly.bodySites g.owner.get).get j)

theorem geometry_absent (g : HardeningPipeline.Geometry es p) (x : Fin n)
    (absent : g.owner.get x = none) :
    (fromGeometry g).cells.get x = none :=
  indexed_absent _ _ _ absent

theorem geometry_owned (g : HardeningPipeline.Geometry es p) (x : Fin n)
    {j : Fin g.bodyCount} (owner : g.owner.get x = some j) :
    ∃ c, (fromGeometry g).cells.get x = some c ∧ c.1.site = x ∧
      c.1.radius = radius g x ∧ c ∈ MemoryBands.compile (bodyOrder g j) :=
  indexed_owned _ _ x j owner

theorem bodyOrder_sorted (g : HardeningPipeline.Geometry es p) (j : Fin g.bodyCount) :
    (bodyOrder g j).Pairwise (fun x y => x.2 ≤ y.2) :=
  ordered_sorted _ _

private theorem radius_positive_of_soft (g : HardeningPipeline.Geometry es p)
    (positive : ∀ i, 0 < (es i).cost) (x : Fin n)
    (soft : g.stage.hard.get x = false) : 0 < radius g x := by
  have zeroWalk {q y : Fin n} {w : ℝ≥0}
      (walk : Hardening.Walk (OriginalMarks.Arc es) q y w) (zero : w = 0) : q = y := by
    cases walk with
    | nil => rfl
    | snoc _ arc =>
      obtain ⟨i,eq,_⟩ := arc
      exact ((ne_of_gt (positive i)) (eq.trans (add_eq_zero.mp zero).2)).elim
  obtain ⟨q, marked, walk⟩ := (g.stage.radii.exact x).1
  change 0 < (g.stage.radii.label x : ℝ)
  have pos : 0 < g.stage.radii.label x := by
    by_contra! notPos
    have same := zeroWalk walk (le_antisymm notPos zero_le)
    subst q
    change g.stage.marking.hard.get x = false at soft
    rw [soft] at marked
    contradiction
  exact_mod_cast pos

private theorem bodyOrder_positive (g : HardeningPipeline.Geometry es p)
    (softPositive : ∀ x j, g.owner.get x = some j → 0 < radius g x)
    (j : Fin g.bodyCount) : ∀ a ∈ bodyOrder g j, 0 < a.2 := by
  intro a mem
  obtain ⟨x,hx,eq⟩ := List.mem_map.mp ((ordered_perm (radius g) _).mem_iff.mp mem)
  rw [← eq]
  exact softPositive x j ((BodyAssembly.bodySites_mem _ _ _).1 hx)

/-- Returns the concrete indexed address, with the native slot present,
at most one additional slot, and both half-bottom/double-bottom inequalities. -/
theorem geometry_window (g : HardeningPipeline.Geometry es p)
    (softPositive : ∀ x j, g.owner.get x = some j → 0 < radius g x)
    (x : Fin n) {j : Fin g.bodyCount} (owner : g.owner.get x = some j) :
    ∃ c, (fromGeometry g).cells.get x = some c ∧
      c.1.band ∈ c.2 ∧ 1 ≤ c.2.length ∧ c.2.length ≤ 2 ∧
      ∀ a ∈ c.2, a.bottom / 2 ≤ radius g x ∧ radius g x < MemoryBands.twice a.bottom := by
  obtain ⟨c, atX, _, rad, mem⟩ := geometry_owned g x owner
  obtain ⟨native, cap, bounds⟩ :=
    MemoryBands.compiled_window _ (bodyOrder_positive g softPositive j)
      (bodyOrder_sorted g j) (e := c.1) (bands := c.2) mem
  exact ⟨c,atX,native,List.length_pos_of_mem native,cap,by simpa only [rad] using bounds⟩

private theorem native_in_compiled {xs : List (Fin n × ℝ)} {c : Cell n ℝ}
    (mem : c ∈ MemoryBands.compile xs) : c.1.band ∈ c.2 := by
  obtain ⟨e,_,eq⟩ := List.mem_map.mp mem
  subst c
  exact List.mem_cons_self

private theorem compiled_cap {xs : List (Fin n × ℝ)} {c : Cell n ℝ}
    (mem : c ∈ MemoryBands.compile xs) : c.2.length ≤ 2 := by
  obtain ⟨e,_,eq⟩ := List.mem_map.mp mem
  subst c
  exact MemoryBands.choice_count _ _

private theorem opened_index {xs : List (Fin n × ℝ)}
    (positive : ∀ a ∈ xs, 0 < a.2) (sorted : xs.Pairwise (fun x y => x.2 ≤ y.2))
    {i : Nat} {band : Band ℝ} (atIndex : (MemoryBands.build xs).opened[i]? = some band) :
    band.index = i := by
  have chain := (MemoryBands.build_bounds xs positive sorted).2
  obtain ⟨bound,read⟩ := List.getElem?_eq_some_iff.1 atIndex
  rw [← read]
  clear atIndex read
  cases xs with
  | nil => simp [MemoryBands.build] at bound
  | cons first rest =>
    obtain ⟨x,r⟩ := first
    let root : Band ℝ := ⟨r,0,0⟩
    let opened := root :: (MemoryBands.sweep root rest).opened
    change List.IsChain MemoryBands.Follows opened at chain
    change i < opened.length at bound
    change opened[i].index = i
    induction i with
    | zero => rfl
    | succ i ih =>
      have next := (List.isChain_iff_getElem.1 chain i bound).1
      rw [next, ih (by omega)]

private theorem compiled_nodup {xs : List (Fin n × ℝ)}
    (positive : ∀ a ∈ xs, 0 < a.2) (sorted : xs.Pairwise (fun x y => x.2 ≤ y.2))
    {c : Cell n ℝ} (mem : c ∈ MemoryBands.compile xs) : c.2.Nodup := by
  obtain ⟨a,_,eq⟩ := List.mem_map.mp mem
  subst c
  cases next : (((MemoryBands.build xs).opened.toArray[a.band.index + 1]?).filter
      fun b => b.segment == a.band.segment) with
  | none =>
    unfold MemoryBands.choices
    rw [next]
    simp
  | some b =>
    have look := (Option.filter_eq_some_iff.1 next).1
    rw [List.getElem?_toArray] at look
    have index := opened_index positive sorted look
    have distinct : a.band ≠ b := by
      intro same
      have impossible := congrArg Band.index same
      omega
    unfold MemoryBands.choices
    rw [next]
    simp [distinct]

theorem choices_nodup (g : HardeningPipeline.Geometry es p)
    (softPositive : ∀ x j, g.owner.get x = some j → 0 < radius g x)
    (x : Fin n) : (choices (fromGeometry g) x).Nodup := by
  cases owner : g.owner.get x with
  | none => simp [choices,geometry_absent g x owner]
  | some j =>
    obtain ⟨c,read,_,_,mem⟩ := geometry_owned g x owner
    simp only [choices,read]
    exact (compiled_nodup (bodyOrder_positive g softPositive j) (bodyOrder_sorted g j) mem).map
      (Option.some_injective _)


theorem native_available (g : HardeningPipeline.Geometry es p) (x : Fin n) :
    native (fromGeometry g) x ∈ choices (fromGeometry g) x := by
  cases owner : g.owner.get x with
  | none => simp [native, choices, geometry_absent g x owner]
  | some j =>
    obtain ⟨c,read,_,_,mem⟩ := geometry_owned g x owner
    simp only [native, choices, read, Option.map_some]
    exact List.mem_map.mpr ⟨c.1.band,native_in_compiled mem,rfl⟩

theorem choices_count (g : HardeningPipeline.Geometry es p) (x : Fin n) :
    1 ≤ (choices (fromGeometry g) x).length ∧ (choices (fromGeometry g) x).length ≤ 2 := by
  refine ⟨List.length_pos_of_mem (native_available g x),?_⟩
  cases owner : g.owner.get x with
  | none => simp [choices, geometry_absent g x owner]
  | some j =>
    obtain ⟨c,read,_,_,mem⟩ := geometry_owned g x owner
    simpa [choices, read] using compiled_cap mem

theorem fromGeometry_advance (g : HardeningPipeline.Geometry es p)
    (softPositive : ∀ x j, g.owner.get x = some j → 0 < radius g x)
    {x y : Fin n} {j : Fin g.bodyCount}
    (sx : g.owner.get x = some j) (sy : g.owner.get y = some j)
    {old : Band ℝ} (available : some old ∈ choices (fromGeometry g) x) (long : Bool) :
    ∃ c, (fromGeometry g).cells.get y = some c ∧
      some (MemoryBands.advance old c.1.band long) ∈ choices (fromGeometry g) y ∧
      (MemoryBands.advance old c.1.band long).bottom / 2 ≤ radius g y ∧
      radius g y < MemoryBands.twice (MemoryBands.advance old c.1.band long).bottom := by
  obtain ⟨a, atX, _, _, memX⟩ := geometry_owned g x sx
  obtain ⟨c, atY, _, rad, memY⟩ := geometry_owned g y sy
  have aSlot : old ∈ a.2 := by simpa [choices, atX] using available
  obtain ⟨slot, low, up⟩ := MemoryBands.advance_window a.2 c.2
    (bodyOrder_positive g softPositive j) (bodyOrder_sorted g j) memX memY (long := long) aSlot
  exact ⟨c,atY,by simpa [choices, atY] using slot,by simpa only [rad] using low,
    by simpa only [rad] using up⟩

theorem choices_exact_count (g : HardeningPipeline.Geometry es p) (x : Fin n) :
    (choices (fromGeometry g) x).length = 1 ∨ (choices (fromGeometry g) x).length = 2 := by
  obtain ⟨low, up⟩ := choices_count g x
  omega

/-- A move carries its previous band only while it stays in one soft body.
The backwards active selection uses the same rule with exchanged endpoints. -/
def move (table : Table n ℝ) (sameBody long : Bool) (dest : Fin n)
    (old : Option (Band ℝ)) : Option (Band ℝ) :=
  match native table dest, old with
  | some own, some last => some (if sameBody then MemoryBands.advance last own long else own)
  | own, _ => own

def sameBody (owner : Fin n → Option (Fin b)) (x y : Fin n) : Bool :=
  match owner x, owner y with
  | some a, some b => a == b
  | _, _ => false

theorem sameBody_eq (owner : Fin n → Option (Fin b)) (x y : Fin n) :
    sameBody owner x y = true ↔ ∃ j, owner x = some j ∧ owner y = some j := by
  cases hx : owner x with
  | none => simp [sameBody,hx]
  | some a =>
    cases hy : owner y with
    | none => simp [sameBody,hx,hy]
    | some b =>
      simp only [sameBody,hx,hy,beq_iff_eq,Option.some.injEq]
      exact ⟨fun h => ⟨a,rfl,h.symm⟩, by rintro ⟨j,rfl,rfl⟩; rfl⟩

theorem sameBody_symm (owner : Fin n → Option (Fin b)) (x y : Fin n) :
    sameBody owner x y = sameBody owner y x := by
  apply Bool.eq_iff_iff.mpr
  rw [sameBody_eq, sameBody_eq]
  exact exists_congr (fun _ => and_comm)

theorem move_available (g : HardeningPipeline.Geometry es p)
    (softPositive : ∀ x j, g.owner.get x = some j → 0 < radius g x)
    (x y : Fin n) (long : Bool) {old : Option (Band ℝ)}
    (available : old ∈ choices (fromGeometry g) x) :
    move (fromGeometry g) (sameBody g.owner.get x y) long y old ∈ choices (fromGeometry g) y := by
  cases same : sameBody g.owner.get x y with
  | false =>
    have nativeOnly : move (fromGeometry g) false long y old = native (fromGeometry g) y := by
      cases h : native (fromGeometry g) y <;> cases old <;> simp [move,h]
    rw [nativeOnly]
    exact native_available g y
  | true =>
    obtain ⟨j,ownerX,ownerY⟩ := (sameBody_eq g.owner.get x y).1 same
    obtain ⟨a,read,_,_,_⟩ := geometry_owned g x ownerX
    cases old with
    | none => simp [choices,read] at available
    | some old =>
      obtain ⟨c,atY,chosen,_,_⟩ := fromGeometry_advance g softPositive ownerX ownerY available long
      simpa only [move,native,atY,Option.map_some,Bool.true_eq,ite_true] using chosen

inductive Direction
  | passive
  | active
  deriving DecidableEq, Repr

structure Pair where
  direction : Direction
  tail : Option (Band ℝ)
  head : Option (Band ℝ)

def memoryPairs (table : Table n ℝ) (sameBody long : Bool) (x y : Fin n) : List Pair :=
  ((choices table x).map (fun old => ⟨.passive, old, move table sameBody long y old⟩)) ++
    ((choices table y).map (fun old => ⟨.active, move table sameBody long x old, old⟩))

/-- Memory legality uses only the endpoint bands and the original edge length.
The mode records which end of the operation fixes its remembered band. -/
def Pair.Legal (table : Table n ℝ) (sameBody long : Bool) (x y : Fin n) (r : Pair) : Prop :=
  match r.direction with
  | .passive => r.tail ∈ choices table x ∧ r.head = move table sameBody long y r.tail
  | .active => r.head ∈ choices table y ∧ r.tail = move table sameBody long x r.head

theorem memoryPairs_exact (table : Table n ℝ) (sameBody long : Bool) (x y : Fin n) (r : Pair) :
    r ∈ memoryPairs table sameBody long x y ↔ r.Legal table sameBody long x y := by
  obtain ⟨direction,tail,head⟩ := r
  cases direction <;>
    simp [memoryPairs, Pair.Legal, List.mem_map, and_comm, eq_comm]

structure Variant {edges : NativeRoles.Edges n m} (op : NativeRoles.Operation edges) where
  band : Pair

def longEdge (g : HardeningPipeline.Geometry es p)
    (op : NativeRoles.Operation (HardeningPipeline.edges es)) : Bool :=
  decide (4 * max (radius g op.tail.site) (radius g op.head.site) <
    ((HardeningPipeline.edges es).get op.id).weight)

def operationVariants (g : HardeningPipeline.Geometry es p) (table : Table n ℝ)
    (op : NativeRoles.Operation (HardeningPipeline.edges es)) : List (Variant op) :=
  (memoryPairs table (sameBody g.owner.get op.tail.site op.head.site) (longEdge g op)
    op.tail.site op.head.site).map Variant.mk

theorem operationVariants_count (g : HardeningPipeline.Geometry es p)
    (op : NativeRoles.Operation (HardeningPipeline.edges es)) :
    (operationVariants g (fromGeometry g) op).length ≤ 4 := by
  have tail := (choices_count g op.tail.site).2
  have head := (choices_count g op.head.site).2
  simp only [operationVariants, List.length_map, memoryPairs, List.length_append]
  omega

theorem operationVariants_exact (g : HardeningPipeline.Geometry es p)
    (op : NativeRoles.Operation (HardeningPipeline.edges es)) (v : Variant op) :
    v ∈ operationVariants g (fromGeometry g) op ↔
      v.band.Legal (fromGeometry g) (sameBody g.owner.get op.tail.site op.head.site) (longEdge g op)
        op.tail.site op.head.site := by
  cases v
  simp [operationVariants, memoryPairs_exact]

theorem operationVariants_available (g : HardeningPipeline.Geometry es p)
    (softPositive : ∀ x j, g.owner.get x = some j → 0 < radius g x)
    (op : NativeRoles.Operation (HardeningPipeline.edges es)) {v : Variant op}
    (mem : v ∈ operationVariants g (fromGeometry g) op) :
    v.band.tail ∈ choices (fromGeometry g) op.tail.site ∧
      v.band.head ∈ choices (fromGeometry g) op.head.site := by
  have law := (operationVariants_exact g op v).1 mem
  unfold Pair.Legal at law
  split at law
  · obtain ⟨start,finish⟩ := law
    exact ⟨start, finish ▸ move_available g softPositive _ _ _ start⟩
  · obtain ⟨start,finish⟩ := law
    refine ⟨?_,start⟩
    rw [finish, sameBody_symm]
    exact move_available g softPositive _ _ _ start

/-- Shares the table across all numbered original operations. Every row
carries its original operation, including its original edge ID and endpoints. -/
def numberedOperations (g : HardeningPipeline.Geometry es p)
    (cache : NativeRoles.Table n g.bodyCount) (factor : ℝ≥0) :
    List ((op : NativeRoles.Operation (HardeningPipeline.edges es)) × Variant op) :=
  let table := fromGeometry g
  (NativeRoles.operations (HardeningPipeline.edges es) cache factor).flatMap
    (fun op => (operationVariants g table op).map (Sigma.mk op))

theorem numberedOperations_count (g : HardeningPipeline.Geometry es p)
    (cache : NativeRoles.Table n g.bodyCount) (factor : ℝ≥0) :
    (numberedOperations g cache factor).length ≤ 256 * m := by
  have perList (ops : List (NativeRoles.Operation (HardeningPipeline.edges es))) :
      (ops.flatMap (fun op => (operationVariants g (fromGeometry g) op).map (Sigma.mk op))).length ≤
        4 * ops.length := by
    induction ops with
    | nil => simp
    | cons op ops ih =>
      have count := operationVariants_count g op
      simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_cons]
      omega
  have h := Nat.mul_le_mul_left 4
    (NativeRoles.operations_size (edges := HardeningPipeline.edges es) cache factor)
  exact (perList _).trans (h.trans (by omega))


theorem numberedOperations_mem (g : HardeningPipeline.Geometry es p)
    (cache : NativeRoles.Table n g.bodyCount) (factor : ℝ≥0)
    (op : NativeRoles.Operation (HardeningPipeline.edges es)) (variant : Variant op) :
    (⟨op,variant⟩ : (op : NativeRoles.Operation (HardeningPipeline.edges es)) × Variant op)
      ∈ numberedOperations g cache factor ↔
      op ∈ NativeRoles.operations (HardeningPipeline.edges es) cache factor ∧
      variant.band.Legal (fromGeometry g) (sameBody g.owner.get op.tail.site op.head.site)
        (longEdge g op) op.tail.site op.head.site := by
  constructor
  · intro h
    obtain ⟨o,registered,mem⟩ := List.mem_flatMap.mp h
    obtain ⟨v,allowed,same⟩ := List.mem_map.mp mem
    cases same
    exact ⟨registered,(operationVariants_exact g _ _).1 allowed⟩
  · rintro ⟨registered,legal⟩
    exact List.mem_flatMap.mpr ⟨op,registered,List.mem_map.mpr
      ⟨variant,(operationVariants_exact g op variant).2 legal,rfl⟩⟩


section Geometry

variable (prepared : OriginalMarks.Prepared es s k) (positive : ∀ i, 0 < (es i).cost)
  (hk : 0 < k) (d : Nat) (hd : 0 < d) (G A M : ℝ≥0) (scale : ℝ≥0 → ℝ≥0)

local notation "geom" => HardeningPipeline.geometry prepared positive hk d hd G A M scale

/-- All and only soft sites are processed, with strictly positive radius
whenever a real body band is compiled. -/
theorem fromGeometry_positive (x : Fin n) (j : Fin (geom).bodyCount)
    (owner : (geom).owner.get x = some j) : 0 < radius geom x := by
  apply radius_positive_of_soft geom positive x
  cases bit : (geom).stage.hard.get x with
  | false => rfl
  | true =>
    have none := (NativeGeometryWords.owners_exact prepared positive hk d hd G A M 0 scale x).2 bit
    rw [none] at owner
    contradiction

/-- The dense body IDs contain exactly occupied bodies. No empty radius
range is sorted or traversed to produce the bands. -/
theorem fromGeometry_occupied (j : Fin (geom).bodyCount) :
    (bodyOrder geom j) ≠ [] := by
  obtain ⟨x, own⟩ := NativeBodyWork.geometry_occupied prepared positive hk d hd G A M scale j
  have mem : (x, radius geom x) ∈ bodyOrder geom j :=
    ((ordered_perm (radius geom) _).mem_iff).2
      (List.mem_map.mpr ⟨x,(BodyAssembly.bodySites_mem _ _ _).2 own,rfl⟩)
  intro empty
  simp [empty] at mem

theorem fromGeometry_comparisons (height : Nat) (cap : 2*d ≤ 2 ^ height) :
    (fromGeometry geom).comparisons ≤ n * height := by
  apply indexed_comparisons
  intro j
  rw [HandledBodyAssembly.bodySites_length_eq_filter]
  exact ((HardeningPipeline.geometry_body_size prepared positive hk d hd G A M 0 scale j).le).trans cap

theorem fromGeometry_block_comparisons (parameter : Nat) (cap : 2*d ≤ Accounting.blockSize parameter) :
    (fromGeometry geom).comparisons ≤ n * Accounting.L parameter :=
  fromGeometry_comparisons prepared positive hk d hd G A M scale _ cap

theorem fromGeometry_comparisonWork (height : Nat) (cap : 2*d ≤ 2 ^ height) :
    comparisonWork (geom).owner.get (radius geom) ≤ n * (height + 2) := by
  apply comparisonWork_le
  intro j
  rw [HandledBodyAssembly.bodySites_length_eq_filter]
  exact ((HardeningPipeline.geometry_body_size prepared positive hk d hd G A M 0 scale j).le).trans cap

theorem fromGeometry_logWork :
    comparisonWork (geom).owner.get (radius geom) ≤ n * ((2*d).log2 + 3) := by
  apply fromGeometry_comparisonWork prepared positive hk d hd G A M scale ((2*d).log2 + 1)
  have positiveCap : 2*d ≠ 0 := by omega
  exact ((Nat.log2_lt positiveCap).1 (Nat.lt_succ_self _)).le

theorem fromGeometry_bodyCount :
    (geom).bodyCount ≤ n := by
  calc
    (geom).bodyCount = ∑ _ : Fin (geom).bodyCount, 1 := by simp
    _ ≤ ∑ j : Fin (geom).bodyCount, ((BodyAssembly.bodySites (geom).owner.get).get j).length := by
      apply Finset.sum_le_sum
      intro j _
      obtain ⟨x,member⟩ := NativeBodyWork.geometry_occupied prepared positive hk d hd G A M scale j
      exact List.length_pos_of_mem ((BodyAssembly.bodySites_mem _ _ _).2 member)
    _ ≤ n := BodyEnvelopes.owner_mass (geom).owner.get


end Geometry

end

end Real

end UndirectedSSSP.NativeBodyMemory
