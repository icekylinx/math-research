import OriginalLocal
import EnteredRoles

/-! Register the rows of the native local hierarchy in a direct-address
physical bank. Phase changes are represented by separate zero self-loops
for the purpose of the soundness proof. These loops carry no original edge
identifier and can be erased from every reported walk. -/

noncomputable section

namespace UndirectedSSSP.ExecutionBridge

open scoped NNReal
open LocalCopies (Arc Copy Mesh Phase)
open OriginalSSSP (Edges)
open OriginalOutput (Edge Graph Incident IsDistance OriginalWalk)
open PhysicalBusiness (Feasible GraphRows)

variable {n m : Nat}

/-- Inward and outward copies each have a native and an adjacent address. -/
def slot : Phase → Bool → Nat
  | .inward, false => 0
  | .inward, true => 1
  | .outward, false => 2
  | .outward, true => 3

theorem slot_lt (p : Phase) (adjacent : Bool) : slot p adjacent < 4 := by
  cases p <;> cases adjacent <;> decide

theorem slot_injective {p q : Phase} {a b : Bool} (eq : slot p a = slot q b) :
    p = q ∧ a = b := by
  cases p <;> cases q <;> cases a <;> cases b <;> simp_all [slot]

def index (c : Copy n) : Fin (4 * n) :=
  ⟨4 * c.site.val + slot c.phase c.adjacent, by
    have vertex := c.site.isLt
    have phase := slot_lt c.phase c.adjacent
    omega⟩

theorem index_injective : Function.Injective (@index n) := by
  rintro ⟨x, p, a⟩ ⟨y, q, b⟩ eq
  have values : 4 * x.val + slot p a = 4 * y.val + slot q b := congrArg Fin.val eq
  have high₁ := slot_lt p a
  have high₂ := slot_lt q b
  have vertices : x = y := Fin.ext (by omega)
  have fields := slot_injective (show slot p a = slot q b by omega)
  obtain ⟨rfl, rfl⟩ := fields
  cases vertices
  rfl

def tickets (n : Nat) : List (Copy n) :=
  (List.finRange n).flatMap LocalCopies.copies

theorem ticket_complete (c : Copy n) : c ∈ tickets n :=
  List.mem_flatMap.mpr ⟨c.site, FiniteMetric.member_range _, (LocalCopies.copies_mem _ _).mpr rfl⟩

theorem tickets_length (n : Nat) : (tickets n).length = 4 * n := by
  have count (xs : List (Fin n)) :
      (xs.flatMap LocalCopies.copies).length = 4 * xs.length := by
    induction xs with
    | nil => simp
    | cons x xs ih => simp [ih, LocalCopies.copies, Nat.mul_succ, Nat.add_comm]; omega
  simpa [tickets] using count (List.finRange n)

def arcs (es : Edges n m) (g : Mesh n) (mac : Fin m → Bool) : List (Arc n m) :=
  LocalCopies.rows es g mac ++ LocalCopies.switches g

theorem arcs_length (es : Edges n m) (g : Mesh n) (mac : Fin m → Bool) :
    (arcs es g mac).length ≤ 8 * m + 4 * n := by
  have turns (xs : List (Fin n)) :
      (xs.flatMap (fun x => (LocalCopies.copies x).filterMap (fun c =>
        if c.phase = .inward ∧ LocalCopies.legal g c
        then some (⟨c, none, LocalCopies.native x .outward⟩ : Arc n m) else none))).length ≤
        4 * xs.length := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.mul_succ]
      have h := List.length_filterMap_le
        (fun c => if c.phase = .inward ∧ LocalCopies.legal g c
          then some (⟨c, none, LocalCopies.native x .outward⟩ : Arc n m) else none)
        (LocalCopies.copies x)
      change _ ≤ 4 at h
      omega
  have bound : (LocalCopies.switches (m := m) g).length ≤ 4 * n := by
    simpa [LocalCopies.switches] using turns (List.finRange n)
  simpa only [arcs, List.length_append] using Nat.add_le_add (LocalCopies.rows_size es g mac) bound

/-- An administrative turn is a same-vertex zero incidence. Its
index is disjoint from the input edge IDs. -/
def augmented (es : Edges n m) : Graph (Fin n) ℝ≥0 (Fin m ⊕ Fin n)
  | .inl i => OriginalSSSP.Graph es i
  | .inr x => some ⟨x, x, 0⟩

theorem numbered_incidence_iff {es : Edges n m} {i : Fin m} {x y : Fin n} {w : ℝ≥0} :
    Incident (augmented es) (.inl i) x w y ↔ Incident (OriginalSSSP.Graph es) i x w y :=
  Iff.rfl

theorem turn_incidence {es : Edges n m} {v x y : Fin n} {w : ℝ≥0}
    (inc : Incident (augmented es) (.inr v) x w y) :
    w = 0 ∧ x = y := by
  obtain ⟨e, read, weight, sides⟩ := inc
  change some ⟨v,v,0⟩ = some e at read
  cases Option.some.inj read
  rcases sides with ⟨hx,hy⟩ | ⟨hy,hx⟩
  all_goals exact ⟨weight.symm, hx.symm.trans hy⟩

theorem original_of_augmented {es : Edges n m} {s v : Fin n} {d : ℝ≥0}
    (walk : OriginalWalk (augmented es) s v d) : OriginalWalk (OriginalSSSP.Graph es) s v d := by
  induction walk with
  | nil => exact .nil
  | @snoc x y p w id _ step _ ih =>
    cases id with
    | inl i => exact .snoc ih (numbered_incidence_iff.mp step) trivial
    | inr r =>
      obtain ⟨rfl, rfl⟩ := turn_incidence step
      simpa only [Hardening.Length.add_zero] using ih

theorem augmented_of_original {es : Edges n m} {s v : Fin n} {d : ℝ≥0}
    (walk : OriginalWalk (OriginalSSSP.Graph es) s v d) : OriginalWalk (augmented es) s v d := by
  induction walk with
  | nil => exact .nil
  | snoc _ step _ ih => exact .snoc ih (numbered_incidence_iff.mpr step) trivial

theorem augmented_distance_iff {es : Edges n m} {s v : Fin n} {d : ℝ≥0} :
    IsDistance (augmented es) s v d ↔ IsDistance (OriginalSSSP.Graph es) s v d :=
  ⟨fun h => ⟨original_of_augmented h.1, fun w p => h.2 w (augmented_of_original p)⟩,
    fun h => ⟨augmented_of_original h.1, fun w p => h.2 w (original_of_augmented p)⟩⟩

def arcWeight (es : Edges n m) (a : Arc n m) : ℝ≥0 :=
  match a.id with
  | some i => (es.get i).weight
  | none => 0

def augmentedId (a : Arc n m) : Fin m ⊕ Fin n :=
  match a.id with
  | some i => .inl i
  | none => .inr a.tail.site

theorem advance_site (g : Mesh n) (isMacro : Bool) (c d : Copy n) (y : Fin n)
    (hit : LocalCopies.advance g isMacro c y = some d) : d.site = y := by
  unfold LocalCopies.advance at hit
  split at hit
  · split at hit
    · exact congrArg Copy.site (Option.some.inj hit).symm
    · dsimp only at hit
      split at hit
      · exact congrArg Copy.site (Option.some.inj hit).symm
      · contradiction
  · contradiction

private theorem scatter_spec {g : Mesh n} {mac : Fin m → Bool} {i : Fin m}
    {x y : Fin n} {a : Arc n m} (mem : a ∈ LocalCopies.scatter g mac i x y) :
    a.id = some i ∧ a.tail.site = x ∧ a.head.site = y := by
  obtain ⟨c, hc, hit⟩ := List.mem_filterMap.mp mem
  cases h : LocalCopies.advance g (mac i) c y with
  | none => simp [h] at hit
  | some d =>
    have eq : (⟨c, some i, d⟩ : Arc n m) = a := by simpa [h] using hit
    subst a
    exact ⟨rfl, (LocalCopies.copies_mem _ _).mp hc, advance_site g (mac i) c d y h⟩

private theorem switch_spec {g : Mesh n} {a : Arc n m} (mem : a ∈ LocalCopies.switches g) :
    a.id = none ∧ a.tail.site = a.head.site := by
  obtain ⟨x, _, hit⟩ := List.mem_flatMap.mp mem
  obtain ⟨c, hc, hit⟩ := List.mem_filterMap.mp hit
  split at hit
  · have eq := Option.some.inj hit
    subst a
    exact ⟨rfl, (LocalCopies.copies_mem _ _).mp hc⟩
  · contradiction

/-- The native arc compiler keeps the actual original edge ID on a physical
row and uses a same-site zero loop only on a phase-change row. -/
theorem actual_arc {es : Edges n m} {g : Mesh n} {mac : Fin m → Bool} {a : Arc n m}
    (mem : a ∈ arcs es g mac) :
    Incident (augmented es) (augmentedId a) a.tail.site (arcWeight es a) a.head.site := by
  rcases List.mem_append.mp mem with physical | turn
  · obtain ⟨i, _, hit⟩ := List.mem_flatMap.mp physical
    rcases List.mem_append.mp hit with forward | backward
    · obtain ⟨named, tail, head⟩ := scatter_spec forward
      simp only [augmentedId, arcWeight, named]
      exact numbered_incidence_iff.mpr ⟨es.get i, rfl, rfl, Or.inl ⟨tail.symm, head.symm⟩⟩
    · obtain ⟨named, tail, head⟩ := scatter_spec backward
      simp only [augmentedId, arcWeight, named]
      exact numbered_incidence_iff.mpr ⟨es.get i, rfl, rfl, Or.inr ⟨head.symm, tail.symm⟩⟩
  · obtain ⟨unnamed, same⟩ := switch_spec turn
    simp only [augmentedId, arcWeight, unnamed]
    exact ⟨⟨a.tail.site, a.tail.site, 0⟩, rfl, rfl, Or.inl ⟨rfl, same⟩⟩

abbrev Rows (n : Nat) := Vector (List (Copy n × ℝ≥0)) (4 * n)

def push (es : Edges n m) (table : Rows n) (a : Arc n m) : Rows n :=
  let i := index a.tail
  table.set i.val ((a.head, arcWeight es a) :: table.get i) i.isLt

theorem push_get (es : Edges n m) (table : Rows n) (a : Arc n m) (c : Copy n) :
    (push es table a).get (index c) =
      if a.tail = c then (a.head, arcWeight es a) :: table.get (index c)
      else table.get (index c) := by
  by_cases eq : a.tail = c
  · subst c
    simp only [ite_true]
    exact Vector.getElem_set_self _
  · rw [ite_eq_right eq]
    have ne : (index a.tail).val ≠ (index c).val := fun h => eq (index_injective (Fin.ext h))
    exact Vector.getElem_set_ne (index a.tail).isLt (index c).isLt ne

def table (es : Edges n m) (g : Mesh n) (mac : Fin m → Bool) : Rows n :=
  (arcs es g mac).foldl (push es) (Vector.replicate (4 * n) [])

def internal (es : Edges n m) (g : Mesh n) (mac : Fin m → Bool) : Copy n → List (Copy n × ℝ≥0) :=
  let indexed := table es g mac
  fun x => indexed.get (index x)

theorem internal_iff (es : Edges n m) (g : Mesh n) (mac : Fin m → Bool)
    (x y : Copy n) (w : ℝ≥0) :
    (y, w) ∈ internal es g mac x ↔
      ∃ a ∈ arcs es g mac, a.tail = x ∧ a.head = y ∧ arcWeight es a = w := by
  have fold_membership (stream : List (Arc n m)) (start : Rows n) :
      (y, w) ∈ (stream.foldl (push es) start).get (index x) ↔
        (y, w) ∈ start.get (index x) ∨
          ∃ a ∈ stream, a.tail = x ∧ a.head = y ∧ arcWeight es a = w := by
    induction stream generalizing start with
    | nil => simp
    | cons first rest ih =>
      rw [List.foldl_cons, ih, push_get]
      by_cases eq : first.tail = x
      · simp only [eq, ite_true, List.mem_cons, Prod.mk.injEq]
        constructor
        · rintro ((head | old) | ⟨a, member, same⟩)
          · exact .inr ⟨first, .inl rfl, eq, head.1.symm, head.2.symm⟩
          · exact .inl old
          · exact .inr ⟨a, .inr member, same⟩
        · rintro (old | ⟨a, rfl | member, tail, head, price⟩)
          · exact .inl (.inr old)
          · exact .inl (.inl ⟨head.symm, price.symm⟩)
          · exact .inr ⟨a, member, tail, head, price⟩
      · simp only [eq, ite_false, List.mem_cons]
        constructor
        · rintro (old | ⟨a, member, same⟩)
          · exact .inl old
          · exact .inr ⟨a, .inr member, same⟩
        · rintro (old | ⟨a, rfl | member, tail, head, price⟩)
          · exact .inl old
          · exact (eq tail).elim
          · exact .inr ⟨a, member, tail, head, price⟩
  have empty :
      (Vector.replicate (4 * n) ([] : List (Copy n × ℝ≥0))).get (index x) = [] :=
    Vector.getElem_replicate (index x).isLt
  simpa only [internal, table, empty, List.not_mem_nil, false_or]
    using fold_membership (arcs es g mac) (Vector.replicate (4 * n) [])

theorem actual_internal (es : Edges n m) (g : Mesh n) (mac : Fin m → Bool)
    (x y : Copy n) (w : ℝ≥0) (mem : (y,w) ∈ internal es g mac x) :
    ∃ i, Incident (augmented es) i x.site w y.site := by
  obtain ⟨a,ha,rfl,rfl,rfl⟩ := (internal_iff es g mac x y w).mp mem
  exact ⟨augmentedId a, actual_arc ha⟩

/-- The physical callback's raw rows come directly from the numbered mesh.
Business rows use the same copy addresses and the same augmented incidence
type; no predicate over possible raw destinations is supplied. -/
def rows (es : Edges n m) (g : Mesh n) (mac : Fin m → Bool)
    (business : List (PhysicalBusiness.Batch (augmented es) (Copy.site (n := n)))) :
    GraphRows (augmented es) (Copy.site (n := n)) :=
  let indexed := table es g mac
  ⟨tickets n, (fun x => indexed.get (index x)), actual_internal es g mac, business⟩

/-- A path in the exact row lists read during raw retirement. -/
inductive RowWalk (es : Edges n m) (g : Mesh n) (mac : Fin m → Bool) (start : Copy n) :
    Copy n → ℝ≥0 → Prop where
  | nil : RowWalk es g mac start start 0
  | snoc {x y p w} : RowWalk es g mac start x p → (y, w) ∈ internal es g mac x →
      RowWalk es g mac start y (p + w)

def cost (es : Edges n m) (ids : List (Fin m)) : ℝ≥0 :=
  (ids.map (fun i => (es.get i).weight)).sum

theorem lift_registered {es : Edges n m} {g : Mesh n} {mac : Fin m → Bool} {x y : Copy n}
    {ids : List (Fin m)} (lift : LocalWords.Lift es g mac x y ids) :
    RowWalk es g mac x y (cost es ids) := by
  induction lift with
  | nil => exact .nil
  | @row a b id before _ mem ih =>
    rw [show cost es (before ++ [id]) = cost es before + (es.get id).weight by simp [cost]]
    exact .snoc ih ((internal_iff es g mac a b _).mpr
      ⟨⟨a, some id, b⟩, List.mem_append.mpr (.inl mem), rfl, rfl, rfl⟩)
  | @turn a b before _ mem ih =>
    have turn : (b, 0) ∈ internal es g mac a := (internal_iff es g mac a b 0).mpr
      ⟨⟨a, none, b⟩, List.mem_append.mpr (.inr mem), rfl, rfl, rfl⟩
    simpa only [add_zero] using RowWalk.snoc ih turn

theorem RowWalk.augmented {es : Edges n m} {g : Mesh n} {mac : Fin m → Bool}
    {x y : Copy n} {d : ℝ≥0} (p : RowWalk es g mac x y d) :
    OriginalWalk (ExecutionBridge.augmented es) x.site y.site d := by
  induction p with
  | nil => exact .nil
  | snoc _ mem ih =>
    obtain ⟨id, e⟩ := actual_internal es g mac _ _ _ mem
    exact .snoc ih e trivial

theorem RowWalk.original {es : Edges n m} {g : Mesh n} {mac : Fin m → Bool}
    {x y : Copy n} {d : ℝ≥0} (p : RowWalk es g mac x y d) :
    OriginalWalk (OriginalSSSP.Graph es) x.site y.site d := original_of_augmented p.augmented

/-- Exact distance where reachable. The zero extension is used only for
lower-bound proofs. The actual bank always uses `none` when unwritten. -/
def truth (es : Edges n m) (s : Fin n) (c : Copy n) : ℝ≥0 :=
  (OriginalSSSP.labels es s c.site).getD 0

theorem truth_source (es : Edges n m) (s : Fin n) : truth es s (LocalCopies.native s .inward) = 0 := by
  change (OriginalSSSP.labels es s s).getD 0 = 0
  rw [OriginalSSSP.source_label, Option.getD_some]

theorem augmented_bellman (es : Edges n m) (s : Fin n) {id : Fin m ⊕ Fin n} {x y : Copy n}
    {w : ℝ≥0} (inc : Incident (augmented es) id x.site w y.site) :
    truth es s y ≤ truth es s x + w := by
  cases id with
  | inl id =>
    have edge := numbered_incidence_iff.mp inc
    unfold truth
    cases hx : OriginalSSSP.labels es s x.site with
    | none =>
      cases hy : OriginalSSSP.labels es s y.site with
      | none => exact zero_le
      | some q =>
        obtain ⟨p, hp, _⟩ := OriginalSSSP.bellman edge.reverse hy
        rw [hx] at hp
        contradiction
    | some q =>
      obtain ⟨p, hp, bound⟩ := OriginalSSSP.bellman edge hx
      rw [hp]
      exact bound
  | inr id =>
    obtain ⟨rfl, eq⟩ := turn_incidence inc
    unfold truth
    rw [eq, add_zero]

theorem row_bellman (es : Edges n m) (g : Mesh n) (mac : Fin m → Bool) (s : Fin n)
    (x y : Copy n) (w : ℝ≥0) (mem : (y, w) ∈ internal es g mac x) :
    truth es s y ≤ truth es s x + w := by
  obtain ⟨id, inc⟩ := actual_internal es g mac x y w mem
  exact augmented_bellman es s inc

/-- A tight dependency names an actual registered bank row with two finite
original labels. Unreachable zero placeholders create no dependencies. -/
def Tight (es : Edges n m) (g : Mesh n) (mac : Fin m → Bool) (s : Fin n)
    (x : Copy n) (w : ℝ≥0) (y : Copy n) : Prop :=
  (y, w) ∈ internal es g mac x ∧
    ∃ d, OriginalSSSP.labels es s x.site = some d ∧ OriginalSSSP.labels es s y.site = some (d + w)

theorem Tight.exact {es : Edges n m} {g : Mesh n} {mac : Fin m → Bool} {s : Fin n}
    {x y : Copy n} {w : ℝ≥0} (leg : Tight es g mac s x w y) :
    truth es s x + w = truth es s y := by
  obtain ⟨_, d, hx, hy⟩ := leg
  simp only [truth, hx, hy, Option.getD_some]

theorem RowWalk.protected {es : Edges n m} {g : Mesh n} {mac : Fin m → Bool} {s : Fin n}
    {c : Copy n} {d : ℝ≥0} (p : RowWalk es g mac (LocalCopies.native s .inward) c d)
    (exactLabel : OriginalSSSP.labels es s c.site = some d) :
    RawRetirement.Protected (fun t => t = LocalCopies.native s .inward) (Tight es g mac s) c := by
  induction p with
  | nil => exact .entry rfl
  | @snoc x y q w before mem ih =>
    obtain ⟨dx, hx, leBefore⟩ := OriginalSSSP.reachable_label before.original
    have labelBefore : OriginalSSSP.labels es s x.site = some dx := hx
    have leArrival : q + w ≤ dx + w := by
      have bound := row_bellman es g mac s x y w mem
      simpa only [truth, labelBefore, exactLabel, Option.getD_some] using bound
    have eq : dx = q := le_antisymm leBefore ((add_le_add_iff_right w).mp leArrival)
    subst dx
    exact .step (ih hx) ⟨mem, q, hx, exactLabel⟩

private theorem word_append {es : Edges n m} {N : Nat} (w : OriginalLocal.Word es N)
    {i : Fin m} {v : Fin n} (inc : LocalArms.Uses es (w.sites (Fin.last N)) i v) :
    ∃ next : OriginalLocal.Word es (N + 1), next.sites 0 = w.sites 0 ∧
      next.sites (Fin.last (N + 1)) = v ∧
      List.ofFn next.ids = List.ofFn w.ids ++ [i] := by
  let sites : Fin (N + 2) → Fin n := Fin.snoc w.sites v
  let ids : Fin (N + 1) → Fin m := Fin.snoc w.ids i
  have atZero : (0 : Fin (N + 2)) = (0 : Fin (N + 1)).castSucc := rfl
  have occurs (j : Fin (N + 1)) : LocalArms.Uses es (sites j.castSucc) (ids j) (sites j.succ) := by
    refine Fin.lastCases ?_ (fun k => ?_) j
    · simpa only [sites, ids, Fin.succ_last, Fin.snoc_castSucc, Fin.snoc_last] using inc
    · have right : k.castSucc.succ = k.succ.castSucc := rfl
      simp only [sites, ids, right, Fin.snoc_castSucc]
      exact w.incident k
  refine ⟨⟨sites, ids, occurs⟩, ?_, ?_, ?_⟩
  · simp only [sites, atZero, Fin.snoc_castSucc]
  · simp only [sites, Fin.snoc_last]
  · rw [List.ofFn_succ']
    simp only [ids, Fin.snoc_last, Fin.snoc_castSucc, List.concat_eq_append]

theorem word_of_original {es : Edges n m} {s t : Fin n} {d : ℝ≥0}
    (p : OriginalWalk (OriginalSSSP.Graph es) s t d) :
    ∃ (N : Nat) (w : OriginalLocal.Word es N), w.sites 0 = s ∧ w.sites (Fin.last N) = t ∧
      cost es (List.ofFn w.ids) = d := by
  induction p with
  | nil =>
    exact ⟨0, ⟨fun _ => s, Fin.elim0, fun i => Fin.elim0 i⟩, rfl, rfl, rfl⟩
  | @snoc x y p len i _ inc _ ih =>
    obtain ⟨N, w, start, finish, oldCost⟩ := ih
    have lenEq : (es.get i).weight = len := by
      obtain ⟨e, reg, wt, _⟩ := inc
      exact (congrArg Edge.weight (Option.some.inj reg)).trans wt
    rw [← lenEq, ← finish] at inc
    obtain ⟨next, nextStart, nextEnd, ids⟩ := word_append w inc
    refine ⟨N + 1, next, nextStart.trans start, nextEnd, ?_⟩
    rw [ids, ← oldCost, ← lenEq]
    simp only [cost, List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons,
      List.sum_nil, add_zero]

theorem original_of_weighted {es : Edges n m} {s t : Fin n} {d : ℝ}
    (p : PathBound.Weighted (LocalArms.physical es) s t d) :
    ∃ q : ℝ≥0, (q : ℝ) = d ∧ OriginalWalk (OriginalSSSP.Graph es) s t q := by
  induction p with
  | nil => exact ⟨0, rfl, .nil⟩
  | cons head _ ih =>
    obtain ⟨i, phys, rfl⟩ := head
    obtain ⟨q, rfl, rest⟩ := ih
    refine ⟨(es.get i).weight + q, rfl, ?_⟩
    simpa only [Hardening.Length.zero_add] using
      OriginalOutput.Walk.append (.snoc .nil phys trivial) rest

theorem word_cast {es : Edges n m} {N : Nat} (w : OriginalLocal.Word es N) :
    (cost es (List.ofFn w.ids) : ℝ) = OriginalLocal.cost w := by
  simp only [cost, OriginalLocal.cost, NNReal.coe_list_sum, List.map_map, Function.comp_def]

/-- Every finite original distance has an exact path made of registered raw
rows, ending at a legal address of the original vertex. The existence proof
uses the original shortest walk as a witness and does not supply it to the
row compiler or the callback. -/
theorem reachable_registered {es : Edges n m} (marked : Fin n → Bool) (large : 2 ≤ n)
    {s t : Fin n} {d : ℝ≥0} (label : OriginalSSSP.labels es s t = some d) :
    let g := OriginalLocal.graph es marked
    let mac := LocalAdmission.macroRow es (OriginalLocal.forest es marked)
    ∃ c, c.site = t ∧ LocalCopies.legal g c ∧ RowWalk es g mac (LocalCopies.native s .inward) c d := by
  have exactDist := OriginalSSSP.exact_label label
  obtain ⟨N, w, start, finish, length⟩ := word_of_original exactDist.1
  have minimal (a : ℝ)
      (p : PathBound.Weighted (LocalArms.physical es) (w.sites 0) (w.sites (Fin.last N)) a) :
      OriginalLocal.cost w ≤ a := by
    obtain ⟨q, rfl, walk⟩ := original_of_weighted p
    rw [start, finish] at walk
    rw [← word_cast, length]
    exact_mod_cast exactDist.2 q walk
  obtain ⟨c, hc, legal, lift⟩ := OriginalLocal.named_shortest marked large w minimal
  refine ⟨c, hc.trans finish, legal, ?_⟩
  simpa only [start, length] using lift_registered lift


theorem truth_le_walk {es : Edges n m} {s : Fin n} {c : Copy n} {d : ℝ≥0}
    (p : OriginalWalk (OriginalSSSP.Graph es) s c.site d) : truth es s c ≤ d := by
  obtain ⟨q, hq, bound⟩ := OriginalSSSP.reachable_label p
  simpa only [truth, hq, Option.getD_some] using bound

def sourceOffers (s : Fin n) : List (Copy n × ℝ≥0) := [(LocalCopies.native s .inward, 0)]

/-- Each callback uses exactly its recorded incoming walks and its supplied
admission gate. Closure is checked against registered tight dependencies. -/
def CheckedCalendar (es : Edges n m) (g : Mesh n) (mac : Fin m → Bool) (s : Fin n)
    (events : List (RawRetirement.Event (Copy n) ℝ≥0)) : Prop :=
  ∀ e ∈ events,
    (∀ x z, (x, z) ∈ e.incoming → OriginalWalk (OriginalSSSP.Graph es) s x.site z) ∧
    (∀ {x w y}, Tight es g mac s x w y → RawRetirement.InCut e y (truth es s y) →
      RawRetirement.InCut e x (truth es s x)) ∧
    (∀ {x a z}, a ≤ z → RawRetirement.InCut e x z → RawRetirement.InCut e x a)

theorem CheckedCalendar.valid {es : Edges n m} {g : Mesh n} {mac : Fin m → Bool} {s : Fin n}
    {events : List (RawRetirement.Event (Copy n) ℝ≥0)}
    (cal : CheckedCalendar es g mac s events) {previous : List (Copy n × ℝ≥0)}
    (source : sourceOffers s ⊆ previous) :
    RawRetirement.ValidStream (fun t => t = LocalCopies.native s .inward)
      (Tight es g mac s) (truth es s) previous events := by
  induction events generalizing previous with
  | nil => trivial
  | cons e later ih =>
    obtain ⟨writes, closure, down⟩ := cal e (List.mem_cons_self ..)
    refine ⟨fun x z h => truth_le_walk (writes x z h), ?_, closure, down, ?_⟩
    · rintro _ rfl _
      rw [truth_source]
      exact List.mem_append_left _ (source (List.mem_cons_self ..))
    · exact ih (fun e h => cal e (List.mem_cons_of_mem _ h))
        (fun _ h => List.mem_append_left _ (source h))

theorem source_state (es : Edges n m) (g : Mesh n) (mac : Fin m → Bool) (s : Fin n) :
    RawRetirement.PhysicalState (RawRetirement.initial (sourceOffers s)) (sourceOffers s)
      (fun t => t = LocalCopies.native s .inward) (Tight es g mac s) (truth es s) := by
  have ready : RawRetirement.ReadyState (RawRetirement.initial (sourceOffers s))
      (fun t => t = LocalCopies.native s .inward) (Tight es g mac s) (truth es s) (fun _ _ => True) := by
    refine RawRetirement.initial_state (sourceOffers s) ?_ ?_ (fun h => h.exact) (by tauto) (by tauto)
    · intro x z mem
      obtain ⟨rfl, rfl⟩ : x = LocalCopies.native s .inward ∧ z = 0 := by simpa [sourceOffers] using mem
      rw [truth_source]
    · rintro _ rfl _
      rw [truth_source]
      exact List.mem_cons_self ..
  refine ⟨ready.feasible, ready.previous, ready.relaxed, ?_⟩
  intro i z h
  simpa only [RawRetirement.initial, Hardening.Length.zero_add] using
    RawRetirement.covers_all_rows (fun _ : Copy n => none) (0 : ℝ≥0) (sourceOffers s) h

def execute (es : Edges n m) (g : Mesh n) (mac : Fin m → Bool) (s : Fin n)
    (events : List (RawRetirement.Event (Copy n) ℝ≥0)) :=
  let compiled := rows es g mac []
  RawRetirement.stream compiled.internal compiled.tickets events (RawRetirement.initial (sourceOffers s))

theorem execute_protected {es : Edges n m} {g : Mesh n} {mac : Fin m → Bool} {s : Fin n}
    {events : List (RawRetirement.Event (Copy n) ℝ≥0)} (cal : CheckedCalendar es g mac s events)
    {e out} (observed : (e, out) ∈ execute es g mac s events) :
    RawRetirement.Postcondition (fun t => t = LocalCopies.native s .inward) (Tight es g mac s)
      (truth es s) e out := by
  exact RawRetirement.stream_correct (fun h₁ h₂ => le_antisymm h₁ h₂) (tickets n)
    (fun x _ => ticket_complete x) (internal es g mac) (fun h => h.1) (row_bellman es g mac s)
    (fun h => h.exact) events _ _ (source_state es g mac s) (cal.valid (List.Subset.refl _)) e out observed

/-- A chronological receipt is exact when the calendar admits a legal
endpoint of an original shortest row path. No shortest path or exact
intermediate price is supplied to the physical bank. -/
theorem reachable_receipt {es : Edges n m} (marked : Fin n → Bool) (large : 2 ≤ n)
    {s t : Fin n} {d : ℝ≥0} (label : OriginalSSSP.labels es s t = some d)
    {events : List (RawRetirement.Event (Copy n) ℝ≥0)} {e out}
    (cal : CheckedCalendar es (OriginalLocal.graph es marked)
      (LocalAdmission.macroRow es (OriginalLocal.forest es marked)) s events)
    (observed : (e, out) ∈ execute es (OriginalLocal.graph es marked)
      (LocalAdmission.macroRow es (OriginalLocal.forest es marked)) s events)
    (due : ∀ c, c.site = t → LocalCopies.legal (OriginalLocal.graph es marked) c →
      RawRetirement.InCut e c d) :
    ∃ c, c.site = t ∧ LocalCopies.legal (OriginalLocal.graph es marked) c ∧ out.done c = some d := by
  obtain ⟨c, same, legal, path⟩ := reachable_registered marked large label
  have hc : OriginalSSSP.labels es s c.site = some d := same ▸ label
  have exactPrice : truth es s c = d := by simp only [truth, hc, Option.getD_some]
  refine ⟨c, same, legal, ?_⟩
  rw [← exactPrice]
  exact (execute_protected cal observed).2 (path.protected hc) (exactPrice ▸ due c same legal)


local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock

theorem feasible_augmented_iff {es : Edges n m} {s : Fin n} {slots : Copy n → Option ℝ≥0} :
    Feasible (augmented es) s Copy.site slots ↔ Feasible (OriginalSSSP.Graph es) s Copy.site slots :=
  ⟨fun h i z read => original_of_augmented (h i z read),
    fun h i z read => augmented_of_original (h i z read)⟩

theorem sound_augmented_iff {es : Edges n m} {s : Fin n} {b : PhysicalBusiness.Body (Copy n)} :
    PhysicalBusiness.Sound (augmented es) s Copy.site b ↔
      PhysicalBusiness.Sound (OriginalSSSP.Graph es) s Copy.site b := by
  simp only [PhysicalBusiness.Sound, PhysicalBusiness.BankSound, feasible_augmented_iff]

/-- Bank, direct, and exterior slots of the real callback all project to
walks of the same length in the input edge vector. -/
theorem perform_sound {es : Edges n m} {g : Mesh n} {mac : Fin m → Bool} {s : Fin n}
    (business : List (PhysicalBusiness.Batch (augmented es) (Copy.site (n := n))))
    (gate : ProxyCalendar.Fire → Copy n → ℝ≥0 → Bool)
    (front : ProxyCalendar.Fire → ProxyCalendar.Fire → NativeCuts.Cut ℝ)
    (fire : ProxyCalendar.Fire) (old : PhysicalBusiness.Body (Copy n))
    (sound : PhysicalBusiness.Sound (OriginalSSSP.Graph es) s Copy.site old) :
    PhysicalBusiness.Sound (OriginalSSSP.Graph es) s Copy.site
      ((rows es g mac business).perform gate front fire old).1 :=
  sound_augmented_iff.mp ((rows es g mac business).sound gate front fire old (sound_augmented_iff.mpr sound))

theorem passive_protected {es : Edges n m} {g : Mesh n} {mac : Fin m → Bool} {s : Fin n}
    (business : List (PhysicalBusiness.Batch (augmented es) (Copy.site (n := n))))
    (gate : ProxyCalendar.Fire → Copy n → ℝ≥0 → Bool) (fire : ProxyCalendar.Fire)
    (old : PhysicalBusiness.Body (Copy n))
    (ready : RawRetirement.ReadyState old.bank (fun t => t = LocalCopies.native s .inward)
      (Tight es g mac s) (truth es s) (fun x z => gate fire x z = true)) :
    let retired := ((rows es g mac business).passive gate fire old).bank.done
    (∀ {v z}, RawRetirement.Protected (fun t => t = LocalCopies.native s .inward) (Tight es g mac s) v →
      retired v = some z → z = truth es s v) ∧
    (∀ {v}, RawRetirement.Protected (fun t => t = LocalCopies.native s .inward) (Tight es g mac s) v →
      gate fire v (truth es s v) = true → retired v = some (truth es s v)) := by
  exact RawRetirement.callback_exact (fun h₁ h₂ => le_antisymm h₁ h₂) (tickets n)
    (fun v _ => ticket_complete v) (internal es g mac) (fun h => h.1) (row_bellman es g mac s) ready

/-- The actual tagged root cut is downward closed when ticket coordinates
are isotone in their physical price. Earlier-root tickets are immediate. -/
theorem gate_down {A : Type*} (ports : ClosedPhysicalRoot.Ports A (Copy n))
    (cuts : A → NativeCuts.Cut ℝ) (fire : ProxyCalendar.Fire)
    (monotone : ∀ x, Monotone (ports.adjust x)) {x : Copy n} {a z : ℝ≥0}
    (le : a ≤ z) (inside : ClosedPhysicalRoot.gate ports cuts fire x z = true) :
    ClosedPhysicalRoot.gate ports cuts fire x a = true := by
  classical
  unfold ClosedPhysicalRoot.gate at inside ⊢
  obtain passed | ⟨root, point⟩ := of_decide_eq_true inside
  · exact decide_eq_true (.inl passed)
  · exact decide_eq_true (.inr ⟨root, (cuts (ports.ticket x)).downward (monotone x le) point⟩)

/-- At the literal snapshot produced by a closed-root callback, every due
original shortest path has an exact retired address. The pre-callback state
records the source write and previously relaxed dependencies. -/
theorem closed_work_receipt {A : Type*} [DecidableEq A] {es : Edges n m}
    (marked : Fin n → Bool) (large : 2 ≤ n) {s t : Fin n} {d : ℝ≥0}
    (label : OriginalSSSP.labels es s t = some d)
    (business : List (PhysicalBusiness.Batch (augmented es) (Copy.site (n := n))))
    (ports : ClosedPhysicalRoot.Ports A (Copy n)) (cuts : A → NativeCuts.Cut ℝ)
    (a : A) (key : ℝ) (before : ClosedPhysicalRoot.Book A (Copy n))
    (writes : List (Copy n × ℝ≥0))
    (state : RawRetirement.PhysicalState before.physical.bank writes
      (fun x => x = LocalCopies.native s .inward)
      (Tight es (OriginalLocal.graph es marked) (LocalAdmission.macroRow es (OriginalLocal.forest es marked)) s)
      (truth es s))
    (registered : (LocalCopies.native s .inward, 0) ∈ writes)
    (adjust : ∀ x, Monotone (ports.adjust x))
    (closure : ∀ {x w y},
      Tight es (OriginalLocal.graph es marked) (LocalAdmission.macroRow es (OriginalLocal.forest es marked)) s x w y →
      ClosedPhysicalRoot.gate ports cuts (ClosedPhysicalRoot.event ports a key before.next) y (truth es s y) = true →
      ClosedPhysicalRoot.gate ports cuts (ClosedPhysicalRoot.event ports a key before.next) x (truth es s x) = true)
    (due : ∀ c, c.site = t → LocalCopies.legal (OriginalLocal.graph es marked) c →
      ClosedPhysicalRoot.gate ports cuts (ClosedPhysicalRoot.event ports a key before.next) c d = true) :
    let fire := ClosedPhysicalRoot.event ports a key before.next
    let compiled := rows es (OriginalLocal.graph es marked)
      (LocalAdmission.macroRow es (OriginalLocal.forest es marked)) business
    let after := (ClosedPhysicalRoot.work ports compiled cuts a key before).1
    ∃ c snapshot, c.site = t ∧ LocalCopies.legal (OriginalLocal.graph es marked) c ∧
      (fire, snapshot) ∈ after.samples ∧ snapshot.bank.done c = some d := by
  let fire := ClosedPhysicalRoot.event ports a key before.next
  let gate := ClosedPhysicalRoot.gate ports cuts
  let g := OriginalLocal.graph es marked
  let mac := LocalAdmission.macroRow es (OriginalLocal.forest es marked)
  let snap := (rows es g mac business).passive gate fire before.physical
  have ready : RawRetirement.ReadyState before.physical.bank (fun x => x = LocalCopies.native s .inward)
      (Tight es g mac s) (truth es s) (fun x z => gate fire x z = true) :=
    ⟨state.feasible, state.exactDone, by
      rintro _ rfl _ _
      rw [truth_source]
      exact state.retained registered,
      state.relaxed, (fun h => h.exact), closure, gate_down ports cuts fire adjust⟩
  obtain ⟨c, site, legal, path⟩ := reachable_registered marked large label
  have hc : OriginalSSSP.labels es s c.site = some d := site ▸ label
  have exactPrice : truth es s c = d := by simp only [truth, hc, Option.getD_some]
  refine ⟨c, snap, site, legal, List.mem_cons_self .., ?_⟩
  rw [← exactPrice]
  exact (passive_protected business gate fire before.physical ready).2 (path.protected hc)
    (exactPrice ▸ due c site legal)


private theorem rows_keep_done {T V Id : Type*} [DecidableEq T]
    {graph : Graph V ℝ≥0 Id} {point : T → V} {x : T}
    (z : ℝ≥0) (front : ProxyCalendar.Fire → NativeCuts.Cut ℝ)
    (items : List (PhysicalBusiness.Row graph point x))
    (acc : PhysicalBusiness.Body T × List ScalarExecution.Proposal) :
    (items.foldl (fun a r => PhysicalBusiness.row z front r a) acc).1.bank.done = acc.1.bank.done := by
  induction items generalizing acc with
  | nil => rfl
  | cons r rest ih =>
    rw [List.foldl_cons, ih]
    cases r with
    | physical y id w inc order => cases order <;> rfl
    | scalar | hostWake => rfl

private theorem batches_keep_done {T V Id : Type*} [DecidableEq T]
    {graph : Graph V ℝ≥0 Id} {point : T → V}
    (fire : ProxyCalendar.Fire) (snapshot : PhysicalBusiness.Body T)
    (front : ProxyCalendar.Fire → NativeCuts.Cut ℝ) (batches : List (PhysicalBusiness.Batch graph point))
    (acc : PhysicalBusiness.Body T × List ScalarExecution.Proposal) :
    (batches.foldl (PhysicalBusiness.send fire snapshot front) acc).1.bank.done = acc.1.bank.done := by
  induction batches generalizing acc with
  | nil => rfl
  | cons b later ih =>
    rw [List.foldl_cons, ih]
    unfold PhysicalBusiness.send
    cases PhysicalBusiness.source b fire snapshot acc.1 with
    | none => rfl
    | some picked =>
      obtain ⟨z, flags⟩ := picked
      exact rows_keep_done z front b.rows ({acc.1 with spent := flags}, acc.2)

/-- The actual business phase preserves all tight relaxations and retained
entry writes from the passive phase. Price feasibility follows by projecting
physical walks for every new business write onto the input graph. -/
theorem perform_state {es : Edges n m} {g : Mesh n} {mac : Fin m → Bool} {s : Fin n}
    (business : List (PhysicalBusiness.Batch (augmented es) (Copy.site (n := n))))
    (gate : ProxyCalendar.Fire → Copy n → ℝ≥0 → Bool)
    (front : ProxyCalendar.Fire → ProxyCalendar.Fire → NativeCuts.Cut ℝ)
    (fire : ProxyCalendar.Fire) (old : PhysicalBusiness.Body (Copy n))
    (sound : PhysicalBusiness.Sound (OriginalSSSP.Graph es) s Copy.site old)
    {seeds : Copy n → Prop} {writes : List (Copy n × ℝ≥0)}
    (st : RawRetirement.PhysicalState old.bank writes seeds (Tight es g mac s) (truth es s))
    (released : ∀ i, seeds i → gate fire i (truth es s i) = true → (i, truth es s i) ∈ writes)
    (closure : ∀ {u w v}, Tight es g mac s u w v → gate fire v (truth es s v) = true →
      gate fire u (truth es s u) = true)
    (down : ∀ {i a z}, a ≤ z → gate fire i z = true → gate fire i a = true) :
    RawRetirement.PhysicalState ((rows es g mac business).perform gate front fire old).1.bank
      writes seeds (Tight es g mac s) (truth es s) := by
  let compiled := rows es g mac business
  let snap := compiled.passive gate fire old
  let after := (compiled.perform gate front fire old).1
  have ready : RawRetirement.ReadyState old.bank seeds (Tight es g mac s) (truth es s)
      (fun x z => gate fire x z = true) :=
    ⟨st.feasible, st.exactDone, fun {i} seed due _ => st.retained (released i seed due),
      st.relaxed, (fun h => h.exact), closure, down⟩
  have passive : RawRetirement.ReadyState snap.bank seeds (Tight es g mac s) (truth es s)
      (fun x z => gate fire x z = true) :=
    RawRetirement.run_preserves (fun a b => le_antisymm a b) (tickets n) (fun x _ => ticket_complete x)
      (internal es g mac) (fun h => h.1) (row_bellman es g mac s) (tickets n).length old.bank ready
  have doneKept : after.bank.done = snap.bank.done := batches_keep_done fire snap (front fire) business (snap, [])
  have keepRaw (i : Copy n) (z : ℝ≥0) (h : RawRetirement.Covers (snap.bank.raw i) z) :
      RawRetirement.Covers (after.bank.raw i) z :=
    ExteriorWrites.sends_keep fire snap (front fire) business (snap, []) i .receipt z h
  have valid := perform_sound (es := es) (g := g) (mac := mac) business gate front fire old sound
  refine ⟨fun h => truth_le_walk (valid.1.1 _ _ h), ?_, ?_, ?_⟩
  · intro i z path retirement
    change after.bank.done i = some z at retirement
    rw [doneKept] at retirement
    exact passive.previous path retirement
  · intro u v z w leg done live
    change after.bank.done u = some z at done
    change after.bank.done v = none at live
    rw [doneKept] at done live
    exact keepRaw v _ (passive.relaxed leg done live)
  · intro i z wrote
    exact keepRaw i z (RawRetirement.run_keeps (fun x p => gate fire x p = true) (internal es g mac)
      (tickets n) (tickets n).length old.bank (st.retained wrote))


open ProxyCalendar.ObservedForest (Cursor barrier)

theorem gate_spec {A : Type*} (ports : ClosedPhysicalRoot.Ports A (Copy n))
    (cuts : A → NativeCuts.Cut ℝ) (fire : ProxyCalendar.Fire) (x : Copy n) (d : ℝ≥0) :
    ClosedPhysicalRoot.gate ports cuts fire x d = true ↔
    ports.ticketRoot x < ports.root ∨
      (ports.ticketRoot x = ports.root ∧ (cuts (ports.ticket x)).Admits (ports.adjust x d)) := by
  classical
  unfold ClosedPhysicalRoot.gate
  exact decide_eq_true_iff

/-- At the actual closed-root gate, an earlier-root selected predecessor
is available immediately. A same-root predecessor is available from one
paid static barrier and the native observer's enclosing slice stack. -/
theorem gate_predecessor_of_cursor {A : Type*} (ports : ClosedPhysicalRoot.Ports A (Copy n))
    (cuts : A → NativeCuts.Cut ℝ) (fire : ProxyCalendar.Fire)
    {tree : MarkTree.Tree ℝ} {lo hi : NativeCuts.Cut ℝ} (cursor : Cursor fire.key tree lo hi)
    (good : ProxyCalendar.ObservedForest.Nonnegative tree) (site : Copy n → MarkTree.Site tree)
    {x y : Copy n} {dx dy : ℝ≥0}
    (geometry : ports.ticketRoot x < ports.ticketRoot y ∨
      (ports.ticketRoot x = ports.ticketRoot y ∧
        (ports.ticketRoot y = ports.root →
          cuts (ports.ticket x) = cursor.cut (site x) ∧ cuts (ports.ticket y) = cursor.cut (site y) ∧
          ports.adjust x dx + barrier (site x) (site y) ≤ ports.adjust y dy)))
    (due : ClosedPhysicalRoot.gate ports cuts fire y dy = true) :
    ClosedPhysicalRoot.gate ports cuts fire x dx = true := by
  apply (gate_spec ports cuts fire _ _).mpr
  rcases (gate_spec ports cuts fire _ _).mp due with earlier | ⟨current, inside⟩
  · exact .inl (geometry.elim (fun before => before.trans earlier) (fun h => h.1.trans_lt earlier))
  · rcases geometry with before | ⟨same, assigned⟩
    · exact .inl (before.trans_eq current)
    · obtain ⟨sourceCut, targetCut, paid⟩ := assigned current
      rw [targetCut] at inside
      refine .inr ⟨same.trans current, ?_⟩
      rw [sourceCut]
      exact NativeCuts.predecessor_admission (cursor.legView good _ _ _ _ paid) inside

/-- The actual owner radii are stable across an original edge: a radius
can only exceed its neighbor's radius when it is bounded by that edge. -/
theorem radius_max {es : Edges n m} (marked : Fin n → Bool) {i : Fin m} {x y : Fin n} {w : ℝ≥0}
    (inc : Incident (OriginalSSSP.Graph es) i x w y) :
    (OriginalLocal.graph es marked).radius x ≤ max (w : ℝ) ((OriginalLocal.graph es marked).radius y) := by
  let f := OriginalLocal.forest es marked
  let arm := LocalArms.data es f y
  have eq : (es.get i).weight = w := by
    obtain ⟨e, read, weight, _⟩ := inc
    exact (congrArg Edge.weight (Option.some.inj read)).trans weight
  have numbered : LocalArms.Uses es x i y := by
    change Incident (OriginalSSSP.Graph es) i x (es.get i).weight y
    rw [eq]
    exact inc
  have edge : LocalArms.physical es x w y := ⟨i, numbered, congrArg NNReal.toReal eq⟩
  have proofArm : LocalArms.Arm f y arm := LocalArms.computed f y
  obtain ⟨owner, nonnegative, _, _⟩ := LocalArms.arm_properties proofArm
  have fromY := (LocalAdmission.arm_below proofArm).mono (fun ⟨p, e, bound⟩ =>
    (⟨p, e, bound.trans (le_max_right (w : ℝ) arm.radius)⟩ :
      Bottleneck.Below (LocalArms.physical es) (max (w : ℝ) arm.radius) _ _))
  have fromX := Bottleneck.Path.cons ⟨(w : ℝ), edge, le_max_left _ _⟩ fromY
  have bound := OwnerForest.minimal (OriginalLocal.covered es) marked x arm.owner
    (max (w : ℝ) arm.radius) owner (nonnegative.trans (le_max_right _ _)) fromX
  change (LocalArms.data es f x).radius ≤ max (w : ℝ) arm.radius
  exact bound

theorem row_radius_bounded {es : Edges n m} (marked : Fin n → Bool) {x y : Copy n} {w : ℝ≥0}
    (registered : (y, w) ∈ internal es (OriginalLocal.graph es marked)
      (LocalAdmission.macroRow es (OriginalLocal.forest es marked)) x) :
    let radius := (OriginalLocal.graph es marked).radius
    radius x.site ≤ radius y.site + w ∧ radius y.site ≤ radius x.site + w := by
  obtain ⟨id, inc⟩ := actual_internal es _ _ x y w registered
  cases id with
  | inl id =>
    have one := radius_max marked (numbered_incidence_iff.mp inc)
    have two := radius_max marked (numbered_incidence_iff.mp inc).reverse
    exact ⟨one.trans (max_le (le_add_of_nonneg_left ((OriginalLocal.graph es marked).nonnegative y.site))
        (le_add_of_nonneg_right w.coe_nonneg)),
      two.trans (max_le (le_add_of_nonneg_left ((OriginalLocal.graph es marked).nonnegative x.site))
        (le_add_of_nonneg_right w.coe_nonneg))⟩
  | inr id =>
    obtain ⟨rfl, eq⟩ := turn_incidence inc
    simp [eq]


def passivePrice (mesh : Mesh n) (envelope : Fin n → ℝ) (bottom : Copy n → ℝ)
    (x : Copy n) (d : ℝ≥0) : ℝ :=
  PhysicalPrices.passive d (mesh.radius x.site) (envelope x.site) (bottom x)

theorem passivePrice_mono (mesh : Mesh n) (envelope : Fin n → ℝ) (bottom : Copy n → ℝ) (x : Copy n) :
    Monotone (passivePrice mesh envelope bottom x) := by
  intro a z le
  change (a : ℝ) ≤ (z : ℝ) at le
  unfold passivePrice PhysicalPrices.passive
  linarith

/-- On a real tight compiled row, the unchanged-memory price budget is
sufficient for the actual static gate barrier. A nonrise can spend the
edge's entire physical weight. -/
theorem same_memory_paid {es : Edges n m} (marked : Fin n → Bool) (s : Fin n)
    (envelope : Fin n → ℝ) (bottom : Copy n → ℝ) (charge : ℝ) {x y : Copy n} {w : ℝ≥0}
    (leg : Tight es (OriginalLocal.graph es marked)
      (LocalAdmission.macroRow es (OriginalLocal.forest es marked)) s x w y)
    (fixed : bottom y = bottom x)
    (pair : PhysicalPrices.EnvelopePair ((OriginalLocal.graph es marked).radius x.site)
      ((OriginalLocal.graph es marked).radius y.site) (envelope x.site) (envelope y.site))
    (cost : charge ≤ 13 * ((w : ℝ) + (OriginalLocal.graph es marked).radius x.site -
        (OriginalLocal.graph es marked).radius y.site) / 16 ∨
      ((OriginalLocal.graph es marked).radius y.site ≤ (OriginalLocal.graph es marked).radius x.site ∧ charge ≤ w)) :
    passivePrice (OriginalLocal.graph es marked) envelope bottom x (truth es s x) + charge ≤
      passivePrice (OriginalLocal.graph es marked) envelope bottom y (truth es s y) := by
  obtain ⟨bound₁, bound₂⟩ := row_radius_bounded marked leg.1
  have dst := congrArg NNReal.toReal leg.exact
  rw [NNReal.coe_add] at dst
  have gain := PhysicalPrices.passive_same (d := (truth es s x : ℝ)) (m := bottom x) pair bound₂ bound₁
  unfold passivePrice
  rw [fixed, ← dst]
  rcases cost with same | ⟨decrease, edge⟩
  · linarith [gain.1]
  · linarith [gain.2 decrease]

/-- At a native short reset, the old memory pays up to one sixteenth of
its lower boundary for the static gate barrier. -/
theorem short_reset_paid {es : Edges n m} (marked : Fin n → Bool) (s : Fin n)
    (envelope : Fin n → ℝ) (bottom : Copy n → ℝ) (charge : ℝ) {x y : Copy n} {w : ℝ≥0}
    (leg : Tight es (OriginalLocal.graph es marked)
      (LocalAdmission.macroRow es (OriginalLocal.forest es marked)) s x w y)
    (pair : PhysicalPrices.EnvelopePair ((OriginalLocal.graph es marked).radius x.site)
      ((OriginalLocal.graph es marked).radius y.site) (envelope x.site) (envelope y.site))
    (native : bottom y ≤ (OriginalLocal.graph es marked).radius y.site)
    (reset : 2 * (OriginalLocal.graph es marked).radius y.site ≤ bottom x)
    (cost : charge ≤ bottom x / 16) :
    passivePrice (OriginalLocal.graph es marked) envelope bottom x (truth es s x) + charge ≤
      passivePrice (OriginalLocal.graph es marked) envelope bottom y (truth es s y) := by
  obtain ⟨bound₁, bound₂⟩ := row_radius_bounded marked leg.1
  have dst := congrArg NNReal.toReal leg.exact
  rw [NNReal.coe_add] at dst
  have gain := PhysicalPrices.passive_reset (d := (truth es s x : ℝ)) pair bound₂ bound₁ native reset
  unfold passivePrice
  rw [← dst]
  linarith

/-- A selected relation may use only some tight rows, allowing the gate
proof to pay for the protected paths without ordering zero-weight cycles. -/
theorem selected_gate_receipt {A : Type*} {es : Edges n m} {g : Mesh n} {mac : Fin m → Bool} {s : Fin n}
    (business : List (PhysicalBusiness.Batch (augmented es) (Copy.site (n := n))))
    (ports : ClosedPhysicalRoot.Ports A (Copy n)) (cuts : A → NativeCuts.Cut ℝ)
    (fire : ProxyCalendar.Fire) (old : PhysicalBusiness.Body (Copy n))
    {tree : MarkTree.Tree ℝ} {lo hi : NativeCuts.Cut ℝ} (cursor : Cursor fire.key tree lo hi)
    (good : ProxyCalendar.ObservedForest.Nonnegative tree) (site : Copy n → MarkTree.Site tree)
    {seeds : Copy n → Prop} {leg : Copy n → ℝ≥0 → Copy n → Prop} {writes : List (Copy n × ℝ≥0)}
    (physical : ∀ {x w y}, leg x w y → Tight es g mac s x w y)
    (st : RawRetirement.PhysicalState old.bank writes seeds leg (truth es s))
    (issued : ∀ i, seeds i → ClosedPhysicalRoot.gate ports cuts fire i (truth es s i) = true →
      (i, truth es s i) ∈ writes)
    (mono : ∀ x, Monotone (ports.adjust x))
    (links : ∀ {x w y}, leg x w y → ports.ticketRoot x < ports.ticketRoot y ∨
      (ports.ticketRoot x = ports.ticketRoot y ∧
        (ports.ticketRoot y = ports.root →
          cuts (ports.ticket x) = cursor.cut (site x) ∧ cuts (ports.ticket y) = cursor.cut (site y) ∧
          ports.adjust x (truth es s x) + barrier (site x) (site y) ≤ ports.adjust y (truth es s y))))
    {c : Copy n} (protectedPath : RawRetirement.Protected seeds leg c)
    (due : ClosedPhysicalRoot.gate ports cuts fire c (truth es s c) = true) :
    ((rows es g mac business).passive (ClosedPhysicalRoot.gate ports cuts) fire old).bank.done c =
      some (truth es s c) := by
  have ready : RawRetirement.ReadyState old.bank seeds leg (truth es s)
      (fun x z => ClosedPhysicalRoot.gate ports cuts fire x z = true) :=
    ⟨st.feasible, st.exactDone, fun {i} seed here _ => st.retained (issued i seed here), st.relaxed,
      (fun edge => (physical edge).exact),
      (fun edge => gate_predecessor_of_cursor ports cuts fire cursor good site (links edge)),
      gate_down ports cuts fire mono⟩
  exact (RawRetirement.callback_exact (fun h₁ h₂ => le_antisymm h₁ h₂) (tickets n)
    (fun v _ => ticket_complete v) (internal es g mac) (fun h => (physical h).1)
    (row_bellman es g mac s) ready).2 protectedPath due


/-- The real cross-root activation reads the direct sentinel bank and the
separately registered passive entry bank at the same new callback. -/
theorem cross_root_entry_registered {A T V Id : Type*} [DecidableEq A] [DecidableEq T]
    {graph : Graph V ℝ≥0 Id} {point : T → V} (registered : GraphRows graph point)
    (seeds : List Nat) (jobs : List (GraphForest.Root A T))
    (ordered : jobs.Pairwise (fun a b => a.ports.root < b.ports.root))
    (src : V) (source : T) (atSource : point source = src)
    (job : GraphForest.Root A T) (job_mem : job ∈ jobs) (a : A) (owned : job.sites.Owns a)
    (sender : ProxyCalendar.Fire) (handle : A) (snapshot : PhysicalBusiness.Body T)
    (event : (handle, sender) ∈ (GraphForest.run registered seeds jobs (GraphForest.initial source)).events)
    (seen : (sender, snapshot) ∈ (GraphForest.run registered seeds jobs (GraphForest.initial source)).samples)
    (batch : PhysicalBusiness.Batch graph point) (batch_mem : batch ∈ registered.batches)
    (z : ℝ≥0) (donor : ExteriorWrites.FixedSource batch sender snapshot z)
    (direct entry : T) (same : point direct = point entry) (id : Id) (w : ℝ≥0)
    (edge : Incident graph id (point batch.ticket) w (point direct))
    (target : ProxyCalendar.Fire) (phase : PhysicalBusiness.Phase)
    (scalar : PhysicalBusiness.Row.scalar direct id w edge target phase ∈ batch.rows)
    (writeDirect : PhysicalBusiness.Row.physical direct id w edge .direct ∈ batch.rows)
    (writeEntry : PhysicalBusiness.Row.physical entry id w (same ▸ edge) .receipt ∈ batch.rows)
    (targetTemplate : target = ClosedPhysicalRoot.event job.ports a target.key target.serial)
    (later : sender.root < target.root) (best : IsDistance graph src (point direct) (z + w)) :
    let out := GraphForest.run registered seeds jobs (GraphForest.initial source)
    ∃ f snap, (a, f) ∈ out.events ∧ (f, snap) ∈ out.samples ∧ f.address = target.address ∧
      f.kind = target.kind ∧ sender.serial < f.serial ∧ snap.direct direct = some (z + w) ∧
      snap.bank.raw entry = some (z + w) := by
  obtain ⟨f, snap, active, actual, address, kind, time, readDirect⟩ := EnteredRoles.cross_root
    registered seeds jobs ordered src source atSource job job_mem a owned sender handle snapshot
    event seen batch batch_mem z donor direct id w edge target phase scalar writeDirect targetTemplate later best
  have written : DirectReceipts.Written registered (sender, snapshot) entry .receipt (z + w) :=
    ⟨batch, batch_mem, z, donor, id, w, same ▸ edge, writeEntry, rfl⟩
  have readEntry := DirectReceipts.exact registered seeds jobs src source atSource (sender, snapshot) (f, snap)
    seen actual time entry .receipt (z + w) written (same ▸ best)
  exact ⟨f, snap, active, actual, address, kind, time, readDirect, readEntry⟩


/-- A reset to native memory erases the target debt. The radius and
budget variation then leave at least seven eighths of the base gain. -/
theorem native_reset_gain {es : Edges n m} (marked : Fin n → Bool) (s : Fin n)
    (envelope : Fin n → ℝ) (bottom : Copy n → ℝ) {x y : Copy n} {w : ℝ≥0}
    (leg : Tight es (OriginalLocal.graph es marked)
      (LocalAdmission.macroRow es (OriginalLocal.forest es marked)) s x w y)
    (pair : PhysicalPrices.EnvelopePair ((OriginalLocal.graph es marked).radius x.site)
      ((OriginalLocal.graph es marked).radius y.site) (envelope x.site) (envelope y.site))
    (native : bottom y ≤ (OriginalLocal.graph es marked).radius y.site) :
    (7/8 : ℝ) * ((w : ℝ) + (OriginalLocal.graph es marked).radius x.site -
      (OriginalLocal.graph es marked).radius y.site) ≤
      passivePrice (OriginalLocal.graph es marked) envelope bottom y (truth es s y) -
        passivePrice (OriginalLocal.graph es marked) envelope bottom x (truth es s x) := by
  obtain ⟨bound₁, bound₂⟩ := row_radius_bounded marked leg.1
  have dst := congrArg NNReal.toReal leg.exact
  rw [NNReal.coe_add] at dst
  have debt := PhysicalPrices.debt_nonneg (bottom x) ((OriginalLocal.graph es marked).radius x.site)
  unfold passivePrice PhysicalPrices.passive
  rw [← dst, PhysicalPrices.native_debt native]
  rcases le_total ((OriginalLocal.graph es marked).radius x.site) ((OriginalLocal.graph es marked).radius y.site)
    with rises | drops
  · have gain := (pair.1 rises).1
    linarith
  · have loss := (pair.2 drops).2
    linarith

/-- A long reset can pay any static obstacle at most twenty-one thirty-
seconds of its original edge weight. -/
theorem long_reset_paid {es : Edges n m} (marked : Fin n → Bool) (s : Fin n)
    (envelope : Fin n → ℝ) (bottom : Copy n → ℝ) (charge : ℝ) {x y : Copy n} {w : ℝ≥0}
    (leg : Tight es (OriginalLocal.graph es marked)
      (LocalAdmission.macroRow es (OriginalLocal.forest es marked)) s x w y)
    (pair : PhysicalPrices.EnvelopePair ((OriginalLocal.graph es marked).radius x.site)
      ((OriginalLocal.graph es marked).radius y.site) (envelope x.site) (envelope y.site))
    (native : bottom y ≤ (OriginalLocal.graph es marked).radius y.site)
    (long : 4 * max ((OriginalLocal.graph es marked).radius x.site)
      ((OriginalLocal.graph es marked).radius y.site) < (w : ℝ))
    (cost : charge ≤ 21 * (w : ℝ) / 32) :
    passivePrice (OriginalLocal.graph es marked) envelope bottom x (truth es s x) + charge ≤
      passivePrice (OriginalLocal.graph es marked) envelope bottom y (truth es s y) := by
  have gain := native_reset_gain marked s envelope bottom leg pair native
  have nonnegative := (OriginalLocal.graph es marked).nonnegative x.site
  have ymax := le_max_right ((OriginalLocal.graph es marked).radius x.site)
    ((OriginalLocal.graph es marked).radius y.site)
  linarith

/-- An exterior row whose actual writer has the recorded native LCA
clearance is readable at every real callback where its entry is due.
The proof applies to both same-root and later-root observations. -/
theorem due_entry_registered {A T V Id : Type*} [DecidableEq A] [DecidableEq T]
    {graph : Graph V ℝ≥0 Id} {point : T → V} (registered : GraphRows graph point)
    (seeds : List Nat) (jobs : List (GraphForest.Root A T)) (src : V) (source : T) (atSource : point source = src)
    {l : ProxyCalendar.Ledger} {fiber : ProxyCalendar.Ticket l} {cost : ProxyCalendar.Prices}
    (sender receiver : ProxyCalendar.Fire × PhysicalBusiness.Body T)
    (senderReal : sender.1 ∈ l.events) (receiverReal : receiver.1 ∈ l.events)
    (placed : ProxyCalendar.WriterPlace fiber sender.1 cost)
    (due : fiber.Admits receiver.1 cost.R)
    (sent : sender ∈ (GraphForest.run registered seeds jobs (GraphForest.initial source)).samples)
    (seen : receiver ∈ (GraphForest.run registered seeds jobs (GraphForest.initial source)).samples)
    (entry : T) (z : ℝ≥0) (written : DirectReceipts.Written registered sender entry .receipt z)
    (best : IsDistance graph src (point entry) z) : receiver.2.bank.raw entry = some z :=
  DirectReceipts.exact registered seeds jobs src source atSource sender receiver sent seen
    (ProxyCalendar.exterior_before senderReal receiverReal placed due) entry .receipt z written best

end UndirectedSSSP.ExecutionBridge
