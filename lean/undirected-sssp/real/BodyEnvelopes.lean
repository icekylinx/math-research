import BodyAssembly
import ExecutableEnvelopes
import HardeningPipeline
import SSSP.GroupingCosts

/-! Indexed body envelopes from the cached radii, budgets, and owner table. -/

namespace UndirectedSSSP.BodyEnvelopes

open ExecutableEnvelopes
open SSSP.OrderedGrouping.Costs (sort sort_correct sort_comparisons)

structure Values (R : Type*) where
  beta : R
  a : Score R
  b : Score R

structure Result (V R : Type*) where
  entries : List (V × Values R)
  comparisons : Nat
  visits : Nat

variable {V R : Type*}

private def timesEight [Add R] (x : R) : R :=
  let twice := x + x
  let four := twice + twice
  four + four

private def sites (radius budget : V → R) (members : List V) : List (V × Site R) :=
  members.map fun x => (x, ⟨radius x, budget x⟩)

private def radiusLE [LE R] [DecidableLE R] (x y : V × Site R) : Bool :=
  decide (x.2.radius ≤ y.2.radius)

private def attach {A B C : Type*} (keys : List V) (beta : List A) (a : List B) (b : List C) :
    List (V × (A × B × C)) :=
  keys.zipWith Prod.mk (beta.zipWith Prod.mk (a.zipWith Prod.mk b))

private def window [Add R] (s : Site R) (beta : R) : Site R :=
  ⟨s.radius, timesEight beta⟩

private def ordered [LE R] [DecidableLE R] [Add R] [Zero R]
    (records : List (V × Site R)) : List (V × Values R) × Nat :=
  let xs := records.map Prod.snd
  let queries := xs.map Site.radius
  let beta := run xs (queries.map fun q => q + q)
  let a := run xs queries
  let betaValues := beta.1.map Reading.prefixBudget
  let bumped := xs.zipWith window betaValues
  let b := run bumped queries
  let cells := attach (records.map Prod.fst) betaValues
    (a.1.map Reading.envelopeScore) (b.1.map Reading.envelopeScore)
  let entries := cells.map fun (x, beta, a, b) => (x, ⟨beta,a,b⟩)
  (entries, xs.length + xs.length + bumped.length + beta.2 + a.2 + b.2)

/-- Fetch each site's supplied radius and budget once, sort the cached rows by
radius, and evaluate the ordinary and scaled envelopes on that common order.
The visit count adds suffix-table rows to the measured cursor steps. -/
def solve [LE R] [DecidableLE R] [Add R] [Zero R]
    (radius budget : V → R) (members : List V) : Result V R :=
  let sorted := sort radiusLE (sites radius budget members)
  let evaluated := ordered sorted.1
  ⟨evaluated.1, sorted.2, evaluated.2⟩

def Values.decode (value : Values ℝ) : ℝ × ℝ × ℝ :=
  (value.beta, value.a.eval, value.b.eval)

section Real

noncomputable section

private def betaAt (xs : List (Site ℝ)) (r : ℝ) : ℝ :=
  prefixBudget (2 * r) xs

private def expanded (xs : List (Site ℝ)) (s : Site ℝ) : Site ℝ :=
  ⟨s.radius, 8 * betaAt xs s.radius⟩

/-- The three local quantities at a radius, using the original body list. -/
def atRadius (xs : List (Site ℝ)) (r : ℝ) : ℝ × ℝ × ℝ :=
  (betaAt xs r,
    Envelopes.envelope r (xs.map Site.pair),
    Envelopes.envelope r ((xs.map (expanded xs)).map Site.pair))

/-- Body quantities at one vertex, as specified by the member set and budgets. -/
def specification (radius budget : V → ℝ) (members : List V) (x : V) : ℝ × ℝ × ℝ :=
  atRadius ((sites radius budget members).map Prod.snd) (radius x)

private theorem prefix_perm (r : ℝ) {xs ys : List (Site ℝ)} (p : xs.Perm ys) :
    prefixBudget r xs = prefixBudget r ys := by
  induction p with
  | nil => rfl
  | cons x p ih => simp only [prefixBudget, ih]
  | swap x y xs =>
    by_cases hx : x.radius ≤ r <;> by_cases hy : y.radius ≤ r <;>
      simp [prefixBudget, hx, hy, max_left_comm]
  | trans p q ih₁ ih₂ => exact ih₁.trans ih₂

private theorem envelope_perm (r : ℝ) {xs ys : List (ℝ × ℝ)} (p : xs.Perm ys) :
    Envelopes.envelope r xs = Envelopes.envelope r ys := by
  induction p with
  | nil => rfl
  | cons x p ih => simp only [Envelopes.envelope, ih]
  | swap x y xs => simp only [Envelopes.envelope, max_left_comm]
  | trans p q ih₁ ih₂ => exact ih₁.trans ih₂

private theorem atRadius_perm (r : ℝ) {xs ys : List (Site ℝ)} (p : xs.Perm ys) :
    atRadius xs r = atRadius ys r := by
  have hβ (s : ℝ) : betaAt xs s = betaAt ys s := prefix_perm _ p
  have same : expanded xs = expanded ys := by
    funext s
    simp only [expanded, hβ]
  unfold atRadius
  rw [hβ, envelope_perm r (p.map Site.pair), same,
    envelope_perm r ((p.map (expanded ys)).map Site.pair)]

private theorem score_correct (xs : List (Site ℝ)) (qs : List ℝ)
    (sorted : xs.Pairwise (fun a b => a.radius ≤ b.radius))
    (queries : qs.Pairwise (· ≤ ·)) :
    ((run xs qs).1.map Reading.envelopeScore).map Score.eval =
      qs.map (fun r => Envelopes.envelope r (xs.map Site.pair)) := by
  have h := congrArg (List.map Prod.snd) (run_correct xs qs sorted queries)
  simpa only [List.map_map, Function.comp_def, Reading.values] using h

private theorem window_real (xs : List (Site ℝ)) (s : Site ℝ) :
    window s (betaAt xs s.radius) = expanded xs s := by
  unfold window expanded timesEight
  congr 1
  ring

private theorem attach_decode (keys : List V) (beta : List ℝ) (a b : List (Score ℝ)) :
    (attach keys beta a b).map (fun (x, z, a, b) => (x,z,a.eval,b.eval)) =
      attach keys beta (a.map Score.eval) (b.map Score.eval) := by
  induction keys generalizing beta a b with
  | nil => rfl
  | cons x keys ih =>
    simp only [attach] at ih ⊢
    cases beta <;> cases a <;> cases b <;> simp [ih]

private theorem attach_map {A B C T : Type*} (xs : List T) (key : T → V)
    (beta : T → A) (a : T → B) (b : T → C) :
    attach (xs.map key) (xs.map beta) (xs.map a) (xs.map b) =
      xs.map (fun x => (key x, beta x, a x, b x)) := by
  simp only [attach, List.zipWith_map, List.zipWith_self]

private theorem ordered_correct (records : List (V × Site ℝ))
    (sorted : records.Pairwise (fun a b => a.2.radius ≤ b.2.radius)) :
    (ordered records).1.map (fun (x, y) => (x, y.decode)) =
      records.map (fun (x,s) => (x, atRadius (records.map Prod.snd) s.radius)) := by
  let xs := records.map Prod.snd
  let qs := xs.map Site.radius
  have xorder : xs.Pairwise (fun a b => a.radius ≤ b.radius) := List.pairwise_map.mpr sorted
  have qorder : qs.Pairwise (· ≤ ·) := List.pairwise_map.mpr xorder
  have beta : (run xs (qs.map fun q => q + q)).1.map Reading.prefixBudget =
      qs.map (betaAt xs) := beta_correct xs qs xorder qorder
  have a := score_correct xs qs xorder qorder
  have bumped : xs.zipWith window (qs.map (betaAt xs)) = xs.map (expanded xs) := by
    simp only [qs, List.map_map, List.zipWith_map_right, List.zipWith_self, Function.comp_def,
      window_real]
  have border : (xs.map (expanded xs)).Pairwise (fun a b => a.radius ≤ b.radius) :=
    List.pairwise_map.mpr xorder
  have b := score_correct (xs.map (expanded xs)) qs border qorder
  change ((attach (records.map Prod.fst) ((run xs (qs.map fun q => q + q)).1.map Reading.prefixBudget)
    ((run xs qs).1.map Reading.envelopeScore)
    ((run (xs.zipWith window ((run xs (qs.map fun q => q + q)).1.map Reading.prefixBudget)) qs).1.map
      Reading.envelopeScore)).map (fun (x, beta, a, b) => (x, (⟨beta,a,b⟩ : Values ℝ)))).map
      (fun (x, y) => (x, y.decode)) = _
  rw [beta, bumped]
  simp only [List.map_map, Function.comp_def, Values.decode]
  rw [attach_decode, a, b]
  simp only [qs, xs, List.map_map, Function.comp_def, attach_map, atRadius]

private theorem sort_perm [LE R] [DecidableLE R] (records : List (V × Site R)) :
    (sort radiusLE records).1.Perm records := by
  rw [sort_correct]
  exact List.mergeSort_perm _ _

private theorem sort_ordered (records : List (V × Site ℝ)) :
    (sort radiusLE records).1.Pairwise (fun a b => a.2.radius ≤ b.2.radius) := by
  rw [sort_correct]
  have trans : ∀ x y z : V × Site ℝ, radiusLE x y = true →
      radiusLE y z = true → radiusLE x z = true := by
    intro x y z xy yz
    simp only [radiusLE, decide_eq_true_eq] at xy yz ⊢
    exact xy.trans yz
  have total : ∀ x y : V × Site ℝ, (radiusLE x y || radiusLE y x) = true := by
    intro x y
    simpa only [radiusLE, Bool.or_eq_true, decide_eq_true_eq] using le_total x.2.radius y.2.radius
  exact (List.pairwise_mergeSort trans total records).imp (by simp [radiusLE])

/-- Decoded entries are a permutation of the specifications on the original body
members. Ties in the radius order preserve the input membership and semantics. -/
theorem solve_correct (radius budget : V → ℝ) (members : List V) :
    ((solve radius budget members).entries.map (fun (x,y) => (x, y.decode))).Perm
      (members.map fun x => (x, specification radius budget members x)) := by
  let records := sites radius budget members
  let sorted := (sort radiusLE records).1
  have order := sort_ordered records
  have perm := sort_perm records
  change ((ordered sorted).1.map (fun (x,y) => (x, y.decode))).Perm _
  rw [ordered_correct sorted order]
  have same (r : ℝ) : atRadius (sorted.map Prod.snd) r = atRadius (records.map Prod.snd) r :=
    atRadius_perm r (perm.map Prod.snd)
  simp only [same]
  refine (perm.map (fun t => (t.1, atRadius (records.map Prod.snd) t.2.radius))).trans
    (List.Perm.of_eq ?_)
  simp only [records, sites, List.map_map, Function.comp_def, specification]

end

end Real

private theorem ordered_visits [LE R] [DecidableLE R] [Add R] [Zero R]
    (records : List (V × Site R)) : (ordered records).2 ≤ 9 * records.length := by
  let xs := records.map Prod.snd
  let qs := xs.map Site.radius
  let beta := run xs (qs.map fun q => q + q)
  let bumped := xs.zipWith window (beta.1.map Reading.prefixBudget)
  have hb := run_steps xs (qs.map fun q => q + q)
  have ha := run_steps xs qs
  have hc := run_steps bumped qs
  have size : bumped.length ≤ xs.length := by
    simp only [bumped, List.length_zipWith, min_le_left]
  have len : xs.length = records.length := List.length_map ..
  have qlen : qs.length = xs.length := List.length_map ..
  rw [List.length_map (fun q : R => q + q) (as := qs), qlen] at hb
  rw [qlen] at ha hc
  change xs.length + xs.length + bumped.length + beta.2 + (run xs qs).2 +
    (run bumped qs).2 ≤ _
  change beta.2 ≤ xs.length + xs.length at hb
  omega

/-- The local sweeps visit at most nine times the number of members. -/
theorem solve_visits [LE R] [DecidableLE R] [Add R] [Zero R]
    (radius budget : V → R) (members : List V) :
    (solve radius budget members).visits ≤ 9 * members.length := by
  let records := sites radius budget members
  change (ordered (sort radiusLE records).1).2 ≤ _
  have h := ordered_visits (sort radiusLE records).1
  rw [(sort_perm records).length_eq] at h
  simpa only [records, sites, List.length_map] using h

/-- The single local sort performs at most one comparison per member per
level covered by the supplied power-of-two size bound. -/
theorem solve_comparisons [LE R] [DecidableLE R] [Add R] [Zero R]
    (radius budget : V → R) (members : List V) (height : Nat) (size : members.length ≤ 2 ^ height) :
    (solve radius budget members).comparisons ≤ members.length * height := by
  apply le_trans (sort_comparisons radiusLE height (sites radius budget members) _)
  · simp [sites]
  · simpa [sites] using size

structure IndexedResult (R : Type*) (n : Nat) where
  values : Vector (Values R) n
  comparisons : Nat
  visits : Nat

variable {n b : Nat}

private def zeros [Zero R] : Values R :=
  ⟨0, ⟨0,0⟩, ⟨0,0⟩⟩

private def write (table : Vector (Values R) n) (entry : Fin n × Values R) :
    Vector (Values R) n :=
  table.set entry.1.val entry.2 entry.1.isLt

private def bodies [LE R] [DecidableLE R] [Add R] [Zero R]
    (owner : Fin n → Option (Fin b)) (radius budget : Fin n → R) :
    List (Result (Fin n) R) :=
  let buckets := BodyAssembly.bodySites owner
  (List.finRange b).map fun j => solve radius budget (buckets.get j)

/-- Compute the body results and write each entry at its original site address.
An address with no body keeps its zero initialization. -/
def indexed [LE R] [DecidableLE R] [Add R] [Zero R]
    (owner : Fin n → Option (Fin b)) (radius budget : Fin n → R) : IndexedResult R n :=
  let results := bodies owner radius budget
  let entries := results.flatMap Result.entries
  ⟨entries.foldl write (Vector.replicate n zeros), (results.map Result.comparisons).sum,
    (results.map Result.visits).sum⟩

private theorem read_write_same (table : Vector (Values R) n) (v : Fin n) (a : Values R) :
    (write table (v,a)).get v = a :=
  Vector.getElem_set_self v.isLt

private theorem read_write_other (table : Vector (Values R) n) (v w : Fin n) (a : Values R)
    (distinct : w ≠ v) : (write table (w,a)).get v = table.get v :=
  Vector.getElem_set_ne w.isLt v.isLt (fun h => distinct (Fin.ext h))

noncomputable section

private theorem decoded_entry_iff (owner : Fin n → Option (Fin b))
    (radius budget : Fin n → ℝ) (v : Fin n) (value : ℝ × ℝ × ℝ) :
    (v,value) ∈ ((bodies owner radius budget).flatMap Result.entries).map
      (fun (x,a) => (x,a.decode)) ↔
    ∃ j : Fin b, owner v = some j ∧
      value = specification radius budget ((BodyAssembly.bodySites owner).get j) v := by
  simp only [bodies, List.flatMap_map, List.map_flatMap, List.mem_flatMap,
    List.mem_finRange, true_and]
  constructor
  · rintro ⟨j, entry⟩
    apply (solve_correct _ _ _).mem_iff.mp at entry
    rcases List.mem_map.mp entry with ⟨x, hx, eq⟩
    have hv : x = v := congrArg Prod.fst eq
    subst x
    exact ⟨j, (BodyAssembly.bodySites_mem owner j v).mp hx, (congrArg Prod.snd eq).symm⟩
  · rintro ⟨j, hj, rfl⟩
    refine ⟨j, (solve_correct _ _ _).mem_iff.mpr ?_⟩
    exact List.mem_map.mpr ⟨v, (BodyAssembly.bodySites_mem owner j v).mpr hj, rfl⟩

private theorem read_writes (entries : List (Fin n × Values ℝ))
    (table : Vector (Values ℝ) n) (v : Fin n) (value : ℝ × ℝ × ℝ)
    (correct : ∀ a, (v,a) ∈ entries → a.decode = value)
    (present : (table.get v).decode = value ∨ ∃ a, (v,a) ∈ entries) :
    ((entries.foldl write table).get v).decode = value := by
  induction entries generalizing table with
  | nil => simpa using present
  | cons entry rest ih =>
    obtain ⟨w,a⟩ := entry
    apply ih _ (fun x hx => correct x (List.mem_cons_of_mem _ hx))
    by_cases eq : w = v
    · subst w
      exact Or.inl ((congrArg Values.decode (read_write_same table v a)).trans (correct a (by simp)))
    · rcases present with h | ⟨x,h⟩
      · exact Or.inl ((congrArg Values.decode (read_write_other table v w a eq)).trans h)
      · rcases List.mem_cons.mp h with head | tail
        · exact (eq (congrArg Prod.fst head).symm).elim
        · exact Or.inr ⟨x,tail⟩

/-- Every soft address contains the quantities of its unique owner body. -/
theorem indexed_soft (owner : Fin n → Option (Fin b)) (radius budget : Fin n → ℝ)
    (v : Fin n) (j : Fin b) (member : owner v = some j) :
    ((indexed owner radius budget).values.get v).decode =
      specification radius budget ((BodyAssembly.bodySites owner).get j) v := by
  let value := specification radius budget ((BodyAssembly.bodySites owner).get j) v
  let entries := (bodies owner radius budget).flatMap Result.entries
  apply read_writes entries _ v value
  · intro a ha
    obtain ⟨k,hk,exactValue⟩ := (decoded_entry_iff owner radius budget v a.decode).mp
      (List.mem_map.mpr ⟨(v,a), ha, rfl⟩)
    have eq := Option.some.inj (hk.symm.trans member)
    subst k
    exact exactValue
  · right
    have entry := (decoded_entry_iff owner radius budget v value).mpr ⟨j, member, rfl⟩
    obtain ⟨⟨w,a⟩, ha, same⟩ := List.mem_map.mp entry
    have eq : w = v := congrArg Prod.fst same
    subst w
    exact ⟨a,ha⟩

/-- Hard addresses receive no body writes and retain zero values. -/
theorem indexed_hard (owner : Fin n → Option (Fin b)) (radius budget : Fin n → ℝ)
    (v : Fin n) (hard : owner v = none) :
    ((indexed owner radius budget).values.get v).decode = (0,0,0) := by
  let entries := (bodies owner radius budget).flatMap Result.entries
  apply read_writes entries _ v (0,0,0)
  · intro a ha
    obtain ⟨j,hj,_⟩ := (decoded_entry_iff owner radius budget v a.decode).mp
      (List.mem_map.mpr ⟨(v,a), ha, rfl⟩)
    rw [hard] at hj
    cases hj
  · left
    change ((Vector.replicate n (zeros : Values ℝ))[v.val]).decode = _
    rw [Vector.getElem_replicate]
    simp [zeros, Values.decode, Score.eval]

open scoped BigOperators

private theorem sum_finRange (f : Fin b → Nat) :
    ((List.finRange b).map f).sum = ∑ j : Fin b, f j := by
  rw [← List.sum_toFinset f (List.nodup_finRange b)]
  congr 1
  ext j
  simp

private theorem bucket_filter (owner : Fin n → Option (Fin b)) (j : Fin b) :
    ((BodyAssembly.bodySites owner).get j).toFinset = Finset.univ.filter (fun x => owner x = some j) := by
  ext x
  simpa only [List.mem_toFinset, Finset.mem_filter, Finset.mem_univ, true_and] using
    BodyAssembly.bodySites_mem owner j x

private theorem bucket_length (owner : Fin n → Option (Fin b)) (j : Fin b) :
    ((BodyAssembly.bodySites owner).get j).length =
      ∑ x : Fin n, if owner x = some j then 1 else 0 := by
  rw [← List.toFinset_card_of_nodup (BodyAssembly.bodySites_nodup owner j),
    bucket_filter, Finset.card_eq_sum_ones, Finset.sum_filter]

/-- Each indexed address contributes to at most one body. -/
theorem owner_mass (owner : Fin n → Option (Fin b)) :
    (∑ j : Fin b, ((BodyAssembly.bodySites owner).get j).length) ≤ n := by
  simp only [bucket_length]
  simpa using BodyAssembly.partition_row_mass (D := Nat) (fun x : Fin n => [(x,0)]) owner

/-- Over the full owner table, the sweeps take at most nine visits per original
vertex, and the one sort per body takes at most one comparison per vertex
per level in the supplied bound on body sizes. -/
theorem indexed_costs [LE R] [DecidableLE R] [Add R] [Zero R]
    (owner : Fin n → Option (Fin b)) (radius budget : Fin n → R) (height : Nat)
    (cap : ∀ j, ((BodyAssembly.bodySites owner).get j).length ≤ 2 ^ height) :
    (indexed owner radius budget).visits ≤ 9 * n ∧
    (indexed owner radius budget).comparisons ≤ n * height := by
  simp only [indexed, bodies, List.map_map, Function.comp_def, sum_finRange]
  constructor
  · calc
      _ ≤ ∑ j : Fin b, 9 * ((BodyAssembly.bodySites owner).get j).length :=
        Finset.sum_le_sum (fun j _ => solve_visits radius budget _)
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        exact Nat.mul_le_mul_left 9 (owner_mass owner)
  · calc
      _ ≤ ∑ j : Fin b, ((BodyAssembly.bodySites owner).get j).length * height :=
        Finset.sum_le_sum (fun j _ => solve_comparisons radius budget _ height (cap j))
      _ ≤ _ := by
        rw [← Finset.sum_mul]
        exact Nat.mul_le_mul_right height (owner_mass owner)

variable {m k : Nat} {s : Fin n} {es : OriginalMarks.Original n m}
  {p : OriginalMarks.Prepared es s k}

/-- Specialize the generic evaluator to the cached second-pass radii, hardening
budgets, and numbered bodies computed by the hardening pipeline. -/
def fromGeometry (g : HardeningPipeline.Geometry es p) : IndexedResult ℝ n :=
  indexed g.owner.get (fun x => (g.stage.radii.label x : ℝ)) (fun x => (g.budget.get x : ℝ))

/-- Every soft address from the hardening pipeline receives exactly its local
budget bound and both body envelopes. -/
theorem fromGeometry_soft (g : HardeningPipeline.Geometry es p)
    (v : Fin n) (j : Fin g.bodyCount) (owner : g.owner.get v = some j) :
    ((fromGeometry g).values.get v).decode =
      specification (fun x => (g.stage.radii.label x : ℝ)) (fun x => (g.budget.get x : ℝ))
        ((BodyAssembly.bodySites g.owner.get).get j) v :=
  indexed_soft _ _ _ v j owner

/-- Unowned addresses from the hardening pipeline start and stay at zero. -/
theorem fromGeometry_hard (g : HardeningPipeline.Geometry es p)
    (v : Fin n) (hard : g.owner.get v = none) :
    ((fromGeometry g).values.get v).decode = (0,0,0) :=
  indexed_hard _ _ _ v hard

end

end UndirectedSSSP.BodyEnvelopes
