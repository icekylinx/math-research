import Envelopes

/-! Ordered envelope sweeps. The implementation uses comparisons and addition
on the scalar interface. A signed score keeps the two summands of a difference. -/
namespace UndirectedSSSP.ExecutableEnvelopes

structure Site (R : Type*) where
  radius : R
  budget : R

structure Score (R : Type*) where
  positive : R
  negative : R

def Site.shifted (s : Site R) : Score R := ⟨s.budget, s.radius⟩

structure Row (R : Type*) where
  site : Site R
  suffix : Score R

structure Reading (R : Type*) where
  prefixBudget : R
  envelopeScore : Score R

section Algorithm
variable {R : Type*} [LE R] [DecidableLE R]

def choose (a b : R) : R := if a ≤ b then b else a

variable [Add R]

/-- Compare differences by cross addition. -/
def scoreMax (a b : Score R) : Score R :=
  if a.positive + b.negative ≤ b.positive + a.negative then b else a

/-- One right-to-left pass stores the best shifted score of every suffix. -/
def suffixRows : List (Site R) → List (Row R)
  | [] => []
  | s :: ss =>
      let tail := suffixRows ss
      match tail with
      | [] => [⟨s, s.shifted⟩]
      | t :: _ => ⟨s, scoreMax s.shifted t.suffix⟩ :: tail

variable [Zero R]

/-- Each step consumes a site or emits the next query's answer. -/
def sweep (rows : List (Row R)) (queries : List R) (budget : R) :
    List (Reading R) × Nat :=
  match rows, queries with
  | _, [] => ([], 0)
  | [], _ :: qs =>
      let rest := sweep [] qs budget
      (⟨budget, ⟨budget, 0⟩⟩ :: rest.1, rest.2 + 1)
  | row :: rs, q :: qs =>
      if row.site.radius ≤ q then
        let rest := sweep rs (q :: qs) (choose budget row.site.budget)
        (rest.1, rest.2 + 1)
      else
        let rest := sweep (row :: rs) qs budget
        let score := scoreMax ⟨budget, 0⟩ ⟨q + row.suffix.positive, row.suffix.negative⟩
        (⟨budget, score⟩ :: rest.1, rest.2 + 1)
termination_by rows.length + queries.length

def run (sites : List (Site R)) (queries : List R) : List (Reading R) × Nat :=
  sweep (suffixRows sites) queries 0

theorem sweep_steps (rows : List (Row R)) (queries : List R) (budget : R) :
    (sweep rows queries budget).2 ≤ rows.length + queries.length := by
  induction rows, queries, budget using sweep.induct with
  | case1 rows budget => simp [sweep]
  | case2 budget q qs ih =>
    simp only [sweep, List.length_nil, List.length_cons, Nat.zero_add] at ih ⊢
    omega
  | case3 budget row rs q qs admitted ih =>
    simp only [sweep, ite_eq_left admitted, List.length_cons] at ih ⊢
    omega
  | case4 budget row rs q qs waiting ih =>
    simp only [sweep, ite_eq_right waiting, List.length_cons] at ih ⊢
    omega

end Algorithm

noncomputable section

def Score.eval (r : Score ℝ) : ℝ := r.positive - r.negative

def Reading.values (r : Reading ℝ) : ℝ × ℝ :=
  (r.prefixBudget, r.envelopeScore.eval)

def Site.pair (s : Site R) : R × R := (s.radius, s.budget)

theorem scoreMax_eval (a b : Score ℝ) : (scoreMax a b).eval = max a.eval b.eval := by
  unfold scoreMax
  split
  · rename_i h
    exact (max_eq_right (by unfold Score.eval; linarith only [h])).symm
  · rename_i h
    exact (max_eq_left (by unfold Score.eval; linarith only [le_of_not_ge h])).symm

theorem choose_real (a b : ℝ) : choose a b = max a b := by
  unfold choose
  split
  · rename_i h
    exact (max_eq_right h).symm
  · rename_i h
    exact (max_eq_left (le_of_not_ge h)).symm

/-- Zero is the default budget, including for the empty prefix. -/
def prefixBudget (r : ℝ) : List (Site ℝ) → ℝ
  | [] => 0
  | s :: ss => if s.radius ≤ r then max s.budget (prefixBudget r ss) else prefixBudget r ss

theorem prefixBudget_nonneg (r : ℝ) (sites : List (Site ℝ)) : 0 ≤ prefixBudget r sites := by
  induction sites with
  | nil => exact le_rfl
  | cons s ss ih =>
    simp only [prefixBudget]
    split
    · exact ih.trans (le_max_right _ _)
    · exact ih

def Dominates (key : Score ℝ) (sites : List (Site ℝ)) : Prop :=
  (∃ s ∈ sites, key.eval = s.shifted.eval) ∧
    (∀ s ∈ sites, s.shifted.eval ≤ key.eval)

theorem dominates_cons {key : Score ℝ} {sites : List (Site ℝ)} (s : Site ℝ)
    (h : Dominates key sites) : Dominates (scoreMax s.shifted key) (s :: sites) := by
  obtain ⟨⟨x, hx, winner⟩, upper⟩ := h
  constructor
  · rw [scoreMax_eval]
    rcases le_total s.shifted.eval key.eval with le | le
    · exact ⟨x, List.mem_cons_of_mem _ hx, (max_eq_right le).trans winner⟩
    · exact ⟨s, List.mem_cons_self, max_eq_left le⟩
  · intro x hx
    rw [scoreMax_eval]
    rcases List.mem_cons.mp hx with rfl | hx
    · exact le_max_left _ _
    · exact (upper x hx).trans (le_max_right _ _)

def GoodRows : List (Row ℝ) → Prop
  | [] => True
  | r :: rs => Dominates r.suffix ((r :: rs).map Row.site) ∧ GoodRows rs

theorem suffixRows_sites {R : Type*} [LE R] [DecidableLE R] [Add R] (sites : List (Site R)) :
    (suffixRows sites).map Row.site = sites := by
  induction sites with
  | nil => rfl
  | cons s ss ih =>
    cases h : suffixRows ss with
    | nil => simpa [suffixRows, h] using ih
    | cons row rows => simpa [suffixRows, h] using ih

theorem suffixRows_good (sites : List (Site ℝ)) : GoodRows (suffixRows sites) := by
  induction sites with
  | nil => trivial
  | cons s ss ih =>
    cases h : suffixRows ss with
    | nil => simp [suffixRows, h, GoodRows, Dominates]
    | cons row rows =>
      have good : GoodRows (row :: rows) := h ▸ ih
      have joined : GoodRows (⟨s, scoreMax s.shifted row.suffix⟩ :: row :: rows) :=
        ⟨dominates_cons s good.1, good⟩
      simpa only [suffixRows, h] using joined

theorem run_steps {R : Type*} [LE R] [DecidableLE R] [Add R] [Zero R]
    (sites : List (Site R)) (queries : List R) :
    (run sites queries).2 ≤ sites.length + queries.length := by
  have len := congrArg List.length (suffixRows_sites sites)
  simp only [List.length_map] at len
  simpa only [run, len] using sweep_steps (suffixRows sites) queries 0

/-- The suffix pass writes one row per site. The cursor either consumes one
row or answers one query in each of its measured steps. -/
theorem run_visits {R : Type*} [LE R] [DecidableLE R] [Add R] [Zero R]
    (sites : List (Site R)) (queries : List R) :
    (suffixRows sites).length + (run sites queries).2 ≤ 2 * sites.length + queries.length := by
  have len := congrArg List.length (suffixRows_sites sites)
  simp only [List.length_map] at len
  have steps := run_steps sites queries
  omega

private theorem contribution_ready {s : Site ℝ} {r : ℝ} (h : s.radius ≤ r) :
    Envelopes.contribution r s.pair = s.budget := by
  unfold Envelopes.contribution Site.pair
  rw [max_eq_right (sub_nonpos.mpr h), sub_zero]

private theorem contribution_waiting {s : Site ℝ} {r : ℝ} (h : r < s.radius) :
    Envelopes.contribution r s.pair = r + s.shifted.eval := by
  unfold Envelopes.contribution Site.pair Site.shifted Score.eval
  rw [max_eq_left (sub_nonneg.mpr h.le)]
  linarith

private theorem zero_le_envelope (r : ℝ) (sites : List (ℝ × ℝ)) :
    0 ≤ Envelopes.envelope r sites := by
  induction sites with
  | nil => exact le_rfl
  | cons s ss ih => exact ih.trans (le_max_right _ _)

private theorem envelope_le_of_terms (r m : ℝ) (sites : List (ℝ × ℝ)) (nonneg : 0 ≤ m)
    (bound : ∀ s ∈ sites, Envelopes.contribution r s ≤ m) : Envelopes.envelope r sites ≤ m := by
  induction sites with
  | nil => exact nonneg
  | cons s ss ih =>
    exact max_le (bound s List.mem_cons_self)
      (ih (fun x hx => bound x (List.mem_cons_of_mem _ hx)))

private theorem waiting_prefix {sites : List (Site ℝ)} {r : ℝ}
    (later : ∀ s ∈ sites, r < s.radius) : prefixBudget r sites = 0 := by
  induction sites with
  | nil => rfl
  | cons s ss ih =>
    have notReady := not_le_of_gt (later s List.mem_cons_self)
    simpa [prefixBudget, notReady] using ih (fun x hx => later x (List.mem_cons_of_mem _ hx))

private theorem waiting_envelope {sites : List (Site ℝ)} {r : ℝ} {key : Score ℝ}
    (later : ∀ s ∈ sites, r < s.radius) (best : Dominates key sites) :
    Envelopes.envelope r (sites.map Site.pair) = max 0 (r + key.eval) := by
  have upper : Envelopes.envelope r (sites.map Site.pair) ≤ max 0 (r + key.eval) := by
    apply envelope_le_of_terms r _ _ (le_max_left _ _)
    intro s hm
    obtain ⟨x, mem, rfl⟩ := List.mem_map.mp hm
    rw [contribution_waiting (later _ mem)]
    exact (add_le_add le_rfl (best.2 x mem)).trans (le_max_right _ _)
  have lower : max 0 (r + key.eval) ≤ Envelopes.envelope r (sites.map Site.pair) := by
    refine max_le (zero_le_envelope _ _) ?_
    obtain ⟨x, mem, winner⟩ := best.1
    rw [winner, ← contribution_waiting (later _ mem)]
    exact Envelopes.term_le (List.mem_map.mpr ⟨x, mem, rfl⟩) r
  exact le_antisymm upper lower

private def expected (budget r : ℝ) (sites : List (Site ℝ)) : ℝ × ℝ :=
  (max budget (prefixBudget r sites), max budget (Envelopes.envelope r (sites.map Site.pair)))

private theorem expected_cons (budget : ℝ) {s : Site ℝ} {r : ℝ} (sites : List (Site ℝ))
    (ready : s.radius ≤ r) :
    expected budget r (s :: sites) = expected (choose budget s.budget) r sites := by
  simp [expected, prefixBudget, ready, choose_real, Envelopes.envelope,
    contribution_ready ready, max_assoc]

private theorem sweep_correct (rows : List (Row ℝ)) (queries : List ℝ) (budget : ℝ) :
    GoodRows rows →
    (rows.map Row.site).Pairwise (fun a b => a.radius ≤ b.radius) →
    queries.Pairwise (· ≤ ·) → 0 ≤ budget →
    (sweep rows queries budget).1.map Reading.values =
      queries.map (fun r => expected budget r (rows.map Row.site)) := by
  induction rows, queries, budget using sweep.induct with
  | case1 rows budget =>
    intro _ _ _ _
    simp [sweep]
  | case2 budget q qs ih =>
    intro good ordered qorder base
    have rest := ih good ordered (List.pairwise_cons.mp qorder).2 base
    simp [sweep, rest, expected, Reading.values, Score.eval, prefixBudget, Envelopes.envelope,
      max_eq_left base]
  | case3 budget row rs q qs admitted ih =>
    intro good ordered qorder base
    have nonneg : 0 ≤ choose budget row.site.budget := by
      rw [choose_real]
      exact base.trans (le_max_left _ _)
    have rest := ih good.2 (List.pairwise_cons.mp ordered).2 qorder nonneg
    simp only [sweep, ite_eq_left admitted]
    rw [rest]
    apply List.map_congr_left
    intro r here
    have qle : q ≤ r := by
      rcases List.mem_cons.mp here with rfl | later
      · exact le_rfl
      · exact (List.pairwise_cons.mp qorder).1 r later
    exact (expected_cons budget (rs.map Row.site) (admitted.trans qle)).symm
  | case4 budget row rs q qs waiting ih =>
    intro good ordered qorder nonneg
    have future : ∀ s ∈ (row :: rs).map Row.site, q < s.radius := by
      intro s here
      rcases List.mem_cons.mp here with same | later
      · simpa only [same] using lt_of_not_ge waiting
      · exact (lt_of_not_ge waiting).trans_le ((List.pairwise_cons.mp ordered).1 s later)
    have front := waiting_prefix future
    have back := waiting_envelope future good.1
    have rest := ih good ordered (List.pairwise_cons.mp qorder).2 nonneg
    simp only [sweep, ite_eq_right waiting, List.map_cons, rest, List.cons.injEq, and_true]
    rw [expected]
    simp only [List.map_cons] at front back ⊢
    rw [front, back, Reading.values, scoreMax_eval]
    simp only [Score.eval, sub_zero, add_sub_assoc, ← max_assoc, max_eq_left nonneg]

/-- Ordered inputs give the prefix budgets and exact envelopes on one common
pass. The envelope values are decoded only in this real-valued specification. -/
theorem run_correct (sites : List (Site ℝ)) (queries : List ℝ)
    (ordered : sites.Pairwise (fun a b => a.radius ≤ b.radius))
    (qorder : queries.Pairwise (· ≤ ·)) :
    (run sites queries).1.map Reading.values =
      queries.map (fun r => (prefixBudget r sites, Envelopes.envelope r (sites.map Site.pair))) := by
  have sorted : ((suffixRows sites).map Row.site).Pairwise (fun a b => a.radius ≤ b.radius) := by
    rwa [suffixRows_sites]
  have verified := sweep_correct (suffixRows sites) queries 0 (suffixRows_good sites) sorted qorder le_rfl
  unfold run
  rw [verified, suffixRows_sites]
  apply List.map_congr_left
  intro r _
  simp [expected, max_eq_right (prefixBudget_nonneg r sites), max_eq_right (zero_le_envelope _ _)]

/-- Querying the same cursor at twice each radius gives the paper's local
budget bounds. The implementation forms the thresholds by addition. -/
theorem beta_correct (sites : List (Site ℝ)) (queries : List ℝ)
    (ordered : sites.Pairwise (fun a b => a.radius ≤ b.radius))
    (qorder : queries.Pairwise (· ≤ ·)) :
    (run sites (queries.map (fun q => q + q))).1.map Reading.prefixBudget =
      queries.map (fun r => prefixBudget (2 * r) sites) := by
  have doubled : (queries.map (fun q => q + q)).Pairwise (· ≤ ·) :=
    List.pairwise_map.mpr (qorder.imp (fun h => add_le_add h h))
  have verified := congrArg (List.map Prod.fst) (run_correct sites _ ordered doubled)
  simpa only [List.map_map, Function.comp_def, Reading.values, Prod.fst, two_mul] using verified

end

end UndirectedSSSP.ExecutableEnvelopes
