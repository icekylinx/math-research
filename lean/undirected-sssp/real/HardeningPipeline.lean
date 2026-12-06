import HardBudgets
import OriginalMarks
import NativeBodies

/-! Run nearest marks twice on the same packed input and the same selected
spanning tree. The second pass uses the hard set produced by the actual
native grouping and marking code. -/

namespace UndirectedSSSP.HardeningPipeline

open scoped NNReal
open NativeGrouping (hardeningInput number number_bound number_surjective_below physical_number)
open Hardening (Walk)

variable {n m k : Nat} {s : Fin n}

def edges (es : OriginalMarks.Original n m) : NativeHardening.Edges n m :=
  Vector.ofFn fun i => ⟨(es i).x,(es i).y,(es i).cost⟩

@[simp] theorem edges_get (es : OriginalMarks.Original n m) (id : Fin m) :
    (edges es).get id = ⟨(es id).x,(es id).y,(es id).cost⟩ :=
  Vector.getElem_ofFn id.isLt

variable (es : OriginalMarks.Original n m) (prices : Fin n → ℝ≥0) (d : Nat)
  (hd : 0 < d) (G A : ℝ≥0) (M H₀ : ℝ)

local notation "I" => hardeningInput (edges es) prices k d hd G A M H₀

def marked (prices : Fin n → ℝ≥0) (bits : Fin n → Bool) (i : Nat) : Prop :=
  ∃ v, number prices v = i ∧ bits v = true

theorem marked_at (prices : Fin n → ℝ≥0) (bits : Fin n → Bool) (x : Fin n) :
    marked prices bits (number prices x) ↔ bits x = true := by
  constructor
  · rintro ⟨v,e,h⟩
    exact NativeGrouping.number_injective prices e ▸ h
  · intro h
    exact ⟨x,rfl,h⟩

theorem arc_ranked (x y : Fin n) (w : ℝ≥0) :
    RealGroupingGuard.Physical (I).edges (number prices x) w (number prices y) ↔
      OriginalMarks.Arc es x w y := by
  rw [physical_number]
  constructor
  · rintro ⟨i,e,he,hw,ends⟩
    cases Option.some.inj he
    rw [edges_get] at hw ends
    exact ⟨i,hw,ends.imp id And.symm⟩
  · rintro ⟨i,wg,ends⟩
    refine ⟨i,⟨(edges es).get i,rfl,?_,?_⟩⟩
    · simpa using wg
    · simpa using ends.imp id And.symm

theorem walk_to_ranked {x y : Fin n} {w : ℝ≥0}
    (p : Walk (OriginalMarks.Arc es) x y w) :
    Walk (RealGroupingGuard.Physical (I).edges) (number prices x) (number prices y) w := by
  induction p with
  | nil => exact .nil
  | snoc _ arc ih => exact .snoc ih ((arc_ranked (k := k) es prices d hd G A M H₀ _ _ _).mpr arc)

private theorem valid_tail {x y : Nat} {w : ℝ≥0}
    (e : RealGroupingGuard.Physical (I).edges x w y) : x < n := by
  obtain ⟨r,mem,_,ends⟩ := e
  have limit := (I).valid r mem
  change r.left < n ∧ r.right < n at limit
  rcases ends with ⟨a,_⟩ | ⟨_,b⟩ <;> omega

theorem walk_from_ranked {x y : Fin n} {w : ℝ≥0}
    (p : Walk (RealGroupingGuard.Physical (I).edges) (number prices x) (number prices y) w) :
    Walk (OriginalMarks.Arc es) x y w := by
  generalize hy : number prices y = r at p
  induction p generalizing y with
  | nil =>
    have eq := NativeGrouping.number_injective prices hy
    subst y
    exact .nil
  | @snoc a w z b _ edge ih =>
    obtain ⟨v,hv⟩ := number_surjective_below prices (valid_tail (k := k) es prices d hd G A M H₀ edge)
    have step := (arc_ranked (k := k) es prices d hd G A M H₀ v y z).mp (by
      simpa only [hv,hy] using edge)
    exact .snoc (ih hv) step

theorem nearest_ranked (bits : Fin n → Bool) (Q : Nat → Prop)
    (agree : ∀ v, bits v = true ↔ Q (number prices v))
    (x : Fin n) (cost : ℝ≥0) (nearest : OriginalMarks.Nearest es bits x cost) :
    RealGroupingGuard.Nearest (I).edges Q (number prices x) cost := by
  obtain ⟨⟨z,hit,p⟩,minimal⟩ := nearest
  refine ⟨⟨number prices z,(agree z).mp hit,walk_to_ranked (k := k) es prices d hd G A M H₀ p⟩,?_⟩
  intro r value mark ar
  have bounded : r < n := by
    induction ar with
    | nil => exact number_bound prices x
    | snoc _ edge _ =>
      obtain ⟨e,member,_,ends⟩ := edge
      have valid := (I).valid e member
      change e.left < n ∧ e.right < n at valid
      rcases ends with ⟨_,a⟩ | ⟨a,_⟩ <;> omega
  obtain ⟨v,rfl⟩ := number_surjective_below prices bounded
  exact minimal v value ((agree v).mpr mark) (walk_from_ranked (k := k) es prices d hd G A M H₀ ar)

structure Stage (es : OriginalMarks.Original n m) (p : OriginalMarks.Prepared es s k) where
  old : OriginalMarks.Table es (OriginalMarks.selected p) k s
  marking : HardMarks.Prepared n m
  radii : OriginalMarks.Table es marking.hard.get k s

def Stage.hard {p : OriginalMarks.Prepared es s k} (r : Stage es p) : Vector Bool n :=
  r.marking.hard

variable {es}
variable (p : OriginalMarks.Prepared es s k)

private def selectedArray : Vector Bool n := Vector.ofFn (OriginalMarks.selected p)

private theorem selectedArray_at (v : Fin n) :
    (selectedArray p).get v = OriginalMarks.selected p v := Vector.getElem_ofFn v.isLt

/-- Use the old price and mark vectors to select added marks, then refill
the existing spanning tree. -/
noncomputable def run (p : OriginalMarks.Prepared es s k) (pos : ∀ i, 0 < (es i).cost)
    (hk : 0 < k) (d : Nat) (hd : 0 < d) (G A multiplier : ℝ≥0) : Stage es p := by
  let first := OriginalMarks.first p pos hk
  let prepared := HardMarks.prepareReal (edges es) first.label k d G A multiplier (selectedArray p)
  let hard := prepared.hard
  have keep : ∀ v, OriginalMarks.selected p v = true → hard.get v = true := by
    intro v hv
    let marks := marked first.label (OriginalMarks.selected p)
    have spec := HardMarks.hardMask_exact (edges es) first.label k d hd G A multiplier
      0 multiplier rfl (selectedArray p) marks
      (fun x => by rw [selectedArray_at]; exact (marked_at first.label (OriginalMarks.selected p) x).symm) v
    exact spec.mpr ⟨number first.label v,.refl,.inl ((marked_at _ _ _).mpr hv)⟩
  exact ⟨first,prepared,OriginalMarks.refill p pos hk hard.get keep⟩

theorem run_exact (p : OriginalMarks.Prepared es s k) (pos : ∀ i, 0 < (es i).cost)
    (hk : 0 < k) (d : Nat) (hd : 0 < d) (G A multiplier : ℝ≥0) (H₀ : ℝ) :
    let result := run p pos hk d hd G A multiplier
    let input := hardeningInput (edges es) result.old.label k d hd G A multiplier H₀
    let Q := marked result.old.label (OriginalMarks.selected p)
    (∀ v, result.hard.get v = true ↔ input.hard Q (number result.old.label v)) ∧
    (∀ v, RealGroupingGuard.Nearest input.edges Q (number result.old.label v) (result.old.label v)) ∧
    (∀ v, RealGroupingGuard.Nearest input.edges (input.hard Q)
      (number result.old.label v) (result.radii.label v)) := by
  intro result input Q
  have flags (v : Fin n) : result.hard.get v = true ↔ input.hard Q (number result.old.label v) :=
    HardMarks.hardMask_exact (edges es) result.old.label k d hd G A multiplier H₀ multiplier rfl
      (selectedArray p) Q (fun x => by rw [selectedArray_at]; exact (marked_at _ _ _).symm) v
  refine ⟨flags,?_,?_⟩
  · intro v
    exact nearest_ranked (k := k) es result.old.label d hd G A multiplier H₀ _ Q
      (fun x => (marked_at _ _ x).symm) v _ (result.old.exact v)
  · intro v
    exact nearest_ranked (k := k) es result.old.label d hd G A multiplier H₀ _ (input.hard Q)
      flags v _ (result.radii.exact v)

private noncomputable def atRank (prices values : Fin n → ℝ≥0) (i : Nat) : ℝ≥0 :=
  if bound : i < n then values ((NativeGrouping.order prices).symm ⟨i,bound⟩) else 0

private theorem atRank_number (prices values : Fin n → ℝ≥0) (v : Fin n) :
    atRank prices values (number prices v) = values v := by
  rw [atRank, dite_eq_left (number_bound prices v)]
  exact congrArg values ((NativeGrouping.order prices).symm_apply_apply v)

/-- The original candidate arc crossing between surviving bodies has a
computed receiving budget large enough for the sender's new radius. -/
theorem crossing_budget (p : OriginalMarks.Prepared es s k) (pos : ∀ i, 0 < (es i).cost)
    (hk : 0 < k) (d : Nat) (hd : 0 < d) (G A multiplier : ℝ≥0) (H₀ : ℝ)
    (scale : ℝ≥0 → ℝ≥0) (ratio : ∀ q, (scale q : ℝ) = (q : ℝ) / (2 * H₀))
    (x y : Fin n) (w : ℝ≥0) (edge : OriginalMarks.Arc es x w y) :
    let result := run p pos hk d hd G A multiplier
    let u := result.old.label
    let input := hardeningInput (edges es) u k d hd G A multiplier H₀
    let Q := marked u (OriginalMarks.selected p)
    input.Constants →
    RealGroupingGuard.Candidate input.oldPrice input.G (number u x) w (number u y) →
    result.hard.get x = false → result.hard.get y = false →
    NativeGrouping.before u x y = true →
    number u y ∉ input.body Q (number u x) →
    let floor := scale (HardBudgets.leastWeight 0 (edges es))
    let budget := (HardBudgets.budgetTable (edges es) u k d G A result.hard floor).get y
    64 * (result.radii.label x : ℝ) ≤ budget ∧ (budget : ℝ) ≤ (result.radii.label y : ℝ) / H₀ := by
  intro result u input Q constants candidate hx hy order apart floor budget
  obtain ⟨flags,first,refilled⟩ := run_exact p pos hk d hd G A multiplier H₀
  change ∀ v, result.hard.get v = true ↔ input.hard Q (number u v) at flags
  let r := atRank u result.radii.label
  have reads (v : Fin n) : r (number u v) = result.radii.label v := atRank_number _ _ v
  have old : ∀ v < input.n, RealGroupingGuard.Nearest input.edges Q v (input.oldPrice v) := by
    intro z bounded
    obtain ⟨v,rfl⟩ := number_surjective_below u bounded
    have exact := first v
    change RealGroupingGuard.Nearest input.edges Q (number u v) (u v) at exact
    rw [NativeGrouping.oldPrice_number]
    exact exact
  have newR : ∀ v < input.n, RealGroupingGuard.Nearest input.edges (input.hard Q) v (r v) := by
    intro z bounded
    obtain ⟨v,rfl⟩ := number_surjective_below u bounded
    rw [reads]
    exact refilled v
  have xp : ¬input.hard Q (number u x) := by rw [← flags x, hx]; decide
  have yp : ¬input.hard Q (number u y) := by rw [← flags y, hy]; decide
  have sorted : number u x < number u y := by
    rw [← (NativeGrouping.embedding u).compares x y] at order
    exact of_decide_eq_true order
  have real := input.guarded_physical_edge (r := r) constants
    (NativeGrouping.hardening_stable (edges es) u k d hd G A multiplier H₀) old newR
    ((arc_ranked (k := k) es u d hd G A multiplier H₀ x y w).mpr edge)
    candidate xp yp sorted apart
  obtain ⟨_,_,_,_,_,_,_,_,lower,upper⟩ := real
  have exactBudget : (budget : ℝ) = input.budget Q (number u y) :=
    HardBudgets.budgetTable_exact (edges es) u k d hd G A multiplier H₀ result.hard Q flags floor
      (HardBudgets.floor_exact (edges es) u k d hd G A multiplier H₀ scale ratio) y
  rw [exactBudget]
  rw [reads] at lower upper
  exact ⟨lower,upper⟩

structure Geometry (es : OriginalMarks.Original n m) (p : OriginalMarks.Prepared es s k) where
  stage : Stage es p
  budget : Vector ℝ≥0 n
  bodyCount : Nat
  owner : Vector (Option (Fin bodyCount)) n

/-- The cached hardening result supplies both the grant table and the indexed
body partition after the second nearest-mark pass. -/
noncomputable def geometry (p : OriginalMarks.Prepared es s k) (pos : ∀ i, 0 < (es i).cost)
    (hk : 0 < k) (d : Nat) (hd : 0 < d) (G A multiplier : ℝ≥0)
    (scale : ℝ≥0 → ℝ≥0) : Geometry es p :=
  let stage := run p pos hk d hd G A multiplier
  let floor := scale (HardBudgets.leastWeight 0 (edges es))
  let input := stage.marking
  let labels := NativeBodies.labels (edges es) input.keep input.hard input.tags
  let dense := NativeBodies.dense (NativeBodies.sparse labels input.hard input.tags)
  ⟨stage,HardBudgets.fromPrepared stage.old.label input floor,dense.size,dense.owner⟩

theorem geometry_budget (p : OriginalMarks.Prepared es s k) (pos : ∀ i, 0 < (es i).cost)
    (hk : 0 < k) (d : Nat) (hd : 0 < d) (G A multiplier : ℝ≥0) (H₀ : ℝ)
    (scale : ℝ≥0 → ℝ≥0) (ratio : ∀ q, (scale q : ℝ) = (q : ℝ) / (2 * H₀)) (v : Fin n) :
    let g := geometry p pos hk d hd G A multiplier scale
    let u := g.stage.old.label
    let input := hardeningInput (edges es) u k d hd G A multiplier H₀
    let Q := marked u (OriginalMarks.selected p)
    (g.budget.get v : ℝ) = input.budget Q (number u v) := by
  intro g u input Q
  have flags := (run_exact p pos hk d hd G A multiplier H₀).1
  let floor := scale (HardBudgets.leastWeight 0 (edges es))
  have reads : g.budget = HardBudgets.budgetTable (edges es) u k d G A g.stage.hard floor := rfl
  rw [reads]
  exact HardBudgets.budgetTable_exact (edges es) u k d hd G A multiplier H₀ g.stage.hard Q flags floor
    (HardBudgets.floor_exact (edges es) u k d hd G A multiplier H₀ scale ratio) v

theorem geometry_body (p : OriginalMarks.Prepared es s k) (pos : ∀ i, 0 < (es i).cost)
    (hk : 0 < k) (d : Nat) (hd : 0 < d) (G A multiplier : ℝ≥0) (H₀ : ℝ)
    (scale : ℝ≥0 → ℝ≥0) (x y : Fin n) :
    let g := geometry p pos hk d hd G A multiplier scale
    let u := g.stage.old.label
    let input := hardeningInput (edges es) u k d hd G A multiplier H₀
    let Q := marked u (OriginalMarks.selected p)
    ∀ i : Fin g.bodyCount, g.owner.get x = some i →
      (g.owner.get y = some i ↔ number u y ∈ input.body Q (number u x)) := by
  intro g u input Q i owner
  have spec := NativeBodies.native_dense_exact (edges es) u k d hd G A multiplier H₀ (Q := Q)
    multiplier rfl (selectedArray p) (fun v => by rw [selectedArray_at]; exact (marked_at _ _ _).symm)
    (x := x) (y := y) (i := i)
  exact spec owner

theorem geometry_body_size (p : OriginalMarks.Prepared es s k) (pos : ∀ i, 0 < (es i).cost)
    (hk : 0 < k) (d : Nat) (hd : 0 < d) (G A multiplier : ℝ≥0) (H₀ : ℝ)
    (scale : ℝ≥0 → ℝ≥0) :
    let g := geometry p pos hk d hd G A multiplier scale
    ∀ i : Fin g.bodyCount, ((List.finRange n).filter fun v =>
      decide (g.owner.get v = some i)).length < 2*d := by
  intro g i
  let u := g.stage.old.label
  let Q := marked u (OriginalMarks.selected p)
  have model := HardMarks.native_model (edges es) u k d hd G A multiplier H₀
  have flags := (run_exact p pos hk d hd G A multiplier H₀).1
  exact NativeBodies.dense_body_size (edges es) u k d hd G A multiplier H₀ (Q := Q)
    model flags (NativeBodies.nativeDense (edges es) u k d G A multiplier (selectedArray p)) i

theorem source_hard (p : OriginalMarks.Prepared es s k) (pos : ∀ i, 0 < (es i).cost)
    (hk : 0 < k) (d : Nat) (hd : 0 < d) (G A multiplier : ℝ≥0) :
    (run p pos hk d hd G A multiplier).hard.get s = true := by
  have flags := (run_exact p pos hk d hd G A multiplier 0).1 s
  exact flags.mpr ⟨number (run p pos hk d hd G A multiplier).old.label s,
    .refl,.inl ⟨s,rfl,p.pick.source⟩⟩

end UndirectedSSSP.HardeningPipeline
