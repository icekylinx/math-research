import Mathlib.Order.MinMax

/-! Bottleneck certificates for the nearest-mark preprocessing routine. -/
namespace UndirectedSSSP.Bottleneck

variable {V : Type u} {W : Type v} [LinearOrder W]

inductive Path (step : V → V → Prop) : V → V → Prop
  | nil (v) : Path step v v
  | cons {a b c} : step a b → Path step b c → Path step a c

def Below (edge : V → W → V → Prop) (a : W) (x y : V) : Prop :=
  ∃ w, edge x w y ∧ w ≤ a

theorem Path.append {r : V → V → Prop} {x y z : V}
    (p : Path r x y) (q : Path r y z) : Path r x z := by
  induction p with
  | nil => exact q
  | cons e p ih => exact .cons e (ih q)

theorem Path.replace {r t : V → V → Prop} (sub : ∀ {x y}, r x y → Path t x y)
    {x y : V} (p : Path r x y) : Path t x y := by
  induction p with
  | nil => exact .nil _
  | cons e p ih => exact (sub e).append ih

theorem Path.mono {r t : V → V → Prop} (sub : ∀ {x y}, r x y → t x y)
    {x y : V} (p : Path r x y) : Path t x y :=
  p.replace (fun h => .cons (sub h) (.nil _))

def Minimax (edge : V → W → V → Prop) (marked : V → Prop) (b : V → W) : Prop :=
  ∀ x a, b x ≤ a ↔ ∃ q, marked q ∧ Path (Below edge a) x q

/-- An MST's path bottleneck certificate suffices for all marked sets at once. -/
theorem threshold_equivalence {g tree : V → W → V → Prop}
    (included : ∀ {x w y}, tree x w y → g x w y)
    (sub : ∀ {x w y}, g x w y → Path (Below tree w) x y) (a : W) (x y : V) :
    Path (Below g a) x y ↔ Path (Below tree a) x y := by
  constructor
  · apply Path.replace
    rintro i j ⟨w, e, h⟩
    exact (sub e).mono (fun ⟨v, f, hv⟩ => ⟨v, f, hv.trans h⟩)
  · apply Path.mono
    rintro i j ⟨w, e, h⟩
    exact ⟨w, included e, h⟩

theorem full_minimax {g tree : V → W → V → Prop}
    (included : ∀ {x w y}, tree x w y → g x w y)
    (sub : ∀ {x w y}, g x w y → Path (Below tree w) x y)
    {marked : V → Prop} {b : V → W} (hm : Minimax tree marked b) :
    Minimax g marked b := by
  intro x a
  rw [hm x a]
  exact exists_congr (fun q => and_congr_right (fun _ =>
    (threshold_equivalence included sub a x q).symm))

theorem edge_upper {edge : V → W → V → Prop} {marked : V → Prop} {b : V → W}
    (hm : Minimax edge marked b) {x y : V} {w : W} (e : edge x w y) :
    b x ≤ max w (b y) := by
  obtain ⟨q, hq, path⟩ := (hm y (max w (b y))).mp (le_max_right _ _)
  exact (hm x _).mpr ⟨q, hq, .cons ⟨w, e, le_max_left _ _⟩ path⟩

/-- A sublevel edge out of a positive plateau stays at the identical price. -/
theorem edge_plateau {edge : V → W → V → Prop} {marked : V → Prop} {b : V → W}
    (symm : ∀ {x y w}, edge x w y → edge y w x)
    (hm : Minimax edge marked b) {x y : V} {w : W}
    (e : edge x w y) (h : w < b x) : b y = b x := by
  have up := edge_upper hm e
  have down := edge_upper hm (symm e)
  rw [max_eq_right h.le] at down
  apply le_antisymm down
  rcases le_max_iff.mp up with falseCase | lower
  · exact (not_le_of_gt h falseCase).elim
  · exact lower

/-- The replacement tree path of a light graph edge stays inside one strict
plateau. Its vertices share the initial price and every edge is strictly lighter. -/
theorem strict_component {edge tree : V → W → V → Prop}
    {marked : V → Prop} {b : V → W}
    (symm : ∀ {x y w}, tree x w y → tree y w x)
    (hm : Minimax tree marked b)
    (sub : ∀ {x w y}, edge x w y → Path (Below tree w) x y)
    {x y : V} {w : W} (e : edge x w y) (h : w < b x) :
    Path (fun i j => b i = b x ∧ b j = b x ∧
      ∃ v, tree i v j ∧ v < b x) x y := by
  suffices aux : ∀ {i j}, Path (Below tree w) i j → b i = b x →
      Path (fun k l => b k = b x ∧ b l = b x ∧
        ∃ v, tree k v l ∧ v < b x) i j from aux (sub e) rfl
  intro i j p
  induction p with
  | nil => exact fun _ => .nil _
  | cons step _ ih =>
    rintro hi
    obtain ⟨v, he, hv⟩ := step
    have hvx := hv.trans_lt h
    have hn := edge_plateau (edge := tree) (b := b) symm hm he (lt_of_lt_of_eq hvx hi.symm)
    exact .cons ⟨hi, hn.trans hi, v, he, hvx⟩ (ih (hn.trans hi))

end UndirectedSSSP.Bottleneck
