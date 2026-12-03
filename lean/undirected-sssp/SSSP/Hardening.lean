import Std

/-! Persistence of marked-set distances when entire near components are marked.
The ordered nonnegative length type need not have division or subtraction. -/
namespace UndirectedSSSP.Hardening

class Length (D : Type u) extends Zero D, Add D, LE D where
  refl : ∀ a : D, a ≤ a
  trans : ∀ {a b c : D}, a ≤ b → b ≤ c → a ≤ c
  total : ∀ a b : D, a ≤ b ∨ b ≤ a
  nonneg : ∀ a : D, 0 ≤ a
  zero_add : ∀ a : D, 0 + a = a
  add_zero : ∀ a : D, a + 0 = a
  assoc : ∀ a b c : D, a + b + c = a + (b + c)
  comm : ∀ a b : D, a + b = b + a
  add_mono : ∀ {a b c d : D}, a ≤ b → c ≤ d → a + c ≤ b + d
  cancel : ∀ {a b c : D}, a + c ≤ b + c → a ≤ b

variable {D : Type u} [Length D] {V : Type v}

private theorem part_left (a b : D) : a ≤ a + b := by
  have h := Length.add_mono (Length.refl a) (Length.nonneg b)
  simpa only [Length.add_zero] using h

private theorem part_right (a b : D) : b ≤ a + b := by
  rw [Length.comm]
  exact part_left _ _

/-- The edge relation retains the weight of each incidence. -/
inductive Walk (edge : V → D → V → Prop) (s : V) : V → D → Prop
  | nil : Walk edge s s 0
  | snoc : Walk edge s x p → edge x w y → Walk edge s y (p + w)

def Lipschitz (edge : V → D → V → Prop) (u : V → D) :=
  ∀ {x w y}, edge x w y → u x ≤ u y + w ∧ u y ≤ u x + w

/-- The two inequalities are the only metric facts used from the old distances. -/
theorem walk_prices {edge : V → D → V → Prop} {u : V → D}
    (hu : Lipschitz edge u) {s x : V} {p : D} (path : Walk edge s x p) :
    u s ≤ u x + p ∧ u x ≤ u s + p := by
  induction path with
  | nil => simp only [Length.add_zero]; exact ⟨Length.refl _, Length.refl _⟩
  | @snoc x p w y _ e ih =>
    have he := hu e
    constructor
    · have h := Length.trans ih.1 (Length.add_mono he.1 (Length.refl p))
      rw [Length.assoc, Length.comm w p] at h
      exact h
    · have h := Length.trans he.2 (Length.add_mono ih.2 (Length.refl w))
      rw [Length.assoc] at h
      exact h

/-- A short near edge. Each endpoint price is positive, the edge is no longer
than either endpoint price, and the two prices are within a factor of three. -/
structure Near (u : V → D) (x : V) (w : D) (y : V) : Prop where
  positiveLeft : ¬ u x ≤ 0
  positiveRight : ¬ u y ≤ 0
  weightLeft : w ≤ u x
  weightRight : w ≤ u y
  ratioLeft : u x ≤ u y + u y + u y
  ratioRight : u y ≤ u x + u x + u x

private theorem beyond {c b x : D} (short : ¬ c ≤ b + b) (hx : c ≤ x + b) :
    ¬ x ≤ b := by
  intro h
  exact short (Length.trans hx (Length.add_mono h (Length.refl b)))

private theorem ratio {c b x y : D} (short : ¬ c ≤ b + b)
    (hx : x ≤ c + b) (hy : c ≤ y + b) : x ≤ y + y + y := by
  have hby : b ≤ y := (Length.total b y).resolve_right (beyond short hy)
  exact Length.trans hx (Length.trans (Length.add_mono hy (Length.refl b))
      (Length.add_mono (Length.add_mono (Length.refl y) hby) hby))

/-- Every edge on a path shorter than half the initial price is near. -/
theorem short_walk_is_near {edge : V → D → V → Prop} {u : V → D}
    (hu : Lipschitz edge u) {s x : V} {p : D} (path : Walk edge s x p)
    (short : ¬ u s ≤ p + p) :
    Walk (fun a w b => edge a w b ∧ Near u a w b) s x p := by
  induction path with
  | nil => exact .nil
  | @snoc x p w y prev e ih =>
    let b := p + w
    have hp : p ≤ b := part_left _ _
    have hw : w ≤ b := part_right _ _
    have px := walk_prices (edge := edge) (u := u) hu prev
    have py := walk_prices (edge := edge) (u := u) hu (Walk.snoc prev e)
    have xl := Length.trans px.1 (Length.add_mono (Length.refl _) hp)
    have xu := Length.trans px.2 (Length.add_mono (Length.refl _) hp)
    have xlarge := beyond short xl
    have ylarge := beyond short py.1
    have bx : b ≤ u x := (Length.total _ _).resolve_right xlarge
    have by' : b ≤ u y := (Length.total _ _).resolve_right ylarge
    have prevShort : ¬ u s ≤ p + p :=
      fun h => short (Length.trans h (Length.add_mono hp hp))
    exact .snoc (ih prevShort) ⟨e,
      fun h => xlarge (Length.trans h (Length.nonneg _)),
      fun h => ylarge (Length.trans h (Length.nonneg _)),
      Length.trans hw bx, Length.trans hw by',
      ratio short xu py.1, ratio short py.2 xl⟩

/-- Marking a union of near components cannot reduce an unmarked site's
distance by more than a factor of two. The statement covers every walk to
every new hard site, so it does not require an attaining minimum. -/
theorem half_radius {edge : V → D → V → Prop} {u : V → D}
    (hu : Lipschitz edge u) (hard : V → Prop)
    (closed : ∀ {x w y}, edge x w y → Near u x w y → hard y → hard x)
    {s x : V} {p : D} (soft : ¬ hard s) (hx : hard x) (path : Walk edge s x p) :
    u s ≤ p + p := by
  apply Classical.byContradiction
  intro short
  have nearPath := short_walk_is_near (edge := edge) (u := u) hu path short
  have back : hard s := by
    clear short path
    induction nearPath with
    | nil => exact hx
    | snoc _ e ih => exact ih (closed e.1 e.2 hx)
  exact soft back

end UndirectedSSSP.Hardening
