import SSSP.Hardening

/-! Protected words have length at most five times their endpoint distance. -/
namespace UndirectedSSSP.Protected
open UndirectedSSSP.Hardening
variable {V : Type v} {D : Type u} [Length D]
local instance : Std.Associative (α := D) (· + ·) := ⟨Length.assoc⟩
local instance : Std.Commutative (α := D) (· + ·) := ⟨Length.comm⟩
local instance : Trans (α := D) LE.le LE.le LE.le := ⟨Length.trans⟩

def twice (a : D) := a + a
def triple (a : D) := a + a + a
def five (a : D) := triple a + twice a
def potential (d r : V → D) (x : V) := triple (d x) + twice (r x)

private theorem twice_mono {a b : D} (h : a ≤ b) : twice a ≤ twice b :=
  Length.add_mono h h

private theorem triple_mono {a b : D} (h : a ≤ b) : triple a ≤ triple b :=
  Length.add_mono (Length.add_mono h h) h

/-- The application has 64 d(host) ≤ 64 d(site) + radius.
Only the weaker inequality with coefficient three is used here. -/
inductive Step (d r : V → D) : V → D → V → Prop
  | tight (x y : V) (w : D) (exactStep : d y = d x + w)
      (radius : r x ≤ r y + w) : Step d r x w y
  | hook (x y : V) (w : D) (hard : r x = 0) (nearest : r y = w)
      (low : triple (d x) ≤ triple (d y) + w) : Step d r x w y

theorem step_bound {d r : V → D} {x y : V} {w : D} (e : Step d r x w y) :
    potential d r x + w ≤ potential d r y := by
  cases e with
  | tight =>
    rename_i hd hr
    calc
      potential d r x + w = (triple (d x) + w) + twice (r x) := by
        unfold potential; ac_rfl
      _ ≤ (triple (d x) + w) + twice (r y + w) :=
        Length.add_mono (Length.refl _) (twice_mono hr)
      _ = potential d r y := by unfold potential triple twice; rw [hd]; ac_rfl
  | hook =>
    rename_i hx hy low
    unfold potential
    rw [hx,hy]
    simp only [twice, Length.add_zero]
    calc
      triple (d x) + w ≤ (triple (d y) + w) + w := Length.add_mono low (Length.refl _)
      _ = triple (d y) + (w+w) := by ac_rfl

/-- The claim applies to any contiguous word, with its own initial vertex. -/
theorem telescope {d r : V → D} {s x : V} {v : D}
    (p : Walk (Step d r) s x v) : potential d r s + v ≤ potential d r x := by
  induction p with
  | nil => rw [Length.add_zero]; exact Length.refl _
  | @snoc x v w y _ e ih =>
    calc
      potential d r s + (v+w) = (potential d r s + v) + w := by ac_rfl
      _ ≤ potential d r x + w := Length.add_mono ih (Length.refl _)
      _ ≤ potential d r y := step_bound e

/-- A closed chain has zero total physical length. In the positive quotient
this excludes every nonempty closed chain. -/
theorem closed_word {d r : V → D} {s : V} {v : D} (p : Walk (Step d r) s s v) :
    v ≤ 0 := by
  apply Length.cancel (c := potential d r s)
  rw [Length.comm v, Length.zero_add]
  exact telescope p

/-- Source distance and distance to a set are both 1-Lipschitz. -/
theorem fivefold {d r : V → D} {s x : V} {v delta : D}
    (p : Walk (Step d r) s x v) (ds : d x ≤ d s + delta) (rs : r x ≤ r s + delta) :
    v ≤ five delta := by
  apply Length.cancel (c := potential d r s)
  calc
    v + potential d r s = potential d r s + v := Length.comm _ _
    _ ≤ potential d r x := telescope p
    _ ≤ triple (d s + delta) + twice (r s + delta) :=
      Length.add_mono (triple_mono ds) (twice_mono rs)
    _ = five delta + potential d r s := by unfold potential five triple twice; ac_rfl

/-- Charging a radial word to the two endpoint radii and an actual walk
between their hosts. The bound is independent of the number of owner changes. -/
theorem host_bound {d r : V → D} {s x : V} {v bridge : D}
    (p : Walk (Step d r) s x v) (arm : d x ≤ d s + (r s + bridge + r x)) :
    v ≤ r s + triple bridge + five (r x) := by
  apply Length.cancel (c := potential d r s)
  calc
    v + potential d r s = potential d r s + v := Length.comm _ _
    _ ≤ potential d r x := telescope p
    _ ≤ triple (d s + (r s + bridge + r x)) + twice (r x) :=
      Length.add_mono (triple_mono arm) (Length.refl _)
    _ = (r s + triple bridge + five (r x)) + potential d r s := by
      unfold potential five triple twice; ac_rfl

end UndirectedSSSP.Protected
