import SSSP.Hardening

/-! Correctness of the original-edge output certificate, including zero weights,
parallel edges and unreachable vertices. Edge identifiers index the input
records, so two parallel edges remain distinguishable in a returned tree. -/
namespace UndirectedSSSP.OriginalOutput
open UndirectedSSSP.Hardening (Length)

structure Edge (V : Type v) (D : Type u) where
  left : V
  right : V
  weight : D

abbrev Graph (V : Type v) (D : Type u) (Id : Type i) := Id → Option (Edge V D)

variable {V : Type v} {D : Type u} {Id : Type i} [Length D]

/-- An incidence of the named input edge in either direction. -/
def Incident (graph : Graph V D Id) (id : Id) (x : V) (w : D) (y : V) : Prop :=
  ∃ e, graph id = some e ∧ e.weight = w ∧
    ((e.left = x ∧ e.right = y) ∨ (e.left = y ∧ e.right = x))

omit [Length D] in
theorem Incident.reverse {g : Graph V D Id} {id x w y} (h : Incident g id x w y) :
    Incident g id y w x := by
  obtain ⟨e, he, hw, hxy⟩ := h
  exact ⟨e, he, hw, hxy.symm⟩

/-- A walk of the stated exact cost, allowing only the specified incidences. -/
inductive Walk (g : Graph V D Id) (allow : V → Id → V → Prop) (source : V) : V → D → Prop where
  | nil : Walk g allow source source 0
  | snoc {x y p w id} (earlier : Walk g allow source x p) (inc : Incident g id x w y)
      (ok : allow x id y) : Walk g allow source y (p + w)

abbrev OriginalWalk (g : Graph V D Id) (s v : V) (w : D) :=
  Walk g (fun _ _ _ => True) s v w

def Reachable (g : Graph V D Id) (s v : V) : Prop := ∃ w, OriginalWalk g s v w

def IsDistance (g : Graph V D Id) (s v : V) (d : D) : Prop :=
  OriginalWalk g s v d ∧ ∀ w, OriginalWalk g s v w → d ≤ w

theorem Walk.forget {g : Graph V D Id} {allow s v w} (h : Walk g allow s v w) :
    OriginalWalk g s v w := by
  induction h with
  | nil => exact .nil
  | snoc _ e _ ih => exact .snoc ih e trivial

theorem Walk.append {g : Graph V D Id} {allow s u v a b}
    (first : Walk g allow s u a) (second : Walk g allow u v b) : Walk g allow s v (a + b) := by
  induction second with
  | nil => simpa only [Length.add_zero] using first
  | snoc _ e ok ih =>
    simpa only [← Length.assoc] using (Walk.snoc ih e ok)

structure Output (V : Type v) (D : Type u) (Id : Type i) where
  label : V → Option D
  parent : V → Option (V × Id)
  rank : V → Nat

def UsesParent (o : Output V D Id) (p : V) (id : Id) (v : V) : Prop :=
  o.parent v = some (p, id)

/-- These are local checks on the supplied labels and original edge IDs.
They do not mention a previously computed shortest path or a distance oracle. -/
structure Valid (g : Graph V D Id) (s : V) (o : Output V D Id) : Prop where
  sourceLabel : o.label s = some 0
  sourceParent : o.parent s = none
  unreachableParent : ∀ {v}, o.label v = none → o.parent v = none
  bellman : ∀ {p id v w dp}, Incident g id p w v → o.label p = some dp →
    ∃ dv, o.label v = some dv ∧ dv ≤ dp + w
  tree : ∀ {v dv}, v ≠ s → o.label v = some dv →
    ∃ p id dp w, UsesParent o p id v ∧ Incident g id p w v ∧ o.label p = some dp ∧
      dv = dp + w ∧ o.rank p < o.rank v

variable {g : Graph V D Id} {s : V} {o : Output V D Id}

theorem Valid.attained_by_parents (good : Valid g s o) {v d} (hv : o.label v = some d) :
    Walk g (UsesParent o) s v d := by
  have onRank : ∀ n (x : V) (dx : D), o.rank x < n → o.label x = some dx →
      Walk g (UsesParent o) s x dx := by
    intro n
    induction n with
    | zero => intro x dx hx; omega
    | succ n ih =>
      intro x dx hx hlabel
      by_cases hroot : x = s
      · subst x
        have hd : dx = 0 := Option.some.inj (hlabel.symm.trans good.sourceLabel)
        subst dx
        exact .nil
      · obtain ⟨p, id, dp, w, hp, he, hdp, hdx, hr⟩ := good.tree hroot hlabel
        subst dx
        exact .snoc (ih p dp (by omega) hdp) he hp
  exact onRank (o.rank v+1) v d (by omega) hv

theorem Valid.bound_every_walk (good : Valid g s o) {v w} (path : OriginalWalk g s v w) :
    ∃ d, o.label v = some d ∧ d ≤ w := by
  induction path with
  | nil => exact ⟨0, good.sourceLabel, Length.refl _⟩
  | snoc _ inc _ ih =>
    obtain ⟨dp, hp, hdist⟩ := ih
    obtain ⟨dv, hv, hb⟩ := good.bellman inc hp
    exact ⟨dv, hv, Length.trans hb (Length.add_mono hdist (Length.refl _))⟩

theorem Valid.exact (good : Valid g s o) {v d} (hv : o.label v = some d) :
    IsDistance g s v d := by
  refine ⟨(good.attained_by_parents hv).forget, ?_⟩
  intro w h
  obtain ⟨dv, hlabel, hbound⟩ := good.bound_every_walk h
  exact Option.some.inj (hlabel.symm.trans hv) ▸ hbound

theorem Valid.unreachable_iff (good : Valid g s o) (v : V) :
    o.label v = none ↔ ¬ Reachable g s v := by
  constructor
  · rintro hnone ⟨w, path⟩
    obtain ⟨_, hv, _⟩ := good.bound_every_walk path
    simp [hnone] at hv
  · intro h
    cases hv : o.label v with
    | none => rfl
    | some d => exact (h ⟨d, (good.exact hv).1⟩).elim

/-- Every actual parent pointer at a finite site decreases its rank. -/
theorem Valid.parent_decreases (good : Valid g s o) {p id v}
    (hp : UsesParent o p id v) : o.rank p < o.rank v := by
  have hroot : v ≠ s := by
    intro h
    subst v
    change o.parent s = some (p, id) at hp
    simp [good.sourceParent] at hp
  cases hv : o.label v with
  | none =>
    have he := good.unreachableParent hv
    change o.parent v = some (p, id) at hp
    simp [he] at hp
  | some dv =>
    obtain ⟨u, j, _, _, used, _, _, _, hr⟩ := good.tree hroot hv
    have hpair := Option.some.inj (used.symm.trans hp)
    have he : u = p := congrArg Prod.fst hpair
    simpa [he] using hr

/-- In an undirected multigraph the same edge ID cannot be used in both
directions by the returned tree, including a self-loop. -/
theorem Valid.no_opposite_parents (good : Valid g s o) {p q id}
    (one : UsesParent o p id q) (two : UsesParent o q id p) : False := by
  have hp := good.parent_decreases one
  have hq := good.parent_decreases two
  omega

/-- An actual source walk equipped with the exterior writes guaranteed on
its interbody edges. The equation references the path cost built by the
constructors; no array of true distances is passed to this predicate. -/
inductive ReceivedPath {B : Type uB} (g : Graph V D Id) (body : V → B)
    (exterior : V → Option D) (source : V) : V → D → Prop where
  | nil : ReceivedPath g body exterior source source 0
  | snoc {x y id p w} (prev : ReceivedPath g body exterior source x p)
      (edge : Incident g id x w y) (received : body x ≠ body y → exterior y = some (p + w)) :
      ReceivedPath g body exterior source y (p + w)

def LocalCandidate {B : Type uB} (g : Graph V D Id) (body : V → B) (exterior : V → Option D)
    (part : B) (x : V) (d : D) : Prop :=
  ∃ y a b, body y = part ∧ exterior y = some a ∧
    Walk g (fun u _ v => body u = part ∧ body v = part) y x b ∧ a + b = d

/-- The last exterior crossing supplies an exact local candidate, including
when this physical path had entered and left the same body earlier. -/
theorem ReceivedPath.last_entry {B : Type uB} {body : V → B} {exterior : V → Option D}
    {part : B} {x : V} {d : D} (path : ReceivedPath g body exterior s x d)
    (root_outside : body s ≠ part) (inside : body x = part) :
    LocalCandidate g body exterior part x d := by
  induction path with
  | nil => exact (root_outside inside).elim
  | @snoc x y id p w _ e rec ih =>
    by_cases previous : body x = part
    · obtain ⟨a, b, z, ha, hseed, hwalk, heq⟩ := ih previous
      refine ⟨a, b, z+w, ha, hseed, .snoc hwalk e ⟨previous, inside⟩, ?_⟩
      simp only [← Length.assoc, heq]
    · have diff : body x ≠ body y := fun h => previous (h.trans inside)
      exact ⟨y, p+w, 0, inside, rec diff, .nil, Length.add_zero _⟩

theorem LocalCandidate.feasible {B : Type uB} {body : V → B} {exterior : V → Option D}
    {part : B} {v : V} {d : D} (candidate : LocalCandidate g body exterior part v d)
    (rawFeasible : ∀ y w, exterior y = some w → OriginalWalk g s y w) :
    OriginalWalk g s v d := by
  obtain ⟨y, a, b, _, he, hl, rfl⟩ := candidate
  exact (rawFeasible y a he).append hl.forget

/-- A multisource local minimum is an exact *global* distance when a
shortest physical path has made its registered exterior writes. -/
theorem final_body_exact {B : Type uB} {body : V → B} {exterior : V → Option D}
    {part : B} {v : V} {trueValue outValue : D}
    (path : ReceivedPath g body exterior s v trueValue) (root_outside : body s ≠ part)
    (inside : body v = part) (shortest : IsDistance g s v trueValue)
    (rawFeasible : ∀ y w, exterior y = some w → OriginalWalk g s y w)
    (chosen : LocalCandidate g body exterior part v outValue)
    (minimum : ∀ c, LocalCandidate g body exterior part v c → outValue ≤ c) :
    IsDistance g s v outValue := by
  refine ⟨chosen.feasible rawFeasible, ?_⟩
  have bound := minimum trueValue (path.last_entry root_outside inside)
  intro c walk
  exact Length.trans bound (shortest.2 c walk)

end UndirectedSSSP.OriginalOutput
