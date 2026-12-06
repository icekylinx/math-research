import SSSP.OriginalOutput

/-! Original-ID walk projection and exact lifting through zero-weight components.
The formal quotient first retains all projected IDs, including positive loops.
Deleting such loops preserves optimal costs by the final theorem. -/
namespace UndirectedSSSP.ZeroContraction
open UndirectedSSSP.Hardening (Length)
open UndirectedSSSP.OriginalOutput

variable {V : Type v} {C : Type c} {D : Type d} {Id : Type i} [Length D]

def projected (q : V → C) (g : Graph V D Id) : Graph C D Id := fun id =>
  (g id).map fun e => ⟨q e.left, q e.right, e.weight⟩

omit [Length D] in
theorem project_edge (g : Graph V D Id) (q : V → C) {id x w y}
    (inc : Incident g id x w y) : Incident (projected q g) id (q x) w (q y) := by
  obtain ⟨e, found, rfl, ends⟩ := inc
  refine ⟨⟨q e.left,q e.right,e.weight⟩, by simp [projected,found], rfl, ?_⟩
  rcases ends with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact Or.inl ⟨rfl,rfl⟩
  · exact Or.inr ⟨rfl,rfl⟩

omit [Length D] in
theorem lift_edge (g : Graph V D Id) (q : V → C) {id a w b}
    (inc : Incident (projected q g) id a w b) :
    ∃ x y, q x = a ∧ q y = b ∧ Incident g id x w y := by
  obtain ⟨e, found, hw, ends⟩ := inc
  cases hg : g id with
  | none => simp [projected,hg] at found
  | some original =>
    have eq : (⟨q original.left,q original.right,original.weight⟩ : Edge C D) = e := by
      apply Option.some.inj
      simpa [projected,hg] using found
    subst e
    rcases ends with ⟨hl,hr⟩ | ⟨hl,hr⟩
    · exact ⟨original.left,original.right,hl,hr,original,hg,hw,Or.inl ⟨rfl,rfl⟩⟩
    · exact ⟨original.right,original.left,hr,hl,original,hg,hw,Or.inr ⟨rfl,rfl⟩⟩

theorem project_walk (q : V → C) {g : Graph V D Id} {s v w} (path : OriginalWalk g s v w) :
    OriginalWalk (projected q g) (q s) (q v) w := by
  induction path with
  | nil => exact .nil
  | snoc _ inc _ ih => exact .snoc ih (project_edge g q inc) trivial

theorem lift_walk (q : V → C) {g : Graph V D Id}
    (fiber : ∀ x y, q x = q y → OriginalWalk g x y 0) {s v w}
    (path : OriginalWalk (projected q g) (q s) v w) :
    ∀ y, q y = v → OriginalWalk g s y w := by
  induction path with
  | nil => exact fun y h => fiber s y h.symm
  | snoc _ inc _ ih =>
    intro y hy
    obtain ⟨x,z,hx,hz,old⟩ := lift_edge g q inc
    have head := Walk.snoc (ih x hx) old trivial
    have tail := fiber z y (hz.trans hy.symm)
    simpa only [Length.add_zero] using head.append tail

theorem exact_iff (q : V → C) (g : Graph V D Id)
    (fiber : ∀ x y, q x = q y → OriginalWalk g x y 0) (s v : V) (d : D) :
    IsDistance (projected q g) (q s) (q v) d ↔ IsDistance g s v d := by
  constructor
  · rintro ⟨existsPath, lower⟩
    exact ⟨lift_walk q fiber existsPath v rfl, fun w path => lower w (project_walk q path)⟩
  · rintro ⟨existsPath,lower⟩
    exact ⟨project_walk q existsPath, fun w path => lower w (lift_walk q fiber path v rfl)⟩

theorem reachable_iff (q : V → C) (g : Graph V D Id)
    (fiber : ∀ x y, q x = q y → OriginalWalk g x y 0) (s v : V) :
    Reachable (projected q g) (q s) (q v) ↔ Reachable g s v := by
  constructor
  · rintro ⟨w,p⟩
    exact ⟨w,lift_walk q fiber p v rfl⟩
  · rintro ⟨w,p⟩
    exact ⟨w,project_walk q p⟩

theorem reverse_walk {g : Graph V D Id} {s x w} (path : OriginalWalk g s x w) :
    OriginalWalk g x s w := by
  induction path with
  | nil => exact .nil
  | @snoc x y p w id _ edge _ ih =>
    have single : OriginalWalk g y x w := by
      simpa only [Length.zero_add] using
        (Walk.snoc (Walk.nil (g := g) (allow := fun _ _ _ => True) (source := y)) edge.reverse trivial)
    simpa only [Length.comm w p] using single.append ih

/-- The genuine zero-distance connected components of the original graph.
A zero walk in nonnegative weights may use only zero-length edges. -/
def zeroSetoid (g : Graph V D Id) : Setoid V where
  r := fun x y => OriginalWalk g x y 0
  iseqv :=
    ⟨fun _ => .nil, fun h => reverse_walk h, fun h k => by
      simpa only [Length.zero_add] using h.append k⟩

def zeroClass (g : Graph V D Id) (x : V) : Quotient (zeroSetoid g) := Quotient.mk _ x

theorem class_fiber (g : Graph V D Id) {x y : V} (same : zeroClass g x = zeroClass g y) :
    OriginalWalk g x y 0 := Quotient.exact same

/-- No connectivity or precomputed distance oracle occurs in this quotient
equivalence. Its class map is defined by original zero-length walks. -/
theorem zero_classes_exact (g : Graph V D Id) (s v : V) (d : D) :
    IsDistance (projected (zeroClass g) g) (zeroClass g s) (zeroClass g v) d ↔
    IsDistance g s v d := exact_iff (zeroClass g) g (fun _ _ h => class_fiber g h) s v d

theorem zero_edge_same_class {g : Graph V D Id} {id x y}
    (edge : Incident g id x 0 y) : zeroClass g x = zeroClass g y := by
  apply Quotient.sound
  change OriginalWalk g x y 0
  simpa only [Length.zero_add] using
    (Walk.snoc (Walk.nil (g := g) (allow := fun _ _ _ => True) (source := x)) edge trivial)

theorem surviving_crossing_nonzero {g : Graph V D Id} {id a b w}
    (edge : Incident (projected (zeroClass g) g) id a w b) (distinct : a ≠ b) : w ≠ 0 := by
  intro eq
  subst w
  obtain ⟨x,y,hx,hy,old⟩ := lift_edge g (zeroClass g) edge
  exact distinct (hx.symm.trans ((zero_edge_same_class old).trans hy))

def withoutLoops [DecidableEq V] (g : Graph V D Id) : Graph V D Id := fun id => do
  let e ← g id
  if e.left = e.right then none else some e

omit [Length D] in
theorem preserves_nonloop [DecidableEq V] {g : Graph V D Id} {id x y w}
    (inc : Incident g id x w y) (diff : x ≠ y) : Incident (withoutLoops g) id x w y := by
  obtain ⟨e, he, hw, ends⟩ := inc
  have different : e.left ≠ e.right := by
    rcases ends with ⟨a,b⟩ | ⟨a,b⟩
    · simpa only [a,b] using diff
    · simpa only [a,b] using Ne.symm diff
  exact ⟨e,by simp [withoutLoops,he,different],hw,ends⟩

omit [Length D] in
theorem old_edge [DecidableEq V] {g : Graph V D Id} {id x w y}
    (inc : Incident (withoutLoops g) id x w y) : Incident g id x w y := by
  obtain ⟨e,found,hw,ends⟩ := inc
  cases hg : g id with
  | none => simp [withoutLoops,hg] at found
  | some old =>
    by_cases diff : old.left = old.right
    · simp [withoutLoops,hg,diff] at found
    · have he : old = e := by simpa [withoutLoops,hg,diff] using found
      exact ⟨e,he ▸ hg,hw,ends⟩

theorem restore [DecidableEq V] {g : Graph V D Id} {s x w}
    (p : OriginalWalk (withoutLoops g) s x w) : OriginalWalk g s x w := by
  induction p with
  | nil => exact .nil
  | snoc _ inc _ ih => exact .snoc ih (old_edge inc) trivial

theorem drop_loops [DecidableEq V] {g : Graph V D Id} {s x w}
    (p : OriginalWalk g s x w) : ∃ d, d ≤ w ∧ OriginalWalk (withoutLoops g) s x d := by
  induction p with
  | nil => exact ⟨0,Length.refl _,.nil⟩
  | @snoc x y a e id _ inc _ ih =>
    obtain ⟨d, lower, good⟩ := ih
    by_cases same : x = y
    · subst y
      have add := Length.add_mono lower (Length.nonneg e)
      exact ⟨d,by simpa only [Length.add_zero] using add,good⟩
    · exact ⟨d+e,Length.add_mono lower (Length.refl e),.snoc good (preserves_nonloop inc same) trivial⟩

theorem withoutLoops_exact_iff [DecidableEq V] (g : Graph V D Id)
    (antisymm : ∀ {a b : D}, a ≤ b → b ≤ a → a = b) (s v : V) (d : D) :
    IsDistance (withoutLoops g) s v d ↔ IsDistance g s v d := by
  constructor
  · rintro ⟨p,least⟩
    refine ⟨restore p,?_⟩
    intro w original
    obtain ⟨z,hz,q⟩ := drop_loops original
    exact Length.trans (least z q) hz
  · rintro ⟨p,least⟩
    obtain ⟨z,hz,q⟩ := drop_loops p
    have eq := antisymm hz (least z (restore q))
    exact ⟨eq ▸ q, fun w h => least w (restore h)⟩

end UndirectedSSSP.ZeroContraction
