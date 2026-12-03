import NativeLastWrites
import SSSP.ProtectedWalk

/-! Selected hard demands and final body entries are well founded in
the physical potential. The last crossing can originate in any other
body of the positive source component. -/

noncomputable section

namespace UndirectedSSSP.NativeShortestDependencies

open scoped NNReal
open NativeSelectedPaths (graph)
open OriginalOutput (Incident Walk OriginalWalk IsDistance)

variable {n m k : Nat} {s : Fin n} {es : OriginalMarks.Original n m}
variable {p : OriginalMarks.Prepared es s k} (geometry : HardeningPipeline.Geometry es p)

abbrev radius := geometry.stage.radii.label

def height (dist : Fin n → ℝ≥0) (v : Fin n) : ℝ≥0 :=
  Protected.potential dist (radius geometry) v

private theorem edge_at (i : Fin m) : (HardeningPipeline.edges es).get i =
    ⟨(es i).x,(es i).y,(es i).cost⟩ := Vector.getElem_ofFn i.isLt

private theorem arc_of_incident {x y : Fin n} {i : Fin m} {w : ℝ≥0}
    (edge : Incident (graph es) i x w y) : OriginalMarks.Arc es x w y := by
  obtain ⟨e,stored,weight,ends⟩ := edge
  have storedEdge := Option.some.inj stored
  subst e
  rw [edge_at] at weight ends
  exact ⟨i,weight,ends.imp id And.symm⟩


private theorem append_arc {x y z : Fin n} {a b : ℝ≥0}
    (first : Hardening.Walk (OriginalMarks.Arc es) x y a)
    (last : Hardening.Walk (OriginalMarks.Arc es) y z b) :
    Hardening.Walk (OriginalMarks.Arc es) x z (a+b) := by
  induction last with
  | nil => simpa only [add_zero] using first
  | snoc _ edge prior => simpa only [add_assoc] using Hardening.Walk.snoc prior edge

/-- The actual hardening label is 1-Lipschitz on original numbered
incidences. The proof prepends this edge to an attained hard arm. -/
theorem radius_le_of_edge {x y : Fin n} {i : Fin m} {w : ℝ≥0}
    (edge : Incident (graph es) i x w y) :
    radius geometry x ≤ radius geometry y+w := by
  let table := geometry.stage.radii
  obtain ⟨q,marked,arm⟩ := (table.exact y).1
  have one : Hardening.Walk (OriginalMarks.Arc es) x y w := by
    simpa only [zero_add] using
      (show Hardening.Walk (OriginalMarks.Arc es) x y (0+w) from .snoc .nil (arc_of_incident edge))
  have reach := (table.exact x).2 q _ marked (append_arc one arm)
  simpa [add_comm,radius,table] using reach

theorem edge_height_lt (dist : Fin n → ℝ≥0) {x y : Fin n} {i : Fin m} {w : ℝ≥0}
    (edge : Incident (graph es) i x w y) (positive : 0<w) (tight : dist x+w = dist y) :
    height geometry dist x < height geometry dist y :=
  (lt_add_of_pos_right _ positive).trans_le
    (Protected.step_bound (.tight x y w tight.symm (radius_le_of_edge geometry edge)))

theorem low_hook_height_lt (dist : Fin n → ℝ≥0) {x y : Fin n}
    (hard : radius geometry x = 0) (positive : 0<radius geometry y)
    (low : Protected.triple (dist x) ≤ Protected.triple (dist y) + radius geometry y) :
    height geometry dist x < height geometry dist y :=
  (lt_add_of_pos_right _ positive).trans_le
    (Protected.step_bound (.hook x y _ hard rfl low))

/-- The last entrance and the suffix of an actual shortest path, with
the earlier potential of the selected external writer. -/
structure Crossing (dist : Fin n → ℝ≥0) (body : Fin geometry.bodyCount) (v : Fin n) where
  tail : Fin n
  head : Fin n
  id : Fin m
  weight : ℝ≥0
  rest : ℝ≥0
  outside : geometry.owner.get tail ≠ some body
  inside : geometry.owner.get head = some body
  edge : Incident (graph es) id tail weight head
  pathToTail : OriginalWalk (graph es) s tail (dist tail)
  first : dist tail+weight=dist head
  suffix : Walk (graph es) (fun a _ b => geometry.owner.get a = some body ∧ geometry.owner.get b = some body)
    head v rest
  length : dist head+rest=dist v
  earlier : height geometry dist tail < height geometry dist v

private theorem walk_height (dist : Fin n → ℝ≥0) (metric : ∀ v, IsDistance (graph es) s v (dist v))
    {u v : Fin n} {base w : ℝ≥0} (prefixPath : OriginalWalk (graph es) s u base)
    (path : OriginalWalk (graph es) u v w) (exactPath : base+w=dist v) :
    height geometry dist u ≤ height geometry dist v := by
  induction path with
  | nil => exact le_rfl
  | @snoc x y q w id previous e _ ih =>
    have pathToX := prefixPath.append previous
    have last : OriginalWalk (graph es) x y w := by
      simpa only [zero_add] using (show OriginalWalk (graph es) x y (0+w) from .snoc .nil e trivial)
    have endExact : IsDistance (graph es) s y ((base+q)+w) := by
      rw [add_assoc,exactPath]
      exact metric y
    have prefixExact := BodyAssembly.shortest_prefix pathToX last endExact
    have eq : base+q=dist x := le_antisymm (prefixExact.2 _ (metric x).1) ((metric x).2 _ pathToX)
    have step : dist x+w=dist y := by rw [← eq,add_assoc,exactPath]
    exact (ih eq).trans ((le_add_of_nonneg_right (zero_le : 0≤w)).trans
      (Protected.step_bound (.tight x y w step.symm (radius_le_of_edge geometry e))))

theorem last_crossing (dist : Fin n → ℝ≥0) (metric : ∀ v, IsDistance (graph es) s v (dist v))
    (positive : ∀ i, 0 < (es i).cost) (source : geometry.owner.get s = none)
    {v : Fin n} {body : Fin geometry.bodyCount} (inside : geometry.owner.get v = some body) :
    Nonempty (Crossing geometry dist body v) := by
  have outside : geometry.owner.get s ≠ some body := by simp [source]
  obtain ⟨x,y,i,a,w,q,excluded,included,previous,e,suffix,eq⟩ :=
    BodyAssembly.last_crossing (metric v).1 outside inside
  have toHead : OriginalWalk (graph es) s y (a+w) := previous.snoc e trivial
  have bestHead := BodyAssembly.shortest_prefix toHead suffix.forget (eq.symm ▸ metric v)
  have headEq : a+w=dist y := le_antisymm (bestHead.2 _ (metric y).1) ((metric y).2 _ toHead)
  have one : OriginalWalk (graph es) x y w := by
    simpa only [zero_add] using (show OriginalWalk (graph es) x y (0+w) from .snoc .nil e trivial)
  have bestTail := BodyAssembly.shortest_prefix previous one bestHead
  have tailEq : a=dist x := le_antisymm (bestTail.2 _ (metric x).1) ((metric x).2 _ previous)
  have edgeWeight : (es i).cost=w := by
    obtain ⟨row,stored,cost,_⟩ := e
    have existsRow : (HardeningPipeline.edges es).get i = row := Option.some.inj stored
    rw [← existsRow] at cost
    simpa only [edge_at] using cost
  have later := edge_height_lt geometry dist e (edgeWeight ▸ positive i) (tailEq ▸ headEq)
  have stem : dist y+q=dist v := by simpa only [headEq] using eq
  exact ⟨⟨x,y,i,w,q,excluded,included,e,tailEq ▸ previous,tailEq ▸ headEq,suffix,stem,
    later.trans_le (walk_height geometry dist metric (headEq ▸ toHead) suffix.forget stem)⟩⟩


/-- A finite order for the actual role induction. Equal physical
potentials do not create dependencies. -/
def lower (dist : Fin n → ℝ≥0) (v : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun x => height geometry dist x < height geometry dist v)

theorem smaller_rank (dist : Fin n → ℝ≥0) {x y : Fin n}
    (earlier : height geometry dist x < height geometry dist y) :
    (lower geometry dist x).card < (lower geometry dist y).card := by
  have inside : lower geometry dist x ⊆ lower geometry dist y := by
    intro v mem
    have prior := (Finset.mem_filter.mp mem).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,prior.trans earlier⟩
  have different : lower geometry dist x ≠ lower geometry dist y := by
    intro same
    have found : x ∈ lower geometry dist y := Finset.mem_filter.mpr ⟨Finset.mem_univ _,earlier⟩
    rw [← same] at found
    exact (lt_irrefl _) (Finset.mem_filter.mp found).2
  exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨inside,different⟩)

theorem height_wellFounded (dist : Fin n → ℝ≥0) :
    WellFounded (fun x y : Fin n => height geometry dist x < height geometry dist y) :=
  Subrelation.wf (fun h => smaller_rank geometry dist h)
    (measure (fun v => (lower geometry dist v).card)).wf

/-- Induct over demanded senders using only their strictly earlier
original dependencies. Multiple E/H demands at one site are proved
together. -/
theorem demands (dist : Fin n → ℝ≥0) (ready : Fin n → Prop)
    (step : ∀ v, (∀ x, height geometry dist x < height geometry dist v → ready x) → ready v) :
    ∀ v, ready v := fun v => (height_wellFounded geometry dist).induction v step

end UndirectedSSSP.NativeShortestDependencies
