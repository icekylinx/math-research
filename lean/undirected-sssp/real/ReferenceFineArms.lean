import ReferenceRadialArms
import HandledBodyAssembly

/-! A bare quotient keeps each original edge identifier and price. Recover a
tight tree in that quotient and charge only its selected edges for their two
fine arms, then add the last fine arm at an original vertex. -/

noncomputable section

namespace UndirectedSSSP.ReferenceFineArms

open scoped NNReal
open OriginalOutput (Edge OriginalWalk Incident IsDistance)
open Discovery (Record)

variable {n m q k : Nat} {edges : OriginalSSSP.Edges n m} {source : Fin n}

/-- Data of a fine forest with paid arms, with whole-edge bottleneck facts
expressed on the original radial auxiliary rows. -/
structure Fine (edges : OriginalSSSP.Edges n m) (source : Fin n) (q k : Nat) where
  host : Fin n → Fin q
  mark : Fin q → Fin n
  source_mark : mark (host source) = source
  length : Fin n → ℝ≥0
  radius : Fin n → ℝ≥0
  walk : ∀ x, OriginalWalk (OriginalSSSP.Graph edges) (mark (host x)) x (length x)
  length_le : ∀ x, length x ≤ k * radius x
  crossing : ∀ (id : Fin m), host (edges.get id).left ≠ host (edges.get id).right →
    radius (edges.get id).left ≤ (edges.get id).weight ∧
    radius (edges.get id).right ≤ (edges.get id).weight
  radius_le : ∀ {x price}, OriginalWalk (OriginalSSSP.Graph edges) source x price → radius x ≤ price

namespace Fine

variable (fine : Fine edges source q k)

/-- Use an unchanged bare weight and index at every projected row. -/
def bare : OriginalSSSP.Edges q m :=
  edges.map (fun e => ⟨fine.host e.left, fine.host e.right, e.weight⟩)

private theorem bare_get (id : Fin m) :
    (fine.bare.get id) =
      ⟨fine.host (edges.get id).left,fine.host (edges.get id).right,(edges.get id).weight⟩ :=
  Vector.getElem_map _ id.isLt

private theorem literal {r : Nat} {B : OriginalSSSP.Edges r m} {id : Fin m}
    {x y : Fin r} {w : ℝ≥0} (row : Incident (OriginalSSSP.Graph B) id x w y) :
    (B.get id).weight = w ∧
      (((B.get id).left=x ∧ (B.get id).right=y) ∨ ((B.get id).left=y ∧ (B.get id).right=x)) := by
  obtain ⟨e,read,weight,ends⟩ := row
  have actual : B.get id = e := Option.some.inj read
  subst e
  exact ⟨weight,ends⟩

theorem project_walk {x : Fin n} {price : ℝ≥0}
    (path : OriginalWalk (OriginalSSSP.Graph edges) source x price) :
    OriginalWalk (OriginalSSSP.Graph fine.bare) (fine.host source) (fine.host x) price := by
  induction path with
  | nil => exact .nil
  | @snoc x y p w id prior row _ ih =>
    obtain ⟨weight,ends⟩ := literal row
    apply OriginalOutput.Walk.snoc (id := id) ih _ trivial
    refine ⟨fine.bare.get id,rfl,?_,?_⟩
    · rw [fine.bare_get]
      exact weight
    · rw [fine.bare_get]
      rcases ends with ⟨a,b⟩ | ⟨a,b⟩
      · exact .inl ⟨congrArg fine.host a,congrArg fine.host b⟩
      · exact .inr ⟨congrArg fine.host a,congrArg fine.host b⟩

/-- Read lifted prices only at selected tree identifiers. The traversal
cannot select a loop, but a loop's definition keeps its original weight. -/
def liftPrice (id : Fin m) : ℝ≥0 :=
  let e := edges.get id
  if fine.host e.left = fine.host e.right then e.weight
  else fine.length e.left + e.weight + fine.length e.right

theorem liftPrice_le (id : Fin m) :
    fine.liftPrice id ≤ (2 * (k : ℝ≥0) + 1) * (edges.get id).weight := by
  classical
  simp only [liftPrice]
  split
  · exact le_mul_of_one_le_left (zero_le) (by exact le_add_left le_rfl)
  · rename_i apart
    obtain ⟨left,right⟩ := fine.crossing id apart
    let w := (edges.get id).weight
    calc
      fine.length (edges.get id).left + w + fine.length (edges.get id).right ≤
          k * w + w + k * w :=
        add_le_add
          (add_le_add (le_trans (fine.length_le _) (mul_le_mul_of_nonneg_left left zero_le)) le_rfl)
          (le_trans (fine.length_le _) (mul_le_mul_of_nonneg_left right zero_le))
      _ = (2 * (k : ℝ≥0) + 1) * w := by ring

theorem liftPrice_ge (id : Fin m) : (edges.get id).weight ≤ fine.liftPrice id := by
  simp only [liftPrice]
  split
  · rfl
  · exact (le_add_left le_rfl).trans (le_add_right le_rfl)

private theorem liftEdge {id : Fin m} {a b : Fin q} {cost : ℝ≥0}
    (row : Incident (OriginalSSSP.Graph fine.bare) id a cost b) :
    ∃ pay, OriginalWalk (OriginalSSSP.Graph edges) (fine.mark a) (fine.mark b) pay ∧
      pay ≤ fine.liftPrice id := by
  obtain ⟨_,ends⟩ := literal row
  rw [fine.bare_get] at ends
  let e := edges.get id
  by_cases same : fine.host e.left = fine.host e.right
  · have ab : a=b := by
      rcases ends with ⟨lo,hi⟩ | ⟨hi,lo⟩
      · exact lo.symm.trans (same.trans hi)
      · exact lo.symm.trans (same.symm.trans hi)
    subst b
    exact ⟨0,.nil,zero_le⟩
  · have physical : Incident (OriginalSSSP.Graph edges) id e.left e.weight e.right :=
      ⟨e,rfl,rfl,.inl ⟨rfl,rfl⟩⟩
    have paid := ((fine.walk e.left).snoc physical trivial).append
      (HostReference.reverse_walk (fine.walk e.right))
    have L : fine.liftPrice id = fine.length e.left + e.weight + fine.length e.right := by
      unfold liftPrice
      rw [ite_eq_right same]
    rcases ends with ⟨lo,hi⟩ | ⟨hi,lo⟩
    · exact ⟨fine.liftPrice id,lo ▸ hi ▸ L.symm ▸ paid,le_rfl⟩
    · exact ⟨fine.liftPrice id,hi ▸ lo ▸ L.symm ▸ HostReference.reverse_walk paid,le_rfl⟩

private def rootSeed (root : Fin q) (x : Fin q) : Option ℝ≥0 :=
  if x=root then some 0 else none

private theorem seed_walk {B : OriginalSSSP.Edges q m} {root x : Fin q} {price : ℝ≥0} :
    BodyAssembly.SeedWalk (BodyAssembly.weightedRows B) (rootSeed root) x price ↔
      OriginalWalk (OriginalSSSP.Graph B) root x price := by
  constructor
  · intro path
    induction path with
    | @start v p seed =>
      unfold rootSeed at seed
      split at seed
      · rename_i equal
        subst v
        have z := Option.some.inj seed
        subst p
        exact .nil
      · contradiction
    | step _ row ih =>
      obtain ⟨i,incidence⟩ := (BodyAssembly.weightedRows_match B _ _ _).mp row
      exact .snoc ih incidence trivial
  · intro path
    induction path with
    | nil => exact .start (by simp [rootSeed])
    | snoc _ row _ ih =>
      exact .step ih ((BodyAssembly.weightedRows_match B _ _ _).mpr ⟨_,row⟩)

def bareLabels : Vector (Option ℝ≥0) q :=
  HandledBodyDijkstra.solve (BodyAssembly.weightedRows fine.bare) (rootSeed (fine.host source))

private theorem bareLabels_correct :
    TightTreeRecovery.LabelsCorrect fine.bare (fine.host source) fine.bareLabels := by
  have good := HandledBodyAssembly.local_exact
    (BodyAssembly.weightedRows fine.bare) (rootSeed (fine.host source))
  constructor
  · intro v d label
    obtain ⟨attained,least⟩ := good.1 label
    exact ⟨seed_walk.mp attained, fun _ p => least (seed_walk.mpr p)⟩
  · intro v d path
    cases found : fine.bareLabels.get v with
    | some a => exact ⟨a,rfl⟩
    | none => exact False.elim ((good.2 v |>.mp found) ⟨d,seed_walk.mpr path⟩)


private abbrev Step := Record (Fin q) (Fin m)

private def trace : List (Step (q := q) (m := m)) :=
  let rows := OriginalRows.build fine.bare
  (TightTreeRecovery.treeRun fine.bare rows.get (fine.host source) fine.bareLabels).records

private abbrev bareRows : Fin q → List (Fin q × Fin m) := (OriginalRows.build fine.bare).get

private theorem trace_records :
    fine.trace = Discovery.run (TightTreeRecovery.tight fine.bare fine.bareRows fine.bareLabels)
      Finset.univ [TightTreeRecovery.rootRecord (fine.host source)] :=
  TightTreeRecovery.tree_records _ _ _ _ (OriginalRows.row_mass fine.bare).le

private theorem trace_nodup : (Discovery.sites fine.trace).Nodup := by
  rw [fine.trace_records]
  exact Discovery.unique _ _ _

private theorem parent_order {hn : Nat} {I : Type*} (adj : Fin hn → List (Fin hn × I))
    (unseen : Finset (Fin hn)) (todo : List (Record (Fin hn) I))
    (ready : ∀ r∈todo, ∀ p d, r.parent=some (p,d) → p∉unseen) :
    (Discovery.run adj unseen todo).Pairwise (fun a b => ∀ d, a.parent≠some (b.site,d)) := by
  induction unseen,todo using Discovery.run.induct adj with
  | case1 => simp [Discovery.run]
  | case2 available head rest fresh ih =>
    rw [Discovery.run,dite_eq_left fresh,List.pairwise_cons]
    constructor
    · intro b later d parent
      have belongs := Discovery.fresh adj (available.erase head.site) (Discovery.children adj head++rest) b.site
        (List.mem_map.mpr ⟨b,later,rfl⟩)
      exact ready head List.mem_cons_self b.site d parent (Finset.mem_of_mem_erase belongs)
    · apply ih
      intro r h p d parent
      rcases List.mem_append.mp h with new | old
      · obtain ⟨⟨y,id⟩,_,rfl⟩ := List.mem_map.mp new
        have eq : head.site=p := congrArg Prod.fst (Option.some.inj parent)
        exact eq ▸ Finset.notMem_erase head.site available
      · intro available
        exact ready r (List.mem_cons_of_mem _ old) p d parent (Finset.mem_of_mem_erase available)
  | case3 available head rest stale ih =>
    rw [Discovery.run,dite_eq_right stale]
    exact ih (fun r h _ _ => ready r (List.mem_cons_of_mem _ h) _ _)

private theorem trace_parent_order :
    fine.trace.Pairwise (fun a b => ∀ d, a.parent≠some (b.site,d)) := by
  rw [fine.trace_records]
  apply parent_order
  intro r member
  rw [List.mem_singleton] at member
  subst r
  intro p id bad
  contradiction

private theorem trace_kind {r : Step (q := q) (m := m)} (found : r ∈ fine.trace) :
    r = TightTreeRecovery.rootRecord (fine.host source) ∨
    ∃ p ∈ fine.trace, ∃ id,
      r.parent = some (p.site,id) ∧ r.depth = p.depth+1 ∧
      (r.site,id) ∈ TightTreeRecovery.tight fine.bare fine.bareRows fine.bareLabels p.site := by
  rw [fine.trace_records] at found ⊢
  rcases Discovery.provenance _ _ _ _ found with root | ⟨p,used,child⟩
  · exact .inl (List.mem_singleton.mp root)
  · obtain ⟨⟨x,id⟩,edge,equal⟩ := List.mem_map.mp child
    subst r
    exact .inr ⟨p,used,id,rfl,rfl,edge⟩

private def write (table : Vector ℝ≥0 q) (r : Step (q := q) (m := m)) : Vector ℝ≥0 q :=
  let price := match r.parent with
    | none => 0
    | some (p,id) => table.get p + fine.liftPrice id
  table.set r.site.val price r.site.isLt

/-- Lift the selected parent edge of each discovered fine representative.
The lifted cost is stored once, leaving the original path implicit. -/
def lifted : Vector ℝ≥0 q :=
  fine.trace.foldl fine.write (Vector.replicate q 0)


/-- The tight trace has at most one record for each quotient site. The
lifted pass writes one entry per record and reads one edge ID per child. -/
theorem lifted_records_le : fine.trace.length ≤ q := by
  exact (TightTreeRecovery.work_counts fine.bare fine.bareRows (fine.host source) fine.bareLabels
    (OriginalRows.row_mass fine.bare).le).2.2.2

private theorem write_at (table : Vector ℝ≥0 q) (r : Step (q := q) (m := m)) :
    (fine.write table r).get r.site = match r.parent with
      | none => 0
      | some (p,id) => table.get p + fine.liftPrice id :=
  Vector.getElem_set_self _

private theorem write_other (table : Vector ℝ≥0 q) (r : Step (q := q) (m := m))
    (x : Fin q) (other : r.site ≠ x) :
    (fine.write table r).get x = table.get x :=
  Vector.getElem_set_ne r.site.isLt x.isLt (fun eq => other (Fin.ext eq))

private theorem fold_other (table : Vector ℝ≥0 q) (rs : List (Step (q := q) (m := m)))
    (x : Fin q) (absent : x ∉ Discovery.sites rs) :
    (rs.foldl fine.write table).get x = table.get x := by
  induction rs generalizing table with
  | nil => rfl
  | cons r later ih =>
    rw [List.foldl_cons, ih (fine.write table r) (fun h => absent (List.mem_cons_of_mem _ h))]
    exact fine.write_other table r x (fun e => absent (List.mem_cons.mpr (.inl e.symm)))

private theorem lifted_value {r : Step (q := q) (m := m)} (found : r ∈ fine.trace)
    (distinct : ∀ p id, r.parent=some (p,id) → r.site≠p) :
    fine.lifted.get r.site = match r.parent with
      | none => 0
      | some (p,id) => fine.lifted.get p + fine.liftPrice id := by
  obtain ⟨pre,post,split⟩ := List.append_of_mem found
  let table := pre.foldl fine.write (Vector.replicate q 0)
  have unique := fine.trace_nodup
  rw [split,Discovery.sites,List.map_append,List.map_cons] at unique
  have xMissing : r.site ∉ Discovery.sites post :=
    (List.nodup_cons.mp (List.nodup_append.mp unique).2.1).1
  have laterOrder : (r :: post).Pairwise (fun a b => ∀ id, a.parent ≠ some (b.site,id)) := by
    have sorted := fine.trace_parent_order
    rw [split] at sorted
    exact (List.pairwise_append.mp sorted).2.1
  have unfolded (v : Fin q) : fine.lifted.get v =
      (post.foldl fine.write (fine.write table r)).get v := by
    rw [lifted,split,List.foldl_append,List.foldl_cons]
  cases parent : r.parent with
  | none => rw [unfolded,fine.fold_other _ _ _ xMissing,fine.write_at,parent]
  | some data =>
    obtain ⟨p,id⟩ := data
    have pMissing : p ∉ Discovery.sites post := by
      intro occurs
      obtain ⟨rr,inPost,site⟩ := List.mem_map.mp occurs
      exact (List.pairwise_cons.mp laterOrder).1 rr inPost id (site.symm ▸ parent)
    rw [unfolded r.site,fine.fold_other _ _ _ xMissing,fine.write_at,parent]
    change table.get p + fine.liftPrice id = fine.lifted.get p + fine.liftPrice id
    rw [unfolded p,fine.fold_other _ _ _ pMissing,fine.write_other _ _ _ (distinct _ _ parent)]

private theorem parent_distinct {r : Step (q := q) (m := m)} (found : r ∈ fine.trace)
    (p : Fin q) (id : Fin m) (parent : r.parent=some (p,id)) : r.site≠p := by
  rcases fine.trace_kind found with root | ⟨prior,used,j,priorId,depth,_⟩
  · rw [root] at parent
    contradiction
  · have same := Option.some.inj (priorId.symm.trans parent)
    have pr : prior.site=p := congrArg Prod.fst same
    intro eq
    have unique := fine.trace_nodup
    have sameSite : prior.site = r.site := pr.trans eq.symm
    have injective := List.inj_on_of_nodup_map (f := Record.site) unique
    have sameRecord := injective used found sameSite
    rw [sameRecord] at depth
    omega

private theorem discovered {x : Fin q} {v : ℝ≥0}
    (atLabel : fine.bareLabels.get x = some v) : ∃ r ∈ fine.trace, r.site=x := by
  have route := TightTreeRecovery.shortest_tight fine.bareLabels_correct le_antisymm
    (OriginalRows.incidence fine.bare) (fine.bareLabels_correct.exact atLabel).1 atLabel
  have inTrace : x ∈ Discovery.sites fine.trace := by
    clear atLabel
    induction route with
    | nil =>
      rw [fine.trace_records,Discovery.run,dite_eq_left (Finset.mem_univ _)]
      exact List.mem_cons_self
    | @snoc a b _ _ id _ _ allowed ih =>
      rw [fine.trace_records] at ih ⊢
      obtain ⟨rec,found,site⟩ := List.mem_map.mp ih
      subst a
      exact Discovery.closed _ _ _ rec found b id allowed (Finset.mem_univ _)
  exact List.mem_map.mp inTrace

private theorem lifted_bounds_aux (depth : Nat) :
    ∀ r ∈ fine.trace, r.depth=depth →
    ∀ {v : ℝ≥0}, fine.bareLabels.get r.site = some v →
      v ≤ fine.lifted.get r.site ∧
      fine.lifted.get r.site ≤ (2 * (k : ℝ≥0) + 1) * v ∧
      ∃ cost, OriginalWalk (OriginalSSSP.Graph edges) source (fine.mark r.site) cost ∧
        cost ≤ fine.lifted.get r.site := by
  induction depth using Nat.strong_induction_on with
  | ind depth ih =>
    intro r found rank v label
    have paid := fine.lifted_value found (fine.parent_distinct found)
    rcases fine.trace_kind found with root | ⟨p,used,id,parent,child,tight⟩
    · subst r
      change fine.lifted.get (fine.host source) = 0 at paid
      change fine.bareLabels.get (fine.host source) = some v at label
      have z := Option.some.inj (label.symm.trans (fine.bareLabels_correct.source_zero le_antisymm))
      subst v
      simp only [TightTreeRecovery.rootRecord]
      rw [paid,fine.source_mark,mul_zero]
      exact ⟨le_rfl,le_rfl,0,.nil,le_rfl⟩
    · obtain ⟨inRow,prior,atParent,atChild⟩ := (TightTreeRecovery.tight_iff _ _ _ _ _ _).mp tight
      have edge := (OriginalRows.incidence fine.bare p.site r.site id).mp inRow
      have smaller : p.depth < depth := by omega
      obtain ⟨lower,upper,cost,route,bound⟩ := ih p.depth smaller p used rfl atParent
      have edgePrice : (fine.bare.get id).weight = (edges.get id).weight := by rw [fine.bare_get]
      obtain ⟨charge,step,charge_le⟩ := fine.liftEdge edge
      rw [parent] at paid
      rw [Option.some.inj (label.symm.trans atChild),edgePrice,paid]
      exact ⟨add_le_add lower (fine.liftPrice_ge id),
        (add_le_add upper (fine.liftPrice_le id)).trans (by rw [mul_add]),
        cost+charge,route.append step,add_le_add bound charge_le⟩

theorem lifted_bounds {x : Fin q} {v : ℝ≥0} (label : fine.bareLabels.get x = some v) :
    v ≤ fine.lifted.get x ∧ fine.lifted.get x ≤ (2 * (k : ℝ≥0) + 1) * v ∧
      ∃ cost, OriginalWalk (OriginalSSSP.Graph edges) source (fine.mark x) cost ∧
        cost ≤ fine.lifted.get x := by
  obtain ⟨r,found,rfl⟩ := fine.discovered label
  exact fine.lifted_bounds_aux r.depth r found rfl label

/-- Share all fine-mark prices and append one fine arm at each original
radial vertex. -/
def upper : Vector ℝ≥0 n :=
  let marks := fine.lifted
  Vector.ofFn (fun x => marks.get (fine.host x) + fine.length x)

theorem upper_get (x : Fin n) :
    fine.upper.get x = fine.lifted.get (fine.host x) + fine.length x :=
  Vector.getElem_ofFn x.isLt

theorem upper_bounds {x : Fin n} {J : ℝ≥0}
    (exactJ : IsDistance (OriginalSSSP.Graph edges) source x J) :
    J ≤ fine.upper.get x ∧ fine.upper.get x ≤ (3 * (k : ℝ≥0) + 1) * J := by
  have view := fine.project_walk exactJ.1
  obtain ⟨v,label⟩ := fine.bareLabels_correct.reachable view
  have small : v≤J := (fine.bareLabels_correct.exact label).2 _ view
  obtain ⟨_,charged,cost,paid,charge⟩ := fine.lifted_bounds label
  have main := exactJ.2 _ (paid.append (fine.walk x))
  rw [fine.upper_get]
  refine ⟨main.trans (add_le_add charge le_rfl),?_⟩
  calc
    fine.lifted.get (fine.host x) + fine.length x ≤ (2 * (k : ℝ≥0) + 1) * J + k * J :=
      add_le_add (charged.trans (mul_le_mul_of_nonneg_left small zero_le))
        ((fine.length_le x).trans (mul_le_mul_of_nonneg_left (fine.radius_le exactJ.1) zero_le))
    _ = (3 * (k : ℝ≥0) + 1) * J := by ring

theorem upper_scale {x : Fin n} {J r0 : ℝ≥0}
    (exactJ : IsDistance (OriginalSSSP.Graph edges) source x J)
    (refines : fine.radius x ≤ r0) (radial : r0 ≤ J) :
    max (fine.lifted.get (fine.host x)) r0 ≤ fine.upper.get x ∧
      fine.upper.get x ≤ ((k : ℝ≥0) + 1) * max (fine.lifted.get (fine.host x)) r0 := by
  have within := fine.upper_bounds exactJ
  constructor
  · apply max_le _ (radial.trans within.1)
    rw [fine.upper_get]
    exact le_add_right le_rfl
  · let level := max (fine.lifted.get (fine.host x)) r0
    rw [fine.upper_get]
    calc
      fine.lifted.get (fine.host x) + fine.length x ≤ level + k * level :=
        add_le_add (le_max_left _ _)
          ((fine.length_le x).trans (mul_le_mul_of_nonneg_left (refines.trans (le_max_right _ _)) zero_le))
      _ = ((k : ℝ≥0)+1) * level := by ring

end Fine


open ReferenceDetours (Host)
open ReferenceRadialAuxiliary (compile project J J_exact)

variable {N M K : Nat} {s : Fin N} {es : OriginalMarks.Original N M}
  {p : OriginalMarks.Prepared es s K} {g : HardeningPipeline.Geometry es p}
  {included : ∀ x, OriginalMarks.selected p x=true → g.stage.hard.get x=true}

local notation "Result" => ReferencePivots.Result g included

/-- The lifted bare quotient supplies an upper arm for each actual hard
host of the assembled radial auxiliary graph. -/
theorem radial_bounds (out : Result) (eta : ℝ≥0) (positive : ∀ i, 0 < (es i).cost)
    (fine : Fine (compile out eta positive) 0 q k) (x : Host out) :
    J out eta positive x ≤ fine.upper.get (project out x) ∧
      fine.upper.get (project out x) ≤ (3 * (k : ℝ≥0) + 1) * J out eta positive x :=
  fine.upper_bounds (J_exact out eta positive x)

/-- Fine arms contained in the owner paths give the scale enclosure using
the actual owner radius and the lifted fine-mark distance. -/
theorem radial_scale (out : Result) (eta : ℝ≥0) (positive : ∀ i, 0 < (es i).cost)
    (fine : Fine (compile out eta positive) 0 q k) (x : Host out)
    (refines : fine.radius (project out x) ≤ ((ReferenceRadialArms.prices out).get x).radius) :
    let level := max (fine.lifted.get (fine.host (project out x))) ((ReferenceRadialArms.prices out).get x).radius
    level ≤ fine.upper.get (project out x) ∧ fine.upper.get (project out x) ≤ ((k : ℝ≥0) + 1) * level :=
  fine.upper_scale (J_exact out eta positive x) refines (ReferenceRadialArms.radius_le_J out eta positive x)

end UndirectedSSSP.ReferenceFineArms
