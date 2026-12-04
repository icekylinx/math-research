import NativeMetricRealization

/-! A single numerical tree index may join certificate components to
an artificial zero-cost root. For a query inside one real component,
retract every other component and that root to its genuine entrance.
Every numbered row then has a real original-graph realization, and the
same shared LCA quote is sound without a physical cross-component edge. -/

noncomputable section
set_option maxHeartbeats 2200000
set_option quotPrecheck false
namespace UndirectedSSSP.NativeCertificateRetraction
open scoped NNReal
open NativeMergeHierarchy (Tree Link State Valid forest)
open NativeCertificateGraph (Row entries edges)
open NativeCertificateOrder (start Edges)
open NativeClockGaps (Anchors Leg)
open NativeCertificateTrace (stationary)
open OriginalOutput (Graph)
variable {n : Nat} {I W V J : Type*} {G : Graph V ℝ≥0 J} {points : Anchors (Fin n) V}

def owner (state : State n I W) (x : Fin n) := (RankedUnionFind.path state.uf.raw state.uf.valid x).root

def project (state : State n I W) (root fallback : Fin n) : Fin (n+1)→Fin n :=
  Fin.lastCases fallback (fun x => if owner state x=root then x else fallback)

@[simp] theorem last (state : State n I W) (root fallback : Fin n) :
    project state root fallback (Fin.last n)=fallback := by simp [project]

theorem stays (state : State n I W) (root fallback x : Fin n) (same : owner state x=root) :
    project state root fallback x.castSucc=x := by simp [project,same]

theorem collapses (state : State n I W) (root fallback x : Fin n) (different : owner state x≠root) :
    project state root fallback x.castSucc=fallback := by simp [project,different]

def anchors (state : State n I W) (root fallback : Fin n) (points : Anchors (Fin n) V) : Anchors (Fin (n+1)) V :=
  ⟨points.site ∘ project state root fallback,points.offset ∘ project state root fallback⟩

def lift (state : State n I W) (root fallback : Fin n) {a b : Fin n} {x y : Fin (n+1)}
    (path : Leg G points a b) (left : project state root fallback x=a) (right : project state root fallback y=b) :
    Leg G (anchors state root fallback points) x y where
  horizontal := path.horizontal
  path := by
    change NativeClockGaps.Route G (points.site (project state root fallback x))
      (points.site (project state root fallback y)) path.horizontal
    rw [left,right]
    exact path.path
  vertical := path.vertical
  shift := by
    change |points.offset (project state root fallback y)-points.offset (project state root fallback x)|≤(path.vertical:ℝ)
    rw [left,right]
    exact path.shift

theorem lift_cost (state : State n I W) (root fallback : Fin n) {a b : Fin n} {x y : Fin (n+1)}
    (path : Leg G points a b) (left : project state root fallback x=a) (right : project state root fallback y=b) :
    (lift state root fallback path left right).cost=path.cost := rfl

theorem endpoint (t : Tree n I W) (joined : t.Joined) {e : Link n I W} (inside : e∈t.links) :
    e.tail∈t.leaves ∧ e.head∈t.leaves := by
  induction t with
  | leaf => contradiction
  | join l f r il ir =>
    rcases List.mem_cons.mp inside with rfl|rest
    · exact ⟨List.mem_append_left _ joined.1,List.mem_append_right _ joined.2.1⟩
    · rcases List.mem_append.mp rest with left|right
      · obtain ⟨a,b⟩ := il joined.2.2.1 left
        exact ⟨List.mem_append_left _ a,List.mem_append_left _ b⟩
      · obtain ⟨a,b⟩ := ir joined.2.2.2 right
        exact ⟨List.mem_append_right _ a,List.mem_append_right _ b⟩

theorem stored (ts : List (Tree n I W)) (row : Row n I W) (seen : row∈entries ts) :
    ∃t∈ts,row=Row.root (start t).val ∨ ∃e∈t.links,row=Row.link e := by
  induction ts with
  | nil => contradiction
  | cons t rest ih =>
    rw [entries,NativeCertificateGraph.materialized] at seen
    rcases List.mem_cons.mp seen with rfl|later
    · exact ⟨t,List.mem_cons_self,Or.inl rfl⟩
    · rcases List.mem_append.mp later with own|tail
      · obtain ⟨e,atE,rfl⟩ := List.mem_map.mp own
        exact ⟨t,List.mem_cons_self,Or.inr ⟨e,atE,rfl⟩⟩
      · obtain ⟨u,atU,which⟩ := ih tail
        exact ⟨u,List.mem_cons_of_mem _ atU,which⟩

variable (state : State n I W) (valid : Valid state) (legs : Edges state G points)
    (fee : Link n I W→ℝ≥0)
    (paid : ∀r t (read : state.trees.get r=some t) e (inside : e∈t.links),(legs r t read e inside).cost≤(fee e:ℝ))
    (root : Fin n) (t : Tree n I W) (read : state.trees.get root=some t)
local notation "base" => (start t).val
local notation "pts" => anchors state root base points
local notation "rs" => entries (forest state)

include valid in
theorem member (r : Fin n) (tree : Tree n I W) (held : state.trees.get r=some tree) (x : Fin n)
    (inside : x∈tree.leaves) : owner state x=r :=
  (valid.cells r x).mp ⟨tree,held,inside⟩

include valid read in
theorem at_member (x : Fin n) (inside : x∈t.leaves) : project state root base x.castSucc=x :=
  stays state root base x (member state valid root t read x inside)

include valid paid read in
theorem row (record : Row n I W) (present : record∈rs) :
    ∃path : Leg G pts record.left record.right,path.cost≤(record.cost fee:ℝ) := by
  obtain ⟨u,inForest,which⟩ := stored (forest state) record present
  obtain ⟨r,held⟩ := (NativeMergeHierarchy.mem_forest state u).mp inForest
  have absent (different : r≠root) (x : Fin n) (inside : x∈u.leaves) :
      project state root base x.castSucc=base :=
    collapses state root base x (fun same => different ((member state valid r u held x inside).symm.trans same))
  rcases which with rfl|⟨e,atE,rfl⟩
  · change ∃path : Leg G pts (Fin.last n) (start u).val.castSucc,path.cost≤(0:ℝ)
    have target : project state root base (start u).val.castSucc=base := by
      by_cases same : r=root
      · subst r
        have equal : u=t := Option.some.inj (held.symm.trans read)
        subst u
        exact at_member state valid root t read _ (start t).property
      · exact absent same _ (start u).property
    refine ⟨lift state root base (stationary base) (last state root base) target,?_⟩
    rw [lift_cost,NativeCertificateTrace.stationary_cost]
  · change ∃path : Leg G pts e.tail.castSucc e.head.castSucc,path.cost≤(fee e:ℝ)
    obtain ⟨tail,head⟩ := endpoint u (valid.joined r u held) atE
    by_cases same : r=root
    · subst r
      have equal : u=t := Option.some.inj (held.symm.trans read)
      subst u
      refine ⟨lift state root base (legs root t read e atE)
        (at_member state valid root t read _ tail) (at_member state valid root t read _ head),?_⟩
      exact paid root t read e atE
    · refine ⟨lift state root base (stationary base) (absent same _ tail) (absent same _ head),?_⟩
      rw [lift_cost,NativeCertificateTrace.stationary_cost]
      exact (fee e).coe_nonneg

local notation "input" => edges fee rs

include valid paid read in
theorem numbered (i : Fin (rs).length) :
    ∃path : Leg G pts ((input).get i).left ((input).get i).right,path.cost≤(((input).get i).weight:ℝ) := by
  rw [NativeCertificateGraph.get]
  exact row state valid legs fee paid root t read ((rs).get i) (List.get_mem _ _)

def rows (i : Fin (rs).length) : Leg G pts ((input).get i).left ((input).get i).right :=
  Classical.choose (numbered state valid legs fee paid root t read i)

theorem row_cost (i : Fin (rs).length) :
    (rows state valid legs fee paid root t read i).cost≤(((input).get i).weight:ℝ) :=
  Classical.choose_spec (numbered state valid legs fee paid root t read i)

end UndirectedSSSP.NativeCertificateRetraction
