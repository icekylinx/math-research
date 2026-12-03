import RankedUnionFind
import ThresholdComponents
import TightTreeRecovery
import TruncatedPrim
import OriginalMarks

/-! Compile the original graph to a packed positive quotient, recover the
original edge identity of every retained record, and prepare the marked
spanning tree. The executable zero-edge partition uses ranked union-find,
and the source bitmap and dense quotient use direct-address arrays. -/

namespace UndirectedSSSP.ExecutableFrontend

open RankedUnionFind
open Bottleneck (Path)
variable {n m : Nat}

def representative (st : State n) (x : Site n) : Site n :=
  (path st.raw st.valid x).root

private theorem climb_root {r : Raw n} {x : Site n} (p : Climb r x) :
    father r p.root = p.root := by
  induction p with
  | done _ h => exact h
  | next _ _ _ ih => exact ih

theorem representative_root (st : State n) (x : Site n) :
    father st.raw (representative st x) = representative st x :=
  climb_root (path st.raw st.valid x)

theorem representative_eq_of_root (st : State n) (x : Site n)
    (h : father st.raw x = x) : representative st x = x := by
  unfold representative
  rw [path, dite_eq_left h]
  rfl

theorem representative_father (st : State n) (x : Site n) :
    representative st (father st.raw x) = representative st x := by
  by_cases h : father st.raw x = x
  · rw [h]
  · conv_rhs => rw [representative, path, dite_eq_right h]
    rfl

private theorem constant_on_climb {α : Type*} {r : Raw n} {x : Site n}
    (f : Site n → α) (edge : ∀ u, f (father r u) = f u) (p : Climb r x) :
    f p.root = f x := by
  induction p with
  | done => rfl
  | next u _ _ ih => exact ih.trans (edge u)

private theorem representatives_characterized (st : State n) (f : Site n → Site n)
    (edge : ∀ u, f (father st.raw u) = f u)
    (root : ∀ u, father st.raw u = u → f u = u) (x : Site n) :
    representative st x = f x :=
  (root _ (representative_root st x)).symm.trans
    (constant_on_climb f edge (path st.raw st.valid x))

private theorem climb_member {α : Type*} {r : Raw n} {x : Site n}
    (p : Climb r x) (f : Site n → α)
    (edge : ∀ u, f (father r u) = f u) {v : Site n} (on : v ∈ p.nodes) :
    f v = f p.root ∧ father r v ≠ v := by
  induction p with
  | done => simp [Climb.nodes] at on
  | next u h next ih =>
    rcases List.mem_cons.mp on with eq | later
    · subst v
      exact ⟨((constant_on_climb f edge next).trans (edge u)).symm, h⟩
    · exact ih later

theorem search_preserves_representative (st : State n) (x z : Site n) :
    representative (search st x).state z = representative st z := by
  let p := path st.raw st.valid x
  apply representatives_characterized (search st x).state (representative st) ?_ ?_ z
  · intro v
    change representative st (father (flatten st.raw p) v) = representative st v
    rw [after_compression]
    by_cases on : v ∈ p.nodes
    · rw [ite_eq_left on]
      exact (climb_member p (representative st) (representative_father st) on).1.symm
    · rw [ite_eq_right on]
      exact representative_father st v
  · intro v root
    change father (flatten st.raw p) v = v at root
    rw [after_compression] at root
    by_cases on : v ∈ p.nodes
    · rw [ite_eq_left on] at root
      exact False.elim ((climb_member p (representative st) (representative_father st) on).2
        (root ▸ climb_root p))
    · rw [ite_eq_right on] at root
      exact representative_eq_of_root st v root

theorem search_root_eq (st : State n) (x : Site n) :
    (search st x).root = representative st x := rfl

theorem search_father_self (st : State n) (x : Site n) :
    father (search st x).state.raw x = representative st x := by
  let p := path st.raw st.valid x
  change father (flatten st.raw p) x = p.root
  rw [after_compression]
  cases p with
  | done x h => simpa [Climb.nodes, Climb.root] using h
  | next x _ _ => simp [Climb.nodes]

theorem search_preserves_flat (st : State n) (x z : Site n)
    (flat : father st.raw z = representative st z) :
    father (search st x).state.raw z = representative (search st x).state z := by
  let p := path st.raw st.valid x
  rw [search_preserves_representative]
  change father (flatten st.raw p) z = representative st z
  rw [after_compression]
  by_cases on : z ∈ p.nodes
  · rw [ite_eq_left on]
    have h := (climb_member p (representative st) (representative_father st) on).1
    exact ((representative_eq_of_root st p.root (climb_root p)).symm.trans h.symm)
  · rwa [ite_eq_right on]

private theorem attach_father (r : Raw n) (l w x : Site n) :
    father (attach r l w) x = if x = l then w else father r x := by
  change (r.parent.set l.val w l.isLt)[x.val]'x.isLt = _
  rw [Vector.getElem_set]
  by_cases h : x = l
  · subst x; simp
  · have distinct : l.val ≠ x.val := fun e => h (Fin.ext e.symm)
    simp [h, distinct, father]

private def replace (l w x : Site n) : Site n := if x = l then w else x

private theorem replace_eq {l w x y : Site n} :
    replace l w x = replace l w y ↔ x = y ∨ (x=l ∧ y=w) ∨ (x=w ∧ y=l) := by
  unfold replace
  by_cases hx : x=l <;> by_cases hy : y=l <;> simp only [hx,hy,ite_true,ite_false]
  all_goals grind

private theorem representative_attach (st : State n) (l w : Site n)
    (diff : l ≠ w) (lRoot : father st.raw l=l) (wRoot : father st.raw w=w)
    (order : rank st.raw l ≤ rank st.raw w) (x : Site n) :
    representative ⟨attach st.raw l w,attach_valid _ st.valid _ _ diff lRoot wRoot order⟩ x =
      replace l w (representative st x) := by
  apply representatives_characterized
  · intro z
    change replace l w (representative st (father (attach st.raw l w) z)) = _
    rw [attach_father]
    by_cases h : z=l
    · subst z
      rw [ite_eq_left rfl,representative_eq_of_root st l lRoot,
        representative_eq_of_root st w wRoot]
      simp [replace,Ne.symm diff]
    · rw [ite_eq_right h,representative_father]
  · intro z root
    change father (attach st.raw l w) z = z at root
    rw [attach_father] at root
    by_cases h : z=l
    · subst z
      simp at root
      exact (diff root.symm).elim
    · rw [ite_eq_right h] at root
      rw [representative_eq_of_root st z root]
      simp [replace,h]

private def joined (f : Site n → Site n) (a b x y : Site n) : Prop :=
  f x = f y ∨ (f x = f a ∧ f y = f b) ∨ (f x = f b ∧ f y = f a)

private theorem link_classes (st : State n) (a b : Site n)
    (ar : father st.raw a=a) (br : father st.raw b=b) (x y : Site n) :
    representative (link st a b ar br) x = representative (link st a b ar br) y ↔
      joined (representative st) a b x y := by
  unfold link
  split
  · rename_i h
    subst b
    unfold joined
    grind
  · rename_i diff
    split
    · rename_i ord
      rw [representative_attach st a b diff ar br ord x,
        representative_attach st a b diff ar br ord y,replace_eq]
      simp only [joined,representative_eq_of_root st a ar,representative_eq_of_root st b br]
    · rename_i ord
      have ordered : rank st.raw b ≤ rank st.raw a := by omega
      rw [representative_attach st b a (Ne.symm diff) br ar ordered x,
        representative_attach st b a (Ne.symm diff) br ar ordered y,replace_eq]
      simp only [joined,representative_eq_of_root st a ar,representative_eq_of_root st b br]
      tauto

private theorem search_old_root (st : State n) (x y : Site n) (h : father st.raw y=y) :
    father (search st x).state.raw y=y := by
  have same := search_preserves_representative st x y
  rw [representative_eq_of_root st y h] at same
  exact same ▸ representative_root (search st x).state y

private theorem unite_classes (st : State n) (a b x y : Site n) :
    representative (perform st (.unite a b)).1 x = representative (perform st (.unite a b)).1 y ↔
      joined (representative st) a b x y := by
  let first := search st a
  let second := search first.state b
  let merged := link second.state first.root second.root
    (search_old_root first.state b first.root first.isRoot) second.isRoot
  change representative merged x = representative merged y ↔ _
  rw [show merged = _ from rfl,link_classes]
  have fst : representative second.state first.root = representative st a := by
    rw [representative_eq_of_root second.state first.root
      (search_old_root first.state b first.root first.isRoot)]
    rfl
  have snd : representative second.state second.root = representative st b := by
    rw [representative_eq_of_root second.state second.root second.isRoot]
    exact search_preserves_representative st a b
  have all (v : Site n) : representative second.state v = representative st v := by
    dsimp only [second,first]
    rw [search_preserves_representative,search_preserves_representative]
  unfold joined
  rw [fst,snd,all x,all y]

def initialState (n : Nat) : State n := ⟨empty n,initial n⟩

private theorem initial_rep (x : Site n) : representative (initialState n) x = x :=
  representative_eq_of_root _ _ (by simp [initialState,empty,father])

private theorem run_append_state (st : State n) (xs ys : List (Operation n)) :
    (run st (xs++ys)).1 = (run (run st xs).1 ys).1 := by
  induction xs generalizing st with
  | nil => rfl
  | cons x xs ih => simp [run,ih]

def unionOps (es : List (Site n × Site n)) : List (Operation n) :=
  es.reverse.map (fun e => .unite e.1 e.2)

private theorem names_cons (es : List (Site n × Site n)) (a b x y : Site n) :
    ThresholdComponents.names ((a,b)::es) x = ThresholdComponents.names ((a,b)::es) y ↔
      joined (ThresholdComponents.names es) a b x y := by
  let f := ThresholdComponents.names es
  change replace (f b) (f a) (f x) = replace (f b) (f a) (f y) ↔ _
  rw [replace_eq]
  change f x=f y ∨ (f x=f b ∧ f y=f a) ∨ (f x=f a ∧ f y=f b) ↔
    f x=f y ∨ (f x=f a ∧ f y=f b) ∨ (f x=f b ∧ f y=f a)
  tauto

private theorem run_names (es : List (Site n × Site n)) : ∀ x y : Site n,
    representative (run (initialState n) (unionOps es)).1 x =
      representative (run (initialState n) (unionOps es)).1 y ↔
      ThresholdComponents.names es x=ThresholdComponents.names es y := by
  induction es with
  | nil =>
    intro x y
    change representative (initialState n) x=representative (initialState n) y ↔ x=y
    rw [initial_rep,initial_rep]
  | cons e es ih =>
    obtain ⟨a,b⟩ := e
    intro x y
    have ops : unionOps ((a,b)::es) = unionOps es ++ [.unite a b] := by
      simp [unionOps]
    rw [ops,run_append_state]
    change representative (perform (run (initialState n) (unionOps es)).1 (.unite a b)).1 x =
      representative (perform (run (initialState n) (unionOps es)).1 (.unite a b)).1 y ↔ _
    rw [unite_classes,names_cons]
    simp only [joined,ih]

private theorem find_run_rep (st : State n) (xs : List (Site n)) (v : Site n) :
    representative (run st (xs.map Operation.find)).1 v = representative st v := by
  induction xs generalizing st with
  | nil => rfl
  | cons x xs ih =>
    change representative (run (search st x).state (xs.map Operation.find)).1 v = _
    rw [ih,search_preserves_representative]

private theorem find_run_keeps_flat (st : State n) (xs : List (Site n)) (v : Site n)
    (flat : father st.raw v = representative st v) :
    father (run st (xs.map Operation.find)).1.raw v =
      representative (run st (xs.map Operation.find)).1 v := by
  induction xs generalizing st with
  | nil => exact flat
  | cons x xs ih =>
    change father (run (search st x).state (xs.map Operation.find)).1.raw v =
      representative (run (search st x).state (xs.map Operation.find)).1 v
    exact ih (search st x).state (search_preserves_flat st x v flat)

private theorem find_run_makes_flat (st : State n) (xs : List (Site n)) (v : Site n) (occurs : v∈xs) :
    father (run st (xs.map Operation.find)).1.raw v =
      representative (run st (xs.map Operation.find)).1 v := by
  induction xs generalizing st with
  | nil => simp at occurs
  | cons x xs ih =>
    change father (run (search st x).state (xs.map Operation.find)).1.raw v =
      representative (run (search st x).state (xs.map Operation.find)).1 v
    rcases List.mem_cons.mp occurs with eq | later
    · subst x
      apply find_run_keeps_flat
      exact (search_father_self st v).trans (search_preserves_representative st v v).symm
    · exact ih _ later

def componentOps (es : List (Site n × Site n)) : List (Operation n) :=
  unionOps es ++ (List.finRange n).map Operation.find

def componentRun (es : List (Site n × Site n)) : State n × Nat :=
  run (initialState n) (componentOps es)

def componentLabels (es : List (Site n × Site n)) : Vector (Site n) n :=
  (componentRun es).1.raw.parent

theorem component_run_cost (es : List (Site n × Site n)) :
    (componentRun es).2 ≤ 8 * (es.length+n) + n * (Accounting.L n+3) := by
  simpa [componentRun,componentOps,unionOps,initialState] using stream_cost n (componentOps es)

private theorem componentLabels_eq (es : List (Site n × Site n)) (x : Site n) :
    (componentLabels es).get x = representative (run (initialState n) (unionOps es)).1 x := by
  change father (run (initialState n) (componentOps es)).1.raw x = _
  rw [componentOps,run_append_state,find_run_makes_flat _ _ _ (FiniteMetric.member_range x),find_run_rep]

theorem componentLabels_iff (es : List (Site n × Site n)) (x y : Site n) :
    (componentLabels es).get x=(componentLabels es).get y ↔ Path (ThresholdComponents.arc es) x y := by
  rw [componentLabels_eq,componentLabels_eq,run_names,ThresholdComponents.components_iff]

open OriginalOutput
open Hardening (Length)

abbrev InputEdges (n m : Nat) (D : Type*) := Vector (Edge (Site n) D) m

def inputGraph (es : InputEdges n m D) : Graph (Site n) D (Fin m) :=
  fun i => some (es.get i)

variable {D : Type*} [Length D] [DecidableEq D]

def zeroPairs (es : InputEdges n m D) : List (Site n × Site n) :=
  (List.finRange m).filterMap fun i =>
    let e := es.get i
    if e.weight=0 then some (e.left,e.right) else none

theorem zeroPairs_size (es : InputEdges n m D) : (zeroPairs es).length ≤ m := by
  unfold zeroPairs
  exact (List.length_filterMap_le _ _).trans_eq List.length_finRange

private theorem zeroPairs_mem (es : InputEdges n m D) (x y : Site n) :
    (x,y)∈zeroPairs es ↔ ∃ i : Fin m,
      (es.get i).left=x ∧ (es.get i).right=y ∧ (es.get i).weight=0 := by
  unfold zeroPairs
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨i,_,hit⟩
    dsimp only at hit
    split at hit
    · obtain ⟨l,r⟩ := Prod.mk.inj (Option.some.inj hit)
      exact ⟨i,l,r,by assumption⟩
    · simp at hit
  · rintro ⟨i,l,r,w⟩
    exact ⟨i,FiniteMetric.member_range i,by simp [l,r,w]⟩

theorem arc_zero_iff (es : InputEdges n m D) (x y : Site n) :
    ThresholdComponents.arc (zeroPairs es) x y ↔ ∃ id, Incident (inputGraph es) id x 0 y := by
  constructor
  · rintro (found | found)
    · obtain ⟨i,l,r,w⟩ := (zeroPairs_mem es x y).mp found
      exact ⟨i,_,rfl,w,Or.inl ⟨l,r⟩⟩
    · obtain ⟨i,l,r,w⟩ := (zeroPairs_mem es y x).mp found
      exact ⟨i,_,rfl,w,Or.inr ⟨l,r⟩⟩
  · rintro ⟨i,e,h,weight,ends⟩
    have identity : es.get i=e := Option.some.inj h
    subst e
    rcases ends with ⟨l,r⟩ | ⟨l,r⟩
    · exact Or.inl ((zeroPairs_mem es x y).mpr ⟨i,l,r,weight⟩)
    · exact Or.inr ((zeroPairs_mem es y x).mpr ⟨i,l,r,weight⟩)

private theorem zero_path_walk {es : InputEdges n m D} {x y : Site n}
    (p : Path (ThresholdComponents.arc (zeroPairs es)) x y) : OriginalWalk (inputGraph es) x y 0 := by
  induction p with
  | nil => exact .nil
  | @cons x u y link _ ih =>
    obtain ⟨_,edge⟩ := (arc_zero_iff es x u).mp link
    have first : OriginalWalk (inputGraph es) x u 0 := by
      simpa only [Length.zero_add] using
        (Walk.snoc (Walk.nil (g := inputGraph es) (allow := fun _ _ _ => True) (source := x)) edge trivial)
    simpa only [Length.zero_add] using first.append ih

private theorem zero_walk_path (bothZero : ∀ a b : D, a+b=0 → a=0 ∧ b=0)
    {es : InputEdges n m D} {x y : Site n} {d : D} (w : OriginalWalk (inputGraph es) x y d)
    (zero : d=0) : Path (ThresholdComponents.arc (zeroPairs es)) x y := by
  induction w with
  | nil => exact .nil _
  | @snoc u y d w id _ edge _ ih =>
    obtain ⟨old,new⟩ := bothZero d w zero
    have last : ThresholdComponents.arc (zeroPairs es) u y :=
      (arc_zero_iff es u y).mpr ⟨id,new ▸ edge⟩
    exact (ih old).append (.cons last (.nil _))

def zeroRepresentative (es : InputEdges n m D) : Site n → Site n :=
  (componentLabels (zeroPairs es)).get

theorem zeroRepresentative_fixed (es : InputEdges n m D) (x : Site n) :
    zeroRepresentative es (zeroRepresentative es x) = zeroRepresentative es x := by
  simp only [zeroRepresentative,componentLabels_eq]
  exact representative_eq_of_root _ _ (representative_root _ _)

theorem zeroRepresentative_iff (bothZero : ∀ a b : D, a+b=0 → a=0 ∧ b=0)
    (es : InputEdges n m D) (x y : Site n) :
    zeroRepresentative es x=zeroRepresentative es y ↔ OriginalWalk (inputGraph es) x y 0 := by
  rw [zeroRepresentative,componentLabels_iff]
  exact ⟨zero_path_walk,fun w => zero_walk_path bothZero w rfl⟩

def contract (es : InputEdges n m D) : Graph (Site n) D (Fin m) :=
  ZeroContraction.withoutLoops (ZeroContraction.projected (zeroRepresentative es) (inputGraph es))

theorem retained_iff (es : InputEdges n m D) (id : Fin m) (e : Edge (Site n) D) :
    contract es id=some e ↔
      zeroRepresentative es (es.get id).left ≠ zeroRepresentative es (es.get id).right ∧
      e = ⟨zeroRepresentative es (es.get id).left,zeroRepresentative es (es.get id).right,(es.get id).weight⟩ := by
  simp [contract,ZeroContraction.withoutLoops,ZeroContraction.projected,inputGraph]
  intro _
  exact eq_comm

theorem retained_positive (es : InputEdges n m D) {id : Fin m} {x y : Site n} {w : D}
    (edge : Incident (contract es) id x w y) : w≠0 := by
  rintro rfl
  obtain ⟨p,found,weight,_⟩ := edge
  obtain ⟨different,rfl⟩ := (retained_iff es id p).mp found
  apply different
  have old : Incident (inputGraph es) id (es.get id).left 0 (es.get id).right :=
    ⟨_,rfl,weight,Or.inl ⟨rfl,rfl⟩⟩
  exact (componentLabels_iff (zeroPairs es) _ _).mpr
    (.cons ((arc_zero_iff es _ _).mpr ⟨id,old⟩) (.nil _))

theorem contract_distance (es : InputEdges n m D) (x y : Site n) (d : D)
    (antisymm : ∀ {a b : D}, a≤b → b≤a → a=b) :
    IsDistance (contract es) (zeroRepresentative es x) (zeroRepresentative es y) d ↔
      IsDistance (inputGraph es) x y d := by
  have fiber (u v : Site n) (h : zeroRepresentative es u=zeroRepresentative es v) :
      OriginalWalk (inputGraph es) u v 0 := zero_path_walk ((componentLabels_iff (zeroPairs es) u v).mp h)
  exact (ZeroContraction.withoutLoops_exact_iff _ antisymm _ _ d).trans
    (ZeroContraction.exact_iff _ _ fiber _ _ d)

theorem zero_run_cost (es : InputEdges n m D) :
    (componentRun (zeroPairs es)).2 ≤ 8 * (m+n) + n * (Accounting.L n+3) := by
  have bound := component_run_cost (zeroPairs es)
  have z := zeroPairs_size es
  omega

/-- The actual occupied representative addresses, in increasing original order. -/
def fixedPoints (q : Site n → Site n) : List (Site n) :=
  (List.finRange n).filter (fun x => decide (q x=x))

theorem fixedPoints_mem (q : Site n → Site n) (x : Site n) : x∈fixedPoints q ↔ q x=x := by
  simp [fixedPoints]

theorem fixedPoints_size (q : Site n → Site n) : (fixedPoints q).length ≤ n :=
  (List.length_filter_le _ _).trans_eq List.length_finRange

private def assign (a : Vector Nat n) (first : Nat) : List (Site n) → Vector Nat n
  | [] => a
  | x::xs => assign (a.set x.val first x.isLt) (first+1) xs

private theorem assign_read (a : Vector Nat n) (first : Nat) (xs : List (Site n))
    (unique : xs.Nodup) (x : Site n) :
    (assign a first xs).get x = if x∈xs then first+xs.idxOf x else a.get x := by
  induction xs generalizing a first with
  | nil => simp [assign]
  | cons z zs ih =>
    obtain ⟨fresh,unq⟩ := List.nodup_cons.mp unique
    rw [assign,ih _ _ unq]
    by_cases eq : z=x
    · subst z
      have same : (a.set x.val first x.isLt).get x=first := Vector.getElem_set_self x.isLt
      simp [fresh,same]
    · have neq : z.val≠x.val := fun h => eq (Fin.ext h)
      have other : (a.set z.val first z.isLt).get x=a.get x :=
        Vector.getElem_set_ne z.isLt x.isLt neq
      rw [other,List.idxOf_cons_ne zs eq]
      by_cases member : x∈zs
      · simp [Ne.symm eq,member,Nat.add_assoc]; omega
      · simp [Ne.symm eq,member]

/-- Compile direct-address maps for a map whose images exactly equal its fixed points. -/
structure Dense (q : Site n → Site n) where
  size : Nat
  size_eq : size = (fixedPoints q).length
  owner : Site n → Fin (fixedPoints q).length
  back : Fin (fixedPoints q).length → Site n
  left : ∀ x, back (owner x)=q x
  right : ∀ i, owner (back i)=i

def dense (q : Site n → Site n) (fixed : ∀x,q (q x)=q x) : Dense q := by
  let roots := fixedPoints q
  let addresses := assign (Vector.replicate n 0) 0 roots
  let inverse : Vector (Site n) roots.length := ⟨roots.toArray,by simp⟩
  have unique : roots.Nodup := (List.nodup_finRange n).filter _
  let back : Fin roots.length → Site n := fun i => inverse[i.val]'i.isLt
  have back_read (i : Fin roots.length) : back i=roots[i.val]'i.isLt := by simp [back,inverse]
  have assigned (x : Site n) : addresses.get (q x)=roots.idxOf (q x) := by
    have mem : q x∈roots := (fixedPoints_mem q (q x)).mpr (fixed x)
    simp [addresses, assign_read _ _ _ unique,mem]
  let owner := fun x => (⟨addresses.get (q x), by
    rw [assigned]
    exact List.idxOf_lt_length_iff.mpr ((fixedPoints_mem q (q x)).mpr (fixed x))⟩ : Fin roots.length)
  refine ⟨roots.length,rfl,owner,back,?_,?_⟩
  · intro x
    rw [back_read]
    change roots[(addresses.get (q x))]'_ = q x
    simp only [assigned,List.getElem_idxOf]
  · intro i
    apply Fin.ext
    change addresses.get (q (back i)) = i.val
    have inside : back i∈roots := by rw [back_read]; exact List.getElem_mem _
    rw [assigned,(fixedPoints_mem q _).mp inside,back_read]
    exact List.Nodup.idxOf_getElem unique i.val _

theorem Dense.owner_iff {q : Site n → Site n} (a : Dense q) (x y : Site n) :
    a.owner x=a.owner y ↔ q x=q y := by
  constructor
  · intro eq
    rw [←a.left x,←a.left y,eq]
  · intro eq
    rw [←a.right (a.owner x),a.left,eq,←a.left y,a.right]

theorem Dense.size_le {q : Site n → Site n} (a : Dense q) : a.size ≤ n :=
  a.size_eq.symm ▸ fixedPoints_size q

def zeroDense (es : InputEdges n m D) : Dense (zeroRepresentative es) :=
  let reps := componentLabels (zeroPairs es)
  dense (fun x => reps.get x) (zeroRepresentative_fixed es)

def compactContract (es : InputEdges n m D) : Graph (Fin (fixedPoints (zeroRepresentative es)).length) D (Fin m) :=
  let a := zeroDense es
  ZeroContraction.withoutLoops (ZeroContraction.projected a.owner (inputGraph es))

theorem compactContract_exact (es : InputEdges n m D) (source target : Site n) (d : D)
    (antisymm : ∀ {a b : D}, a≤b → b≤a → a=b) :
    IsDistance (compactContract es) ((zeroDense es).owner source) ((zeroDense es).owner target) d ↔
      IsDistance (inputGraph es) source target d := by
  let a := zeroDense es
  have fiber (u v : Site n) (h : a.owner u=a.owner v) : OriginalWalk (inputGraph es) u v 0 :=
    zero_path_walk ((componentLabels_iff (zeroPairs es) u v).mp ((a.owner_iff u v).mp h))
  exact (ZeroContraction.withoutLoops_exact_iff _ antisymm _ _ d).trans
    (ZeroContraction.exact_iff _ _ fiber _ _ d)

theorem compactContract_reachable (es : InputEdges n m D) (source target : Site n) :
    Reachable (compactContract es) ((zeroDense es).owner source) ((zeroDense es).owner target) ↔
      Reachable (inputGraph es) source target := by
  let a := zeroDense es
  have fiber (u v : Site n) (h : a.owner u=a.owner v) : OriginalWalk (inputGraph es) u v 0 :=
    zero_path_walk ((componentLabels_iff (zeroPairs es) u v).mp ((a.owner_iff u v).mp h))
  have loops : Reachable (compactContract es) (a.owner source) (a.owner target) ↔
      Reachable (ZeroContraction.projected a.owner (inputGraph es)) (a.owner source) (a.owner target) := by
    constructor
    · rintro ⟨d,w⟩
      exact ⟨d,ZeroContraction.restore w⟩
    · rintro ⟨_,w⟩
      obtain ⟨d,_,p⟩ := ZeroContraction.drop_loops w
      exact ⟨d,p⟩
  exact loops.trans (ZeroContraction.reachable_iff _ _ fiber _ _)

/-- The source traversal supplies this direct-address bitmap and its exact specification. -/
structure SourceMask (es : InputEdges n m D) (s : Site n) where
  bits : Vector Bool n
  correct : ∀ x, bits.get x=true ↔ Reachable (inputGraph es) s x

variable {es : InputEdges n m D} {s : Site n}

def SourceMask.active (mask : SourceMask es s) (x : Site n) : Prop := mask.bits.get x=true

instance (mask : SourceMask es s) (x : Site n) : Decidable (mask.active x) :=
  inferInstanceAs (Decidable (mask.bits.get x=true))

def sourceMask (es : InputEdges n m D) (s : Site n) : SourceMask es s where
  bits := TightTreeRecovery.sourceMask es s
  correct := TightTreeRecovery.sourceMask_correct es s

omit [DecidableEq D] in
theorem SourceMask.source_active (mask : SourceMask es s) : mask.active s :=
  (mask.correct s).mpr ⟨0,.nil⟩

omit [DecidableEq D] in
theorem SourceMask.forward (mask : SourceMask es s) {x y : Site n} {d : D}
    (on : mask.active x) (p : OriginalWalk (inputGraph es) x y d) : mask.active y := by
  obtain ⟨w,pre⟩ := (mask.correct x).mp on
  exact (mask.correct y).mpr ⟨w+d,pre.append p⟩

omit [DecidableEq D] in
theorem SourceMask.edge_forward (mask : SourceMask es s) {x y : Site n} {id : Fin m} {d : D}
    (on : mask.active x) (edge : Incident (inputGraph es) id x d y) : mask.active y := by
  obtain ⟨w,pre⟩ := (mask.correct x).mp on
  exact (mask.correct y).mpr ⟨w+d,.snoc pre edge trivial⟩

/-- Delete original IDs outside the source component. A real edge cannot cross its boundary. -/
def SourceMask.filtered (mask : SourceMask es s) : Graph (Site n) D (Fin m) :=
  fun id => if mask.active (es.get id).left then some (es.get id) else none

omit [DecidableEq D] in
theorem SourceMask.incident_iff (mask : SourceMask es s) (id : Fin m) (x y : Site n) (d : D) :
    Incident mask.filtered id x d y ↔ mask.active x ∧ Incident (inputGraph es) id x d y := by
  constructor
  · rintro ⟨e,h,w,ends⟩
    unfold filtered at h
    split at h
    · rename_i on
      have row : es.get id=e := Option.some.inj h
      subst e
      have old : Incident (inputGraph es) id x d y := ⟨_,rfl,w,ends⟩
      refine ⟨?_,old⟩
      rcases ends with ⟨l,_⟩ | ⟨l,_⟩
      · exact l ▸ on
      · exact mask.edge_forward (l ▸ on) old.reverse
    · simp at h
  · rintro ⟨on,e,h,w,ends⟩
    have row : es.get id=e := Option.some.inj h
    subst e
    have old : Incident (inputGraph es) id x d y := ⟨_,rfl,w,ends⟩
    have saved : mask.active (es.get id).left := by
      rcases ends with ⟨l,_⟩ | ⟨l,_⟩
      · exact l.symm ▸ on
      · exact l.symm ▸ mask.edge_forward on old
    exact ⟨_,by simp [filtered,saved],w,ends⟩

/-- Out-of-component addresses are sent to the source representative. Since their
rows are empty, these addresses do not add any vertices to the compact quotient.
`addresses` materializes the representative array before looking up this map. -/
def SourceMask.projection (mask : SourceMask es s) : Site n → Site n :=
  let rep := zeroRepresentative es
  let sourceRep := rep s
  fun x => if mask.active x then rep x else sourceRep

theorem SourceMask.zero_active (mask : SourceMask es s) (x : Site n)
    (on : mask.active x) : mask.active (zeroRepresentative es x) := by
  apply mask.forward on
  apply zero_path_walk
  exact (componentLabels_iff (zeroPairs es) _ _).mp (zeroRepresentative_fixed es x).symm

theorem SourceMask.projection_active (mask : SourceMask es s) (x : Site n) :
    mask.active (mask.projection x) := by
  by_cases on : mask.active x
  · simpa [projection,on] using mask.zero_active x on
  · simpa [projection,on] using mask.zero_active s mask.source_active

theorem SourceMask.projection_fixed (mask : SourceMask es s) (x : Site n) :
    mask.projection (mask.projection x)=mask.projection x := by
  change (if mask.active (mask.projection x) then zeroRepresentative es (mask.projection x)
    else zeroRepresentative es s)=mask.projection x
  rw [ite_eq_left (mask.projection_active x)]
  by_cases on : mask.active x <;> simp [projection,on,zeroRepresentative_fixed]

def SourceMask.addresses (mask : SourceMask es s) : Dense mask.projection :=
  let reps := componentLabels (zeroPairs es)
  let sourceRep := reps.get s
  dense (fun x => if mask.active x then reps.get x else sourceRep) mask.projection_fixed

def SourceMask.compact (mask : SourceMask es s) :
    Graph (Fin (fixedPoints mask.projection).length) D (Fin m) :=
  let a := mask.addresses
  ZeroContraction.withoutLoops (ZeroContraction.projected a.owner mask.filtered)

theorem SourceMask.retained_iff (mask : SourceMask es s) (id : Fin m)
    (e : Edge (Fin (fixedPoints mask.projection).length) D) :
    mask.compact id=some e ↔
      let old := es.get id
      mask.active old.left ∧ mask.addresses.owner old.left ≠ mask.addresses.owner old.right ∧
        e=⟨mask.addresses.owner old.left,mask.addresses.owner old.right,old.weight⟩ := by
  by_cases on : mask.active (es.get id).left
  · simp [compact,filtered,on,ZeroContraction.withoutLoops,ZeroContraction.projected]
    intro _
    exact eq_comm
  · simp [compact,filtered,on,ZeroContraction.withoutLoops,ZeroContraction.projected]

theorem SourceMask.retained_nonzero (mask : SourceMask es s) {id : Fin m}
    {e : Edge (Fin (fixedPoints mask.projection).length) D} (row : mask.compact id=some e) :
    e.weight≠0 := by
  obtain ⟨on,diff,rfl⟩ := (mask.retained_iff id e).mp row
  intro isZero
  have edge : Incident (inputGraph es) id (es.get id).left 0 (es.get id).right :=
    ⟨_,rfl,isZero,Or.inl ⟨rfl,rfl⟩⟩
  have onRight := mask.edge_forward on edge
  have same : zeroRepresentative es (es.get id).left = zeroRepresentative es (es.get id).right :=
    (componentLabels_iff (zeroPairs es) _ _).mpr
      (.cons ((arc_zero_iff es _ _).mpr ⟨id,edge⟩) (.nil _))
  apply diff
  apply (mask.addresses.owner_iff _ _).mpr
  simpa only [projection,ite_eq_left on,ite_eq_left onRight] using same

private theorem SourceMask.compact_fiber (mask : SourceMask es s) {x y : Site n}
    (xa : mask.active x) (ya : mask.active y) (h : mask.addresses.owner x=mask.addresses.owner y) :
    OriginalWalk (inputGraph es) x y 0 := by
  have eq := (mask.addresses.owner_iff _ _).mp h
  have repEq : zeroRepresentative es x=zeroRepresentative es y := by
    simpa [projection,xa,ya] using eq
  exact zero_path_walk ((componentLabels_iff (zeroPairs es) _ _).mp repEq)

private theorem SourceMask.project_walk (mask : SourceMask es s) {x : Site n} {w : D}
    (p : OriginalWalk (inputGraph es) s x w) :
    OriginalWalk (ZeroContraction.projected mask.addresses.owner mask.filtered)
      (mask.addresses.owner s) (mask.addresses.owner x) w := by
  apply ZeroContraction.project_walk
  induction p with
  | nil => exact .nil
  | snoc earlier edge _ ih =>
    exact .snoc ih ((mask.incident_iff _ _ _ _).mpr ⟨(mask.correct _).mpr ⟨_,earlier⟩,edge⟩) trivial

private theorem SourceMask.lift_walk (mask : SourceMask es s) {v : Fin (fixedPoints mask.projection).length}
    {w : D} (p : OriginalWalk (ZeroContraction.projected mask.addresses.owner mask.filtered)
      (mask.addresses.owner s) v w) :
    ∀ y, mask.active y → mask.addresses.owner y=v → OriginalWalk (inputGraph es) s y w := by
  induction p with
  | nil => exact fun y active owner => mask.compact_fiber mask.source_active active owner.symm
  | snoc _ edge _ ih =>
    intro y active same
    obtain ⟨x,z,hx,hz,cross⟩ := ZeroContraction.lift_edge mask.filtered mask.addresses.owner edge
    obtain ⟨xa,raw⟩ := (mask.incident_iff _ _ _ _).mp cross
    have head := Walk.snoc (ih x xa hx) raw trivial
    have tail := mask.compact_fiber (mask.edge_forward xa raw) active (hz.trans same.symm)
    simpa only [Length.add_zero] using head.append tail

theorem SourceMask.exact (mask : SourceMask es s) (v : Site n) (on : mask.active v) (d : D)
    (antisymm : ∀ {x y : D}, x≤y → y≤x → x=y) :
    IsDistance mask.compact (mask.addresses.owner s) (mask.addresses.owner v) d ↔
      IsDistance (inputGraph es) s v d := by
  refine (ZeroContraction.withoutLoops_exact_iff _ antisymm _ _ d).trans ⟨?_,?_⟩
  · rintro ⟨p,minimal⟩
    exact ⟨mask.lift_walk p v on rfl,fun _ w => minimal _ (mask.project_walk w)⟩
  · rintro ⟨p,minimal⟩
    exact ⟨mask.project_walk p,fun _ w => minimal _ (mask.lift_walk w v on rfl)⟩

theorem SourceMask.back_active (mask : SourceMask es s) (j : Fin (fixedPoints mask.projection).length) :
    mask.active (mask.addresses.back j) := by
  have fixed : mask.projection (mask.addresses.back j)=mask.addresses.back j := by
    rw [←mask.addresses.left (mask.addresses.back j),mask.addresses.right]
  exact fixed ▸ mask.projection_active (mask.addresses.back j)

theorem SourceMask.compact_connected (mask : SourceMask es s) (j : Fin (fixedPoints mask.projection).length) :
    Reachable mask.compact (mask.addresses.owner s) j := by
  obtain ⟨_,p⟩ := (mask.correct _).mp (mask.back_active j)
  have projected := mask.project_walk p
  rw [mask.addresses.right] at projected
  obtain ⟨d,_,short⟩ := ZeroContraction.drop_loops projected
  exact ⟨d,short⟩

section Pack

variable {k : Nat} {W : Type*}

private def keptRows (g : Graph (Site k) W (Fin m)) : List (Fin m × Edge (Site k) W) :=
  (List.finRange m).filterMap fun id => (g id).map ((id,·))

/-- The compact edge table retains the original ID next to each edge record. -/
structure Packed (g : Graph (Site k) W (Fin m)) where
  size : Nat
  rows : Vector (Fin m × Edge (Site k) W) size
  complete : ∀ id e, g id=some e ↔ ∃ j, rows.get j=(id,e)
  increasing : StrictMono fun j => (rows.get j).1
  size_le : size ≤ m

def pack (g : Graph (Site k) W (Fin m)) : Packed g := by
  let rows := keptRows g
  let table : Vector (Fin m × Edge (Site k) W) rows.length := ⟨rows.toArray,by simp⟩
  have read (j : Fin rows.length) : table.get j=rows.get j := by simp [table,Vector.get]
  refine ⟨rows.length,table,?_,?_,?_⟩
  · intro id e
    simp only [read, ←List.mem_iff_get]
    simp [rows,keptRows,Option.map_eq_some_iff]
  · intro i j lt
    change (table.get i).1 < (table.get j).1
    rw [read,read]
    have ordered : rows.Pairwise (fun a b => a.1 < b.1) := by
      apply List.pairwise_filterMap.mpr
      refine (List.sortedLT_finRange m).pairwise.imp ?_
      intro a b h x hx y hy
      obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp hx
      obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp hy
      exact h
    exact ordered.rel_get_of_lt lt
  · exact (List.length_filterMap_le _ _).trans_eq List.length_finRange

def Packed.originalId {g : Graph (Site k) W (Fin m)} (p : Packed g) (i : Fin p.size) : Fin m :=
  (p.rows.get i).1

def Packed.edge {g : Graph (Site k) W (Fin m)} (p : Packed g) (i : Fin p.size) : Edge (Site k) W :=
  (p.rows.get i).2

theorem Packed.edge_at {g : Graph (Site k) W (Fin m)} (p : Packed g) (i : Fin p.size) :
    g (p.originalId i)=some (p.edge i) :=
  (p.complete _ _).mpr ⟨i,rfl⟩

def Packed.graph {g : Graph (Site k) W (Fin m)} (p : Packed g) : Graph (Site k) W (Fin p.size) :=
  fun j => some (p.edge j)

omit [Length D] [DecidableEq D] in
theorem Packed.incidence {g : Graph (Site k) D (Fin m)} (p : Packed g)
    (j : Fin p.size) (x y : Site k) (d : D) :
    Incident p.graph j x d y ↔ Incident g (p.originalId j) x d y := by
  simp [Incident, Packed.graph, p.edge_at]

omit [DecidableEq D] in
theorem Packed.distance_exact {g : Graph (Site k) D (Fin m)} (p : Packed g)
    (x y : Site k) (d : D) : IsDistance p.graph x y d ↔ IsDistance g x y d := by
  have walks {u v : Site k} {w : D} : OriginalWalk p.graph u v w ↔ OriginalWalk g u v w := by
    constructor
    · intro path
      induction path with
      | nil => exact .nil
      | snoc _ edge _ ih => exact .snoc ih ((p.incidence _ _ _ _).mp edge) trivial
    · intro path
      induction path with
      | nil => exact .nil
      | snoc _ edge _ ih =>
        obtain ⟨e,lookup,price,ends⟩ := edge
        obtain ⟨j,atj⟩ := (p.complete _ _).mp lookup
        refine .snoc ih ⟨p.edge j,rfl,?_,?_⟩ trivial
        · simpa [Packed.edge,atj] using price
        · simpa [Packed.edge,atj] using ends
  exact ⟨fun ⟨attain,least⟩ => ⟨walks.mp attain,fun w q => least w (walks.mpr q)⟩,
    fun ⟨attain,least⟩ => ⟨walks.mpr attain,fun w q => least w (walks.mp q)⟩⟩

/-- Construct the addresses and packed quotient with a shared representative table. -/
structure SourceMask.Quotient (mask : SourceMask es s) where
  addresses : Dense mask.projection
  addresses_eq : addresses = mask.addresses
  packed : Packed mask.compact

def SourceMask.quotient (mask : SourceMask es s) : mask.Quotient :=
  let a := mask.addresses
  let eq : DecidableEq (Fin (fixedPoints mask.projection).length) :=
    a.size_eq ▸ (inferInstance : DecidableEq (Fin a.size))
  let g := @ZeroContraction.withoutLoops _ _ _ eq
    (ZeroContraction.projected a.owner mask.filtered)
  ⟨a,rfl,ExecutableFrontend.pack g⟩

def SourceMask.pack (mask : SourceMask es s) : Packed mask.compact :=
  mask.quotient.packed

theorem SourceMask.pack_exact (mask : SourceMask es s) (v : Site n) (on : mask.active v) (d : D)
    (antisymm : ∀ {x y : D}, x≤y → y≤x → x=y) :
    IsDistance mask.pack.graph (mask.addresses.owner s) (mask.addresses.owner v) d ↔
      IsDistance (inputGraph es) s v d :=
  (mask.pack.distance_exact _ _ _).trans (mask.exact v on d antisymm)

theorem SourceMask.pack_nonzero (mask : SourceMask es s) (j : Fin mask.pack.size) :
    (mask.pack.edge j).weight≠0 := mask.retained_nonzero (mask.pack.edge_at j)

/-- Numerical MST weights are unchanged, and the tie key is the original record ID. -/
def Packed.prim {g : Graph (Site k) W (Fin m)} (p : Packed g) :
    TruncatedPrim.Graph k p.size (W ×ₗ Fin m) where
  edge j := ⟨(p.edge j).left,toLex ((p.edge j).weight,p.originalId j),(p.edge j).right⟩
  unique := by
    intro i j h
    exact p.increasing.injective (congrArg (fun a => (ofLex a).2) h)

def Packed.numerical {g : Graph (Site k) W (Fin m)} (p : Packed g) (j : Fin p.size) :
    Kruskal.Edge (Site k) W :=
  ⟨(p.edge j).left,(p.edge j).weight,(p.edge j).right⟩

/-- The compact positions can also serve as tie keys without changing any
comparison, since their order is the order of the original input positions. -/
theorem Packed.tag_order [LT W] {g : Graph (Site k) W (Fin m)} (p : Packed g) (i j : Fin p.size) :
    (p.prim.edge i).cost < (p.prim.edge j).cost ↔
      ((TruncatedPrim.tagged p.numerical).edge i).cost <
        ((TruncatedPrim.tagged p.numerical).edge j).cost := by
  simp only [Packed.prim,TruncatedPrim.tagged,Packed.numerical,Prod.Lex.lt_iff,ofLex_toLex]
  have ids : p.originalId i < p.originalId j ↔ i < j := p.increasing.lt_iff_lt
  rw [ids]

omit [DecidableEq D] in
theorem Packed.cut_connected {g : Graph (Site k) D (Fin m)} (p : Packed g) {T : Type*}
    (prim : TruncatedPrim.Graph k p.size T)
    (left : ∀ j, (prim.edge j).x=(p.edge j).left) (right : ∀ j, (prim.edge j).y=(p.edge j).right)
    (source : Site k) (reach : ∀ v, Reachable g source v) : TruncatedPrim.Connected prim := by
  classical
  intro S nonempty proper
  obtain ⟨x,xin⟩ := nonempty
  obtain ⟨y,yout⟩ := not_forall.mp (mt Finset.eq_univ_iff_forall.mpr proper)
  obtain ⟨_,toX⟩ := reach x
  obtain ⟨_,toY⟩ := reach y
  have cross {u v : Site k} {w : D} (path : OriginalWalk g u v w) :
      u∈S → v∉S → ∃ d, TruncatedPrim.eligible prim S d := by
    intro start
    induction path with
    | nil => exact fun outside => (outside start).elim
    | @snoc a b _ _ id _ edge _ ih =>
      intro outside
      by_cases inside : a∈S
      · obtain ⟨e,lookup,_,ends⟩ := edge
        obtain ⟨j,row⟩ := (p.complete _ _).mp lookup
        have same : p.edge j=e := congrArg Prod.snd row
        have hl := (left j).trans (congrArg Edge.left same)
        have hr := (right j).trans (congrArg Edge.right same)
        rcases ends with ⟨l,r⟩ | ⟨l,r⟩
        · refine ⟨(j,false),?_⟩
          simpa [TruncatedPrim.eligible,TruncatedPrim.tail,TruncatedPrim.head,hl,hr,l,r] using
            And.intro inside outside
        · refine ⟨(j,true),?_⟩
          simpa [TruncatedPrim.eligible,TruncatedPrim.tail,TruncatedPrim.head,hl,hr,l,r] using
            And.intro inside outside
      · exact ih inside
  exact cross ((ZeroContraction.reverse_walk toX).append toY) xin yout

theorem SourceMask.numerical_connected (mask : SourceMask es s) :
    TruncatedPrim.Connected (TruncatedPrim.tagged mask.pack.numerical) :=
  mask.pack.cut_connected _ (fun _ => rfl) (fun _ => rfl) _ mask.compact_connected

theorem SourceMask.prim_connected (mask : SourceMask es s) : TruncatedPrim.Connected mask.pack.prim :=
  mask.pack.cut_connected _ (fun _ => rfl) (fun _ => rfl) _ mask.compact_connected

def SourceMask.Quotient.source {mask : SourceMask es s} (q : mask.Quotient) :
    Site q.addresses.size :=
  q.addresses.size_eq.symm ▸ q.addresses.owner s

def SourceMask.Quotient.numerical {mask : SourceMask es s} (q : mask.Quotient) :
    Fin q.packed.size → Kruskal.Edge (Site q.addresses.size) D :=
  q.addresses.size_eq.symm ▸ q.packed.numerical

def SourceMask.Quotient.graph {mask : SourceMask es s} (q : mask.Quotient) :
    Graph (Site q.addresses.size) D (Fin q.packed.size) :=
  q.addresses.size_eq.symm ▸ q.packed.graph

private theorem numerical_graph_transport {a b : Nat} (h : a=b)
    {g : Graph (Site a) W (Fin m)} (p : Packed g) (i : Fin p.size) :
    let lookup : Graph (Site b) W (Fin p.size) := h ▸ p.graph
    let edge : Kruskal.Edge (Site b) W := (h ▸ p.numerical : Fin p.size → Kruskal.Edge (Site b) W) i
    lookup i = some ⟨edge.x,edge.y,edge.cost⟩ ∧ edge.cost = (p.edge i).weight := by
  subst b
  exact ⟨rfl,rfl⟩

theorem SourceMask.Quotient.numerical_row {mask : SourceMask es s} (q : mask.Quotient) (i : Fin q.packed.size) :
    q.graph i = some ⟨(q.numerical i).x,(q.numerical i).y,(q.numerical i).cost⟩ :=
  (numerical_graph_transport q.addresses.size_eq.symm q.packed i).1

theorem SourceMask.Quotient.numerical_nonzero {mask : SourceMask es s} (q : mask.Quotient) (i : Fin q.packed.size) :
    (q.numerical i).cost≠0 := by
  have weight : (q.numerical i).cost = (q.packed.edge i).weight :=
    (numerical_graph_transport q.addresses.size_eq.symm q.packed i).2
  rw [weight]
  exact mask.retained_nonzero (q.packed.edge_at i)

private theorem numerical_connected_transport {a b e : Nat} (h : a=b)
    (input : Fin e → Kruskal.Edge (Site a) W)
    (conn : TruncatedPrim.Connected (TruncatedPrim.tagged input)) :
    TruncatedPrim.Connected (TruncatedPrim.tagged (h ▸ input : Fin e → Kruskal.Edge (Site b) W)) := by
  subst b
  exact conn

theorem SourceMask.Quotient.numerical_connected {mask : SourceMask es s} (q : mask.Quotient) :
    TruncatedPrim.Connected (TruncatedPrim.tagged q.numerical) :=
  numerical_connected_transport q.addresses.size_eq.symm _
    (q.packed.cut_connected _ (fun _ => rfl) (fun _ => rfl) _ mask.compact_connected)

/-- The measured DFS and union-find work, plus the lengths of the three
materialized tables. Building and scanning these direct-address tables, and
testing each input ID for retention, add linear work. -/
theorem preprocessing_counts (es : InputEdges n m D) (s : Site n) :
    let visit := TightTreeRecovery.reachRun es s
    let q := (sourceMask es s).quotient
    visit.pops + visit.scans + visit.records.length + (componentRun (zeroPairs es)).2 +
      q.addresses.size + q.packed.size ≤ 13*m + n*(Accounting.L n+13) + 1 := by
  intro visit q
  have ⟨pops,scans,records⟩ := TightTreeRecovery.reach_work_counts es s
  have unions := zero_run_cost es
  have nodes := q.addresses.size_le
  have edges := q.packed.size_le
  change visit.pops ≤ 2*m+1 at pops
  change visit.scans ≤ 2*m at scans
  change visit.records.length ≤ n at records
  simp only [Nat.mul_add] at unions ⊢
  omega

end Pack

section RealMarks

open scoped NNReal

variable [DecidableEq ℝ≥0]
variable {realEs : InputEdges n m ℝ≥0} {source : Site n} {mask : SourceMask realEs source}

@[instance_reducible] private def comparisonOrder {W : Type*} [PartialOrder W] (total : ∀ a b : W, a≤b ∨ b≤a)
    (compare : DecidableLE W) : LinearOrder W where
  le_total := total
  toDecidableLE := compare

/-- Execute the four passes and postorder marking using supplied real
comparisons. The resulting data has the interface of `OriginalMarks.prepare`. -/
def SourceMask.Quotient.prepare (q : mask.Quotient) (compare : DecidableLE ℝ≥0) (k : Nat) (hk : 0<k) :
    OriginalMarks.Prepared q.numerical q.source k := by
  let total : ∀ a b : ℝ≥0, a≤b ∨ b≤a := le_total
  letI : LinearOrder ℝ≥0 := comparisonOrder total compare
  let g := TruncatedPrim.tagged q.numerical
  let passes := TruncatedPrim.four g q.numerical_connected
  have nonempty := Nat.zero_lt_of_lt q.source.isLt
  have spans := (TruncatedPrim.four_passes g q.numerical_connected nonempty).2.1
  let tree := MSTTreeBuilder.rooted g (TruncatedPrim.rows g) passes.kept q.source (spans q.source)
  exact ⟨passes.kept,tree,passes.witnessed,AutomaticMarkedMST.select _ q.source k hk⟩

theorem SourceMask.Quotient.arc_iff (q : mask.Quotient) (x y : Site q.addresses.size) (w : ℝ≥0) :
    OriginalMarks.Arc q.numerical x w y ↔ ∃ i, Incident q.graph i x w y := by
  constructor
  · rintro ⟨i,c,ends⟩
    exact ⟨i,_,q.numerical_row i,c,ends.imp id And.symm⟩
  · rintro ⟨i,e,lookup,c,ends⟩
    rw [q.numerical_row i] at lookup
    cases Option.some.inj lookup
    exact ⟨i,c,ends.imp id And.symm⟩

theorem SourceMask.Quotient.walk_iff (q : mask.Quotient) (x y : Site q.addresses.size) (w : ℝ≥0) :
    Hardening.Walk (OriginalMarks.Arc q.numerical) x y w ↔ OriginalWalk q.graph x y w := by
  constructor
  · intro p
    induction p with
    | nil => exact .nil
    | snoc _ arc ih =>
      obtain ⟨_,edge⟩ := (q.arc_iff _ _ _).mp arc
      exact .snoc ih edge trivial
  · intro p
    induction p with
    | nil => exact .nil
    | snoc _ edge _ ih => exact .snoc ih ((q.arc_iff _ _ _).mpr ⟨_,edge⟩)

noncomputable def SourceMask.Quotient.first (q : mask.Quotient)
    (compare : DecidableLE ℝ≥0) (k : Nat) (hk : 0<k) :
    OriginalMarks.Table q.numerical (OriginalMarks.selected (q.prepare compare k hk)) k q.source :=
  OriginalMarks.first (q.prepare compare k hk) (fun i => pos_iff_ne_zero.mpr (q.numerical_nonzero i)) hk

/-- The first marked-set prices are attained and minimal using the packed
edges. The packing bijection recovers the original ID of each such edge. -/
theorem SourceMask.Quotient.first_nearest (q : mask.Quotient) (compare : DecidableLE ℝ≥0)
    (k : Nat) (hk : 0<k) (x : Site q.addresses.size) :
    let bits := OriginalMarks.selected (q.prepare compare k hk)
    let price := (q.first compare k hk).label x
    (∃ y, bits y=true ∧ OriginalWalk q.graph x y price) ∧
      (∀ y w, bits y=true → OriginalWalk q.graph x y w → price≤w) := by
  intro bits price
  obtain ⟨⟨y,mark,walk⟩,least⟩ := (q.first compare k hk).exact x
  exact ⟨⟨y,mark,(q.walk_iff _ _ _).mp walk⟩,fun y w mark p => least y w mark ((q.walk_iff _ _ _).mpr p)⟩

theorem SourceMask.Quotient.first_singleton (q : mask.Quotient) (compare : DecidableLE ℝ≥0)
    (k : Nat) (hk : 0<k) (one : q.addresses.size=1) (x : Site q.addresses.size) :
    (q.first compare k hk).label x=0 := by
  have same : x=q.source := by
    apply Fin.ext
    have a := x.isLt
    have b := q.source.isLt
    omega
  subst x
  exact le_antisymm ((q.first_nearest compare k hk _).2 _ 0 (q.prepare compare k hk).pick.source .nil) zero_le

end RealMarks

end UndirectedSSSP.ExecutableFrontend
