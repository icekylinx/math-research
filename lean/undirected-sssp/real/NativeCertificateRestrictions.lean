import NativeCertificateTour

/-! Restrict one physical DFS preorder to a merge subtree. Its order
is exactly the physical DFS starting at the entry that the global walk
actually chose there. All excursions through the rest of the global
certificate disappear. -/

noncomputable section
set_option maxHeartbeats 1800000
namespace UndirectedSSSP.NativeCertificateRestrictions
open scoped NNReal
open NativeMergeHierarchy (Tree Link)
open NativeClockGaps (Leg Anchors)
open NativeCertificateTrace (Trace)
open NativeCertificateTour (Certificate)
open OriginalOutput (Graph)
variable {n : Nat} {V I J W : Type*} {G : Graph V ℝ≥0 J} {points : Anchors (Fin n) V}

inductive Node : Tree n I W → Type _ where
  | root {t} : Node t
  | left {l r} {e} (node : Node l) : Node (.join l e r)
  | right {l r} {e} (node : Node r) : Node (.join l e r)

namespace Node

def tree : {t : Tree n I W} → Node t → Tree n I W
  | t,.root => t
  | _,.left u | _,.right u => u.tree

def certificate : {t : Tree n I W} → (u : Node t) → Certificate G points t → Certificate G points u.tree
  | _,.root,cert => cert
  | _,.left u,.fork l _ _ => u.certificate l
  | _,.right u,.fork _ _ r => u.certificate r

theorem subset {t : Tree n I W} (u : Node t) : u.tree.leaves⊆t.leaves := by
  induction u with
  | root => exact fun _ h => h
  | left u ih => exact fun _ h => List.mem_append_left _ (ih h)
  | right u ih => exact fun _ h => List.mem_append_right _ (ih h)

theorem joined {t : Tree n I W} (u : Node t) (h : t.Joined) : u.tree.Joined := by
  induction u with
  | root => exact h
  | left u ih => exact ih h.2.2.1
  | right u ih => exact ih h.2.2.2

end Node

private theorem omit_insert {A : Type*} [DecidableEq A] (x : A) (ys xs : List A) (take : A→Bool)
    (absent : ys.filter take=[]) : (Trace.insertAfter x ys xs).filter take=xs.filter take := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    by_cases eq : a=x
    · subst a; cases test : take x <;> simp [Trace.insertAfter,test,List.filter_append,absent]
    · cases test : take a <;> simp [Trace.insertAfter,eq,test,ih]

private theorem only_insert {A : Type*} [DecidableEq A] (x : A) (ys xs : List A) (take : A→Bool)
    (absent : ∀a∈xs,take a=false) (inside : x∈xs) : (Trace.insertAfter x ys xs).filter take=ys.filter take := by
  induction xs with
  | nil => contradiction
  | cons a as ih =>
    have skip := absent a List.mem_cons_self
    have rest : ∀ a∈as,take a=false := fun b h => absent b (List.mem_cons_of_mem _ h)
    by_cases eq : a=x
    · subst a
      have empty : as.filter take=[] := List.filter_eq_nil_iff.mpr (fun a h => by simp [rest a h])
      simp [Trace.insertAfter,List.filter_append,empty,skip]
    · simp [Trace.insertAfter,eq,skip,ih rest ((List.mem_cons.mp inside).resolve_left (Ne.symm eq))]

private theorem partition {A : Type*} [DecidableEq A] {x : A} {xs ys l r : List A}
    (left : xs.Perm l) (right : ys.Perm r) (cross : ∀ a∈l, a∉r) (added : x∈l) :
    (Trace.insertAfter x ys xs).filter (fun a => decide (a∈l))=xs ∧
      (Trace.insertAfter x ys xs).filter (fun a => decide (a∈r))=ys := by
  have keepL : xs.filter (fun a => decide (a∈l))=xs :=
    List.filter_eq_self.mpr (fun a h => decide_eq_true (left.mem_iff.mp h))
  have keepR : ys.filter (fun a => decide (a∈r))=ys :=
    List.filter_eq_self.mpr (fun a h => decide_eq_true (right.mem_iff.mp h))
  have omitR : ys.filter (fun a => decide (a∈l))=[] := List.filter_eq_nil_iff.mpr (fun a h yes =>
    cross a (of_decide_eq_true yes) (right.mem_iff.mp h))
  have omitL : ∀a∈xs,decide (a∈r)=false := fun a h => decide_eq_false (cross a (left.mem_iff.mp h))
  exact ⟨(omit_insert x ys xs _ omitR).trans keepL,(only_insert x ys xs _ omitL (left.mem_iff.mpr added)).trans keepR⟩

def leftEntry {l r : Tree n I W} {e : Link n I W}
    (h : (Tree.join l e r).Joined) (z : Fin n) : {x : Fin n // x∈l.leaves} :=
  if inside : z∈l.leaves then ⟨z,inside⟩ else ⟨e.tail,h.1⟩

def rightEntry {l r : Tree n I W} {e : Link n I W}
    (h : (Tree.join l e r).Joined) (z : Fin n) (hz : z∈(Tree.join l e r).leaves) : {x : Fin n // x∈r.leaves} :=
  if inside : z∈l.leaves then ⟨e.head,h.2.1⟩ else ⟨z,(List.mem_append.mp hz).resolve_left inside⟩

def Node.entry : {t : Tree n I W} → (u : Node t) → t.Joined → (z : Fin n) → z∈t.leaves →
    {x : Fin n // x∈u.tree.leaves}
  | _,.root,_,z,hz => ⟨z,hz⟩
  | _,.left u,h,z,_ => let e := leftEntry h z; u.entry h.2.2.1 e.val e.property
  | _,.right u,h,z,hz => let e := rightEntry h z hz; u.entry h.2.2.2 e.val e.property

theorem child_orders {l r : Tree n I W} {e : Link n I W}
    (L : Certificate G points l) (leg : Leg G points e.tail e.head) (R : Certificate G points r)
    (h : (Tree.join l e r).Joined) (clean : (Tree.join l e r).leaves.Nodup) (z : Fin n) (hz : z∈(Tree.join l e r).leaves) :
    let global := ((Certificate.fork L leg R).tour h z hz).visits
    let a := leftEntry h z
    let b := rightEntry h z hz
    global.filter (fun x => decide (x∈l.leaves))=(L.tour h.2.2.1 a.val a.property).visits ∧
      global.filter (fun x => decide (x∈r.leaves))=(R.tour h.2.2.2 b.val b.property).visits := by
  intro global a b
  have cross : ∀x∈l.leaves,x∉r.leaves := fun x hx hy => (List.nodup_append.mp clean).2.2 x hx x hy rfl
  by_cases belongs : z∈l.leaves
  · have pair := partition (L.tour_visits h.2.2.1 z belongs) (R.tour_visits h.2.2.2 e.head h.2.1) cross h.1
    have eqA : a=⟨z,belongs⟩ := by
      dsimp only [a,leftEntry]
      split <;> rfl
    have eqB : b=⟨e.head,h.2.1⟩ := by
      dsimp only [b,rightEntry]
      split <;> rfl
    rw [eqA,eqB]
    simpa only [global,Certificate.tour,dite_eq_left belongs,Trace.splice_visits,Trace.excursion_visits] using pair
  · have home := (List.mem_append.mp hz).resolve_left belongs
    have pair := partition (R.tour_visits h.2.2.2 z home) (L.tour_visits h.2.2.1 e.tail h.1)
      (fun x xr xl => cross x xl xr) h.2.1
    have eqA : a=⟨e.tail,h.1⟩ := by
      dsimp only [a,leftEntry]
      split <;> first | rfl | contradiction
    have eqB : b=⟨z,home⟩ := by
      dsimp only [b,rightEntry]
      split <;> first | rfl | contradiction
    rw [eqA,eqB]
    simpa only [global,Certificate.tour,dite_eq_right belongs,Trace.splice_visits,Trace.excursion_visits]
      using And.intro pair.2 pair.1

private theorem nested_filters {A : Type*} [DecidableEq A] (xs outer inner : List A) (contains : inner⊆outer) :
    (xs.filter (fun x => decide (x∈outer))).filter (fun x => decide (x∈inner))=xs.filter (fun x => decide (x∈inner)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases small : x∈inner
    · simp [small,contains small,ih]
    · by_cases large : x∈outer <;> simp [small,large,ih]

/-- Restricting the global physical vertex order to *any* merge subtree
gives that subtree's own physical DFS at the computed internal entry. -/
theorem restrict {t : Tree n I W} (u : Node t) (cert : Certificate G points t) (h : t.Joined)
    (clean : t.leaves.Nodup) (z : Fin n) (hz : z∈t.leaves) :
    let entry := u.entry h z hz
    (cert.tour h z hz).visits.filter (fun x => decide (x∈u.tree.leaves))=
      ((u.certificate cert).tour (u.joined h) entry.val entry.property).visits := by
  induction u generalizing z with
  | root =>
    exact List.filter_eq_self.mpr (fun _ pos => decide_eq_true ((cert.tour_visits h z hz).mem_iff.mp pos))
  | @left l r e u ih =>
    cases cert with
    | fork L leg R =>
      have ordered := (child_orders L leg R h clean z hz).1
      let x := leftEntry h z
      have inner := ih L h.2.2.1 (List.nodup_append.mp clean).1 x.val x.property
      change List.filter (fun a => decide (a∈u.tree.leaves)) _=_
      rw [←nested_filters _ l.leaves u.tree.leaves u.subset,ordered]
      exact inner
  | @right l r e u ih =>
    cases cert with
    | fork L leg R =>
      have ordered := (child_orders L leg R h clean z hz).2
      let x := rightEntry h z hz
      have inner := ih R h.2.2.2 (List.nodup_append.mp clean).2.1 x.val x.property
      change List.filter (fun a => decide (a∈u.tree.leaves)) _=_
      rw [←nested_filters _ r.leaves u.tree.leaves u.subset,ordered]
      exact inner

end UndirectedSSSP.NativeCertificateRestrictions
