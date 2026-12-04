import NativeCertificateRestrictions

/-! Actual bidirectional administrative gap routes between physical
representatives sorted by a global certificate DFS. Every merge node
pays only twice its own certificate mass for its internal subsequence.
An arbitrary entrance and exit raise the bound to four times mass. -/

noncomputable section
set_option maxHeartbeats 1500000
namespace UndirectedSSSP.NativeCertificateGaps
open scoped NNReal
open NativeMergeHierarchy (Tree Link)
open NativeClockGaps (Leg Anchors)
open NativeCertificateTrace (Trace)
open NativeCertificateTour (Certificate)
open NativeCertificateRestrictions (Node)
open OriginalOutput (Graph)
variable {A V I J W : Type*} {n : Nat} {G : Graph V ℝ≥0 J}

structure Gap (G : Graph V ℝ≥0 J) (points : Anchors A V) where
  tail : A
  head : A
  leg : Leg G points tail head

def Gap.ends {points : Anchors A V} (g : Gap G points) := (g.tail,g.head)

namespace Walk
variable {points : Anchors A V}

def following : {a b : A} → Trace G points a b → List (Gap G points)
  | _,_,.finish _ => []
  | a,_,@Trace.visit _ _ _ _ _ _ u _ leg rest => ⟨a,u,leg⟩::following rest

def internal : {a b : A} → Trace G points a b → List (Gap G points)
  | _,_,.finish _ => []
  | _,_,.visit _ rest => following rest

private theorem following_ends {a b : A} (p : Trace G points a b) :
    (following p).map Gap.ends=(a::p.visits).zip p.visits := by
  induction p with
  | finish => rfl
  | visit leg rest ih => simp [following,Trace.visits,Gap.ends,ih]

theorem ends {a b : A} (p : Trace G points a b) :
    (internal p).map Gap.ends=p.visits.zip p.visits.tail := by
  cases p with
  | finish => rfl
  | visit leg rest => exact following_ends rest

private theorem following_cost {a b : A} (p : Trace G points a b) :
    ((following p).map (fun g => g.leg.cost)).sum≤p.cost := by
  induction p with
  | finish leg => exact NativeCertificateTrace.nonneg leg
  | visit leg rest ih => exact add_le_add le_rfl ih

theorem cost {a b : A} (p : Trace G points a b) :
    ((internal p).map (fun g => g.leg.cost)).sum≤p.cost := by
  cases p with
  | finish leg => exact NativeCertificateTrace.nonneg leg
  | visit leg rest =>
    exact (following_cost rest).trans (le_add_of_nonneg_left (NativeCertificateTrace.nonneg leg))

end Walk

section Interior
variable {points : Anchors (Fin n) V} {t : Tree n I W}

def tour (u : Node t) (cert : Certificate G points t) (h : t.Joined) (z : Fin n) (hz : z∈t.leaves)
    (take : Fin n→Bool) :=
  let e := u.entry h z hz
  Trace.retain take ((u.certificate cert).tour (u.joined h) e.val e.property)

theorem selected (u : Node t) (cert : Certificate G points t) (h : t.Joined) (clean : t.leaves.Nodup)
    (z : Fin n) (hz : z∈t.leaves) (take : Fin n→Bool) :
    (tour u cert h z hz take).visits=((cert.tour h z hz).visits.filter (fun x => decide (x∈u.tree.leaves))).filter take := by
  rw [NativeCertificateRestrictions.restrict u cert h clean z hz]
  exact Trace.retain_visits ..

theorem tour_cost (u : Node t) (cert : Certificate G points t) (h : t.Joined) (z : Fin n)
    (hz : z∈t.leaves) (take : Fin n→Bool) : (tour u cert h z hz take).cost=2*(u.certificate cert).mass := by
  rw [tour,Trace.retain_cost,Certificate.tour_cost]

private theorem extract {A : Type*} [DecidableEq A] {xs ys : List A} (sub : xs.Sublist ys) (unique : ys.Nodup) :
    ys.filter (fun x => decide (x∈xs))=xs := by
  induction sub with
  | slnil => rfl
  | @cons l r a order ih =>
    obtain ⟨fresh,clean⟩ := List.nodup_cons.mp unique
    have absent : a∉l := fun hx => fresh (order.subset hx)
    simp [absent,ih clean]
  | @cons_cons l r a order ih =>
    obtain ⟨fresh,clean⟩ := List.nodup_cons.mp unique
    have skip : r.filter (fun x => decide (x∈a::l))=r.filter (fun x => decide (x∈l)) := by
      apply List.filter_congr
      intro x present
      have diff : x≠a := fun eq => fresh (eq ▸ present)
      simp [diff]
    simpa using congrArg (List.cons a) (skip.trans (ih clean))

/-- The registered gap list contains the actual leg for every successive
pair in the requested global-preorder subsequence. -/
def gaps (u : Node t) (cert : Certificate G points t) (h : t.Joined) (z : Fin n) (hz : z∈t.leaves)
    (representatives : List (Fin n)) :=
  Walk.internal (tour u cert h z hz (fun x => decide (x∈representatives)))

theorem internal (u : Node t) (cert : Certificate G points t) (h : t.Joined) (clean : t.leaves.Nodup)
    (z : Fin n) (hz : z∈t.leaves) (representatives : List (Fin n))
    (inOrder : representatives.Sublist (cert.tour h z hz).visits)
    (inside : ∀x∈representatives,x∈u.tree.leaves) :
    let legs := gaps u cert h z hz representatives
    legs.map Gap.ends=representatives.zip representatives.tail ∧
      (legs.map (fun g => g.leg.cost)).sum≤2*(u.certificate cert).mass := by
  let keep (x : Fin n) := decide (x∈u.tree.leaves)
  let chosen (x : Fin n) := decide (x∈representatives)
  have retainAll : representatives.filter keep=representatives := List.filter_eq_self.mpr (fun x hx => decide_eq_true (inside x hx))
  have order : representatives.Sublist ((cert.tour h z hz).visits.filter keep) := by
    simpa only [retainAll] using inOrder.filter keep
  have noDuplicates := (cert.tour_unique h clean z hz).filter keep
  have names := (selected u cert h clean z hz chosen).trans (extract order noDuplicates)
  exact ⟨(Walk.ends _).trans (congrArg (fun xs : List (Fin n) => xs.zip xs.tail) names),
    (Walk.cost _).trans_eq (tour_cost u cert h z hz chosen)⟩

/-- An entry and exit chosen by the administrative predecessor can differ
from the intrinsic DFS entry. Their connecting paths cost at most one
subtree mass each. -/
def between (u : Node t) (cert : Certificate G points t) (h : t.Joined)
    (z : Fin n) (hz : z∈t.leaves) (take : Fin n→Bool) (a b : Fin n) (ha : a∈u.tree.leaves) (hb : b∈u.tree.leaves) :
    Trace G points a b :=
  let child := u.certificate cert
  let e := u.entry h z hz
  let first := child.route (u.joined h) a e.val ha e.property
  let last := child.route (u.joined h) e.val b e.property hb
  Trace.prepend first ((tour u cert h z hz take).append (.finish last))

theorem between_cost (u : Node t) (cert : Certificate G points t) (h : t.Joined) (z : Fin n)
    (hz : z∈t.leaves) (take : Fin n→Bool) (a b : Fin n) (ha : a∈u.tree.leaves) (hb : b∈u.tree.leaves) :
    (between u cert h z hz take a b ha hb).cost≤4*(u.certificate cert).mass := by
  simp only [between,Trace.prepend_cost,Trace.append_cost,Trace.cost,tour_cost]
  let e := u.entry h z hz
  linarith [(u.certificate cert).route_cost (u.joined h) a e.val ha e.property,
    (u.certificate cert).route_cost (u.joined h) e.val b e.property hb]

theorem between_visits (u : Node t) (cert : Certificate G points t) (h : t.Joined) (clean : t.leaves.Nodup)
    (z : Fin n) (hz : z∈t.leaves) (take : Fin n→Bool) (a b : Fin n) (ha : a∈u.tree.leaves) (hb : b∈u.tree.leaves) :
    (between u cert h z hz take a b ha hb).visits=
      ((cert.tour h z hz).visits.filter (fun x => decide (x∈u.tree.leaves))).filter take := by
  simp only [between,Trace.prepend_visits,Trace.append_visits,Trace.visits,List.append_nil,selected u cert h clean]

end Interior
end UndirectedSSSP.NativeCertificateGaps
