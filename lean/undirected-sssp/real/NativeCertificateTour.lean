import NativeCertificateTrace

/-! A physical certificate tree is obtained by joining two disjoint
vertex sets with their stored endpoint-to-endpoint original graph
route. DFS is spliced at the actual bridge endpoint, independently of
the displayed left/right merge order. -/

noncomputable section
set_option maxHeartbeats 1500000
namespace UndirectedSSSP.NativeCertificateTour
open scoped NNReal
open NativeMergeHierarchy (Tree Link)
open NativeClockGaps (Leg Anchors)
open NativeCertificateTrace (Trace stationary join)
open OriginalOutput (Graph)
variable {n : Nat} {V I J W : Type*} {G : Graph V ℝ≥0 J} {points : Anchors (Fin n) V}

inductive Certificate (G : Graph V ℝ≥0 J) (points : Anchors (Fin n) V) : Tree n I W → Type _ where
  | leaf (x : Fin n) : Certificate G points (.leaf x)
  | fork {l r : Tree n I W} {e : Link n I W} (left : Certificate G points l) (bridge : Leg G points e.tail e.head)
      (right : Certificate G points r) : Certificate G points (.join l e r)

def attach : (t : Tree n I W) → ((e : Link n I W) → e∈t.links → Leg G points e.tail e.head) → Certificate G points t
  | .leaf x,_ => .leaf x
  | .join l e r,legs => .fork
    (attach l (fun x hx => legs x (List.mem_cons_of_mem _ (List.mem_append_left _ hx))))
    (legs e List.mem_cons_self)
    (attach r (fun x hx => legs x (List.mem_cons_of_mem _ (List.mem_append_right _ hx))))

namespace Certificate
variable {t : Tree n I W}

def mass : {t : Tree n I W} → Certificate G points t → ℝ
  | _,.leaf _ => 0
  | _,.fork l edge r => l.mass+edge.cost+r.mass

theorem mass_nonnegative (cert : Certificate G points t) : 0≤cert.mass := by
  induction cert with
  | leaf => exact le_rfl
  | fork l e r il ir => exact add_nonneg (add_nonneg il (NativeCertificateTrace.nonneg e)) ir

/-- A closed depth-first walk starts at any member of its component.
At the first visit of the actual joining endpoint it follows the
numbered bridge to the other component, visits it, and returns along
the same bridge. -/
def tour : {t : Tree n I W} → Certificate G points t → t.Joined → (z : Fin n) → z∈t.leaves → Trace G points z z
  | .leaf _,.leaf _,_,z,_ => Trace.single z
  | .join l _ _,.fork L bridge R,h,z,hz =>
    if inside : z∈l.leaves then
      Trace.splice (Trace.excursion bridge (R.tour h.2.2.2 _ h.2.1)) (L.tour h.2.2.1 z inside)
    else
      Trace.splice (Trace.excursion bridge.back (L.tour h.2.2.1 _ h.1))
        (R.tour h.2.2.2 z ((List.mem_append.mp hz).resolve_left inside))

private theorem insert_perm {A : Type*} [DecidableEq A] (x : A) (ys xs : List A) (present : x∈xs) :
    (Trace.insertAfter x ys xs).Perm (xs++ys) := by
  induction xs with
  | nil => contradiction
  | cons a as ih =>
    by_cases h : a=x
    · simp only [Trace.insertAfter,ite_eq_left h,List.cons_append,List.perm_cons]
      exact List.perm_append_comm
    · simp only [Trace.insertAfter,ite_eq_right h,List.cons_append,List.perm_cons]
      exact ih ((List.mem_cons.mp present).resolve_left (Ne.symm h))

theorem tour_visits (cert : Certificate G points t) (h : t.Joined) (z : Fin n) (hz : z∈t.leaves) :
    (cert.tour h z hz).visits.Perm t.leaves := by
  induction t generalizing z with
  | leaf x =>
    have eq : z=x := List.mem_singleton.mp hz
    cases cert
    simp [tour,Tree.leaves,eq]
  | join l e r il ir =>
    cases cert with
    | fork L edge R =>
      by_cases inside : z∈l.leaves
      · have left := il L h.2.2.1 z inside
        have right := ir R h.2.2.2 e.head h.2.1
        simp only [tour,dite_eq_left inside,Trace.splice_visits,Trace.excursion_visits,Tree.leaves]
        exact (insert_perm _ _ _ (left.mem_iff.mpr h.1)).trans (left.append right)
      · have right := ir R h.2.2.2 z ((List.mem_append.mp hz).resolve_left inside)
        have left := il L h.2.2.1 e.tail h.1
        simp only [tour,dite_eq_right inside,Trace.splice_visits,Trace.excursion_visits,Tree.leaves]
        exact (insert_perm _ _ _ (right.mem_iff.mpr h.2.1)).trans ((right.append left).trans List.perm_append_comm)

theorem tour_unique (cert : Certificate G points t) (h : t.Joined) (clean : t.leaves.Nodup) (z : Fin n) (hz : z∈t.leaves) :
    (cert.tour h z hz).visits.Nodup := (cert.tour_visits h z hz).nodup_iff.mpr clean

/-- Every real joining route occurs once in each direction. -/
theorem tour_cost (cert : Certificate G points t) (h : t.Joined) (z : Fin n) (hz : z∈t.leaves) :
    (cert.tour h z hz).cost=2*cert.mass := by
  induction t generalizing z with
  | leaf => cases cert; simp [tour,mass]
  | join l e r il ir =>
    cases cert with
    | fork L edge R =>
      by_cases inside : z∈l.leaves
      · have found := (L.tour_visits h.2.2.1 z inside).mem_iff.mpr h.1
        simp only [tour,dite_eq_left inside,Trace.splice_cost _ _ found,Trace.excursion_cost,il,ir,mass]
        ring
      · have found := (R.tour_visits h.2.2.2 z ((List.mem_append.mp hz).resolve_left inside)).mem_iff.mpr h.2.1
        simp only [tour,dite_eq_right inside,Trace.splice_cost _ _ found,Trace.excursion_cost,il,ir,mass,NativeCertificateTrace.back_cost]
        ring

/-- Connect arbitrary entrances using only branches of this certificate
and the physical joining routes it actually stores. -/
def route : {t : Tree n I W} → Certificate G points t → t.Joined → (a b : Fin n) →
    a∈t.leaves → b∈t.leaves → Leg G points a b
  | .leaf _,.leaf _,_,a,b,ha,hb =>
    have eq : a=b := (List.mem_singleton.mp ha).trans (List.mem_singleton.mp hb).symm
    eq ▸ stationary a
  | .join l _ _,.fork L edge R,h,a,b,ha,hb =>
    if ax : a∈l.leaves then
      if bx : b∈l.leaves then L.route h.2.2.1 a b ax bx
      else join (L.route h.2.2.1 a _ ax h.1)
        (join edge (R.route h.2.2.2 _ b h.2.1 ((List.mem_append.mp hb).resolve_left bx)))
    else
      if bx : b∈l.leaves then
        join (R.route h.2.2.2 a _ ((List.mem_append.mp ha).resolve_left ax) h.2.1)
          (join edge.back (L.route h.2.2.1 _ b h.1 bx))
      else R.route h.2.2.2 a b ((List.mem_append.mp ha).resolve_left ax) ((List.mem_append.mp hb).resolve_left bx)

theorem route_cost (cert : Certificate G points t) (h : t.Joined) (a b : Fin n) (ha : a∈t.leaves) (hb : b∈t.leaves) :
    (cert.route h a b ha hb).cost≤cert.mass := by
  induction t generalizing a b with
  | leaf x =>
    have a0 : a=x := List.mem_singleton.mp ha
    have b0 : b=x := List.mem_singleton.mp hb
    subst a b
    cases cert
    simp [route,mass]
  | join l e r il ir =>
    cases cert with
    | fork L edge R =>
      have left := L.mass_nonnegative
      have right := R.mass_nonnegative
      have bridge := NativeCertificateTrace.nonneg edge
      by_cases ax : a∈l.leaves <;> by_cases bx : b∈l.leaves
      · simpa only [route,dite_eq_left ax,dite_eq_left bx,mass] using
          (il L h.2.2.1 a b ax bx).trans (by linarith : L.mass≤L.mass+edge.cost+R.mass)
      · have rb := (List.mem_append.mp hb).resolve_left bx
        simp only [route,dite_eq_left ax,dite_eq_right bx,NativeCertificateTrace.join_cost,mass]
        linarith [il L h.2.2.1 a e.tail ax h.1,ir R h.2.2.2 e.head b h.2.1 rb]
      · have ra := (List.mem_append.mp ha).resolve_left ax
        simp only [route,dite_eq_right ax,dite_eq_left bx,NativeCertificateTrace.join_cost,NativeCertificateTrace.back_cost,mass]
        linarith [ir R h.2.2.2 a e.head ra h.2.1,il L h.2.2.1 e.tail b h.1 bx]
      · have ra := (List.mem_append.mp ha).resolve_left ax
        have rb := (List.mem_append.mp hb).resolve_left bx
        simpa only [route,dite_eq_right ax,dite_eq_right bx,mass] using
          (ir R h.2.2.2 a b ra rb).trans (by linarith : R.mass≤L.mass+edge.cost+R.mass)

end Certificate
end UndirectedSSSP.NativeCertificateTour
