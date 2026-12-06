import NativeCertificateCopyRoster

/-! Materialize genuine routes between consecutive real copies after
stable certificate bucketing. Inert endpoints support the walk but do
not become administrative gap endpoints. Every selected physical group
inside one old certificate subtree costs at most twice its own mass. -/

noncomputable section
set_option maxHeartbeats 1900000
namespace UndirectedSSSP.NativeCertificateCopyGaps
open scoped NNReal
open NativeClockGaps (Anchors Leg)
open NativeCertificateTrace (Trace)
open NativeCertificateTour (Certificate)
open NativeCertificateRestrictions (Node)
open NativeCertificateGaps (Gap)
open NativeCertificateCopies (anchors roster walk)
open NativeMergeHierarchy (Tree)
open OriginalOutput (Graph)
variable {A V I J W : Type*} {n : Nat} {G : Graph V ℝ≥0 J}
    {points : Anchors (Fin n) V}

def pointsAt (origin : A→Fin n) (points : Anchors (Fin n) V) : Anchors A V :=
  ⟨points.site ∘ origin,points.offset ∘ origin⟩

def realGap (origin : A→Fin n) (edge : Gap G (anchors origin points)) :
    Option (Gap G (pointsAt origin points)) :=
  match edge with
  | ⟨.inr a,.inr b,path⟩ => some ⟨a,b,⟨path.horizontal,path.path,path.vertical,path.shift⟩⟩
  | _ => none

def pair : (Sum (Fin n) A×Sum (Fin n) A)→Option (A×A)
  | (.inr a,.inr b) => some (a,b)
  | _ => none

def realGaps (origin : A→Fin n) (edges : List (Gap G (anchors origin points))) :=
  edges.filterMap (realGap origin)

theorem mapped (origin : A→Fin n) (edges : List (Gap G (anchors origin points))) :
    (realGaps origin edges).map Gap.ends=(edges.map Gap.ends).filterMap pair := by
  induction edges with
  | nil => rfl
  | cons edge rest ih =>
    obtain ⟨a,b,path⟩ := edge
    cases a <;> cases b
    all_goals simp only [realGaps,List.filterMap_cons,realGap,List.map_cons,Gap.ends,pair]
    all_goals first | exact ih | exact congrArg (List.cons _) ih

theorem no_more (origin : A→Fin n) (edges : List (Gap G (anchors origin points))) :
    ((realGaps origin edges).map (fun edge => edge.leg.cost)).sum≤(edges.map (fun edge => edge.leg.cost)).sum := by
  induction edges with
  | nil => exact le_rfl
  | cons edge rest ih =>
    obtain ⟨a,b,path⟩ := edge
    have nonnegative := NativeCertificateTrace.nonneg path
    cases a <;> cases b
    all_goals simp only [realGaps,List.filterMap_cons,realGap,List.map_cons,List.sum_cons]
    all_goals first | exact ih.trans (le_add_of_nonneg_left nonnegative) | exact add_le_add le_rfl ih

theorem pairs (xs : List A) :
    (((xs.map (Sum.inr : A→Sum (Fin n) A)).zip (xs.map Sum.inr).tail).filterMap pair)=xs.zip xs.tail := by
  induction xs using List.twoStepInduction with
  | nil => rfl
  | singleton a => rfl
  | cons_cons a b rest _ ih =>
    simpa only [List.map_cons,List.tail_cons,List.zip_cons_cons,List.filterMap_cons,pair] using congrArg (List.cons (a,b)) (ih b)

def gaps (origin : A→Fin n) (xs : List A) {a b : Fin n} (path : Trace G points a b) :=
  realGaps origin (NativeCertificateGaps.Walk.internal (walk origin xs path))

theorem ends (origin : A→Fin n) (xs : List A) {a b : Fin n} (path : Trace G points a b) :
    (gaps origin xs path).map Gap.ends=(roster origin xs path.visits).zip (roster origin xs path.visits).tail := by
  rw [gaps,mapped,(NativeCertificateCopies.gaps origin xs path).1,pairs]

theorem cost (origin : A→Fin n) (xs : List A) {a b : Fin n} (path : Trace G points a b) :
    ((gaps origin xs path).map (fun edge => edge.leg.cost)).sum≤path.cost :=
  (no_more origin _).trans (NativeCertificateCopies.gaps origin xs path).2

variable {t : Tree n I W}

def group (origin : A→Fin n) (xs : List A) (keep : A→Bool) (u : Node t) (cert : Certificate G points t)
    (joined : t.Joined) (root : Fin n) (present : root∈t.leaves) :=
  gaps origin (xs.filter keep) (NativeCertificateGaps.tour u cert joined root present (fun _ => true))

theorem named (origin : A→Fin n) (xs : List A) (keep : A→Bool) (u : Node t) (cert : Certificate G points t)
    (joined : t.Joined) (unique : t.leaves.Nodup) (root : Fin n) (present : root∈t.leaves) :
    let requested := ((roster origin xs (cert.tour joined root present).visits).filter
      (fun a => decide (origin a∈u.tree.leaves))).filter keep
    (group origin xs keep u cert joined root present).map Gap.ends=requested.zip requested.tail := by
  have visits : (NativeCertificateGaps.tour u cert joined root present (fun _ => true)).visits=
      (cert.tour joined root present).visits.filter (fun x => decide (x∈u.tree.leaves)) := by
    rw [NativeCertificateGaps.selected u cert joined unique root present]
    exact List.filter_true _
  unfold group
  rw [ends,visits,NativeCertificateCopyRoster.select,NativeCertificateCopyRoster.restrict]

theorem local_budget (origin : A→Fin n) (xs : List A) (keep : A→Bool) (u : Node t) (cert : Certificate G points t)
    (joined : t.Joined) (root : Fin n) (present : root∈t.leaves) :
    ((group origin xs keep u cert joined root present).map (fun edge => edge.leg.cost)).sum≤2*(u.certificate cert).mass :=
  (cost origin (xs.filter keep) _).trans_eq (NativeCertificateGaps.tour_cost u cert joined root present _)

end UndirectedSSSP.NativeCertificateCopyGaps
