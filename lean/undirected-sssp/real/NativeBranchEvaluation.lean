import NativeBranchDispatch

/-! Evaluate the dyadic rows in integer topological order. The reference
release reads pending labels and wakes only nonempty atoms. Readiness
and progress are phrased independently of that read, so the registered
receipt bank and persistent local visitors can refine the same step. -/
noncomputable section
namespace UndirectedSSSP.NativeBranchEvaluation
open scoped NNReal
open NativeSmallBranchInput (Input Result)
open NativeBranchDispatch (atom enabled rows distance)
open NativeBranchCalendarGeometry (ofInput)
open ThresholdCalendar (State)
set_option quotPrecheck false
variable {n m h : Nat} (P : Input n m h)
local notation "G" => ofInput P
local notation "agenda" => NativeBranchAgenda.rows G
local notation "Event" => Fin (agenda).length
local notation "rank" => (NativeBranchSchedule.schedule G).2.owner.get
local notation "w" => NativeBranchSchedule.time G
local notation "dist" => distance P
local notation "adj" => (rows P).get
local notation "seed" => NativeSmallBranchMetrics.length P

def order := (NativeIntegerBuckets.order rank (List.finRange (agenda).length)).reverse

theorem covers (e : Event) : e∈order P := by
  rw [order,List.mem_reverse,(NativeIntegerBuckets.perm _ _).mem_iff]
  exact FiniteMetric.member_range e

theorem descending : (order P).Pairwise (fun a b => rank b≤rank a) :=
  List.pairwise_reverse.mpr (NativeIntegerBuckets.sorted _ _)

def cut (e : Event) : ℝ≥0 := w e/32

def ready (e : Event) (s : State (Fin n) ℝ≥0) :=
  s.pending.filter (fun x => decide (enabled P e (atom P x) ∧ s.label x≤cut P e))

theorem released (e : Event) (s : State (Fin n) ℝ≥0) :
    SparseActivation.Released s (atom P) (enabled P e) (cut P e) (ready P e s) := by
  intro x
  simp only [ready,List.mem_filter,decide_eq_true_eq]

def step (s : State (Fin n) ℝ≥0) (e : Event) :=
  SparseActivation.slot adj (atom P) (cut P e) (ready P e s) s

def Progress (rest : List Event) (s : State (Fin n) ℝ≥0) :=
  ∀ x e,NativeBranchServiceOrder.Serves G x (dist x) e → e∉rest → x∉s.pending

theorem needed {e : Event} {rest : List Event} {s : State (Fin n) ℝ≥0}
    (earlier : ∀a∈rest,rank a≤rank e) (before : Progress P (e::rest) s) :
    SparseActivation.Needed adj (atom P) dist s (enabled P e) (cut P e) := by
  intro a on u v price row tight atV cross
  obtain ⟨atHead,eligible⟩ := atV
  have due : 32*dist v≤w e := by
    have fit : dist v≤cut P e := of_decide_eq_true eligible
    simpa only [mul_comm] using (le_div_iff₀ (by norm_num : (0:ℝ≥0)<32)).mp fit
  obtain ⟨f,served,prior⟩ := NativeBranchDispatch.prior P row (fun eq => cross (eq.trans atHead)) tight (atHead.symm ▸ on) due
  apply before u f served
  intro found
  rcases List.mem_cons.mp found with eq|later
  · exact (eq ▸ prior).false
  · exact prior.not_ge (earlier f later)

theorem advance {s s' : State (Fin n) ℝ≥0} {e : Event} {rest : List Event} (before : Progress P (e::rest) s)
    (remains : s'.pending⊆s.pending) (done : ∀ x,enabled P e (atom P x) → dist x≤cut P e → x∉s'.pending) :
    Progress P rest s' := by
  intro x a served visited
  by_cases now : a=e
  · subst a
    have due := served.due
    apply done x (NativeBranchDispatch.enabled_at P served)
    exact (le_div_iff₀ (by norm_num : (0:ℝ≥0)<32)).mpr (by rwa [mul_comm])
  · exact fun openX => before x a served (fun mem => (List.mem_cons.mp mem).elim now visited) (remains openX)

def start : State (Fin n) ℝ≥0 := ⟨List.finRange n,seed⟩

def run := (order P).foldl (step P) (start P)

theorem finished :
    MultiBox.CorrectState adj seed dist (run P) ∧ ∀ x,x∉(run P).pending := by
  have sweep (events : List Event) (sorted : events.Pairwise (fun a b => rank b≤rank a)) (s : State (Fin n) ℝ≥0)
      (good : MultiBox.CorrectState adj seed dist s) (before : Progress P events s) :
      MultiBox.CorrectState adj seed dist (events.foldl (step P) s) ∧ Progress P [] (events.foldl (step P) s) := by
    induction events generalizing s with
    | nil => exact ⟨good,before⟩
    | cons e rest ih =>
      obtain ⟨prior,later⟩ := List.pairwise_cons.mp sorted
      obtain ⟨ok,sub,done⟩ := SparseActivation.slot_correct (NativeBranchDispatch.metric P) s good
        (enabled P e) (cut P e) (ready P e s) (released P e s) (needed P prior before)
      exact ih later _ ok (advance P before sub done)
  have init : MultiBox.CorrectState adj seed dist (start P) :=
    ⟨fun x => .start x,fun _ => le_rfl,fun x bad => False.elim (bad (FiniteMetric.member_range x))⟩
  obtain ⟨result,all⟩ := sweep (order P) (descending P) (start P) init (fun _ e _ absent => False.elim (absent (covers P e)))
  refine ⟨result,?_⟩
  intro x
  obtain ⟨lo,hi⟩ := NativeSmallBranchMetrics.brackets P (NativeBranchDispatch.exact P x)
  obtain ⟨e,ok⟩ := NativeBranchServiceOrder.scheduled G lo hi
  exact all x e ok (by simp)

set_option maxHeartbeats 1200000 in
def result : Result P where
  labels := Vector.ofFn (run P).label
  exact := by
    intro x
    obtain ⟨ok,done⟩ := finished P
    have lower {v : Fin n} {d : ℝ≥0} (path : ThresholdCalendar.SeedPath adj seed v d) : dist v≤d := by
      induction path with
      | start => exact (NativeBranchDispatch.metric P).seedLower _
      | arrival bad => contradiction
      | step _ arc ih => exact ((NativeBranchDispatch.metric P).triangle arc).trans (add_le_add ih le_rfl)
    have eq := le_antisymm (ok.complete x (done x)).1 (lower (ok.walk x))
    have value : (Vector.ofFn (run P).label).get x=(run P).label x := Vector.getElem_ofFn x.isLt
    rw [value,eq]
    exact NativeBranchDispatch.exact P x

end UndirectedSSSP.NativeBranchEvaluation
