import NativeFinishSweeps
import NativeSCCDFS

/-! Run the dense, ordered cheap DAG discovery search with its true
entry and exit routes. Every fresh arc moves to its actual head,
sweeps its child's static tails, marks the finish there, and returns.
An inspected arc whose target was already seen moves nowhere. -/

noncomputable section
set_option maxHeartbeats 2500000
namespace UndirectedSSSP.NativeFinishProgram
open scoped NNReal
open NativeClockGaps (Leg Anchors)
open NativeCertificateTrace (Trace stationary)
open NativeFinishSweeps (Stop weave)
open NativeSCCDFS (State)
open OriginalOutput (Graph)
variable {A V I : Type*} {G : Graph V ℝ≥0 I} {points : Anchors A V} {d : Nat} {home : Fin d→A→Prop} {Q : ℝ}

structure Arc (G : Graph V ℝ≥0 I) (points : Anchors A V) (home : Fin d→A→Prop) (Q : ℝ) where
  tail : A
  target : Fin d
  head : A
  within : home target head
  leg : Leg G points tail head
  cheap : leg.cost≤Q

structure Program (G : Graph V ℝ≥0 I) (points : Anchors A V) (home : Fin d→A→Prop) (Q : ℝ) where
  rows : Fin d → List (Arc G points home Q)
  allowance : Fin d → ℝ
  sweep : ∀i x,home i x → Trace G points x x
  sites : ∀i x (h : home i x),(sweep i x h).visits=(rows i).map Arc.tail
  fee : ∀i x (h : home i x),(sweep i x h).cost≤allowance i

variable (P : Program G points home Q)

def ids : NativeSCCDFS.Rows d := Vector.ofFn (fun i => (P.rows i).map Arc.target)

theorem ids_read (i : Fin d) : (ids P).get i=(P.rows i).map Arc.target := Vector.getElem_ofFn i.isLt

def charge (x : Fin d × A) := P.allowance x.1+2*Q

structure Batch (P : Program G points home Q) (initial : State d) (todo : List (Arc G points home Q)) where
  state : State d
  actions : List (Stop G points)
  finishes : List (Fin d × A)
  sites : actions.map Stop.site=todo.map Arc.tail
  marked : actions.flatMap (fun s => s.loop.visits)=finishes.map Prod.snd
  subjects : state.finished=(finishes.map Prod.fst).reverse++initial.finished
  paid : (actions.map (fun s => s.loop.cost)).sum≤(finishes.map (charge P)).sum

private def silent (x : A) : Stop G points := ⟨x,.finish (stationary x)⟩

private def idle (s : State d) (todo : List (Arc G points home Q)) : Batch P s todo :=
  ⟨s,todo.map (fun e => silent e.tail),[],by simp [silent,List.map_map,Function.comp_def],
    by simp [silent,List.flatMap_map,Trace.visits],by simp,by simp [silent,List.map_map,Function.comp_def,Trace.cost]⟩

private def skip (s : State d) (e : Arc G points home Q) {todo : List (Arc G points home Q)} (other : Batch P s todo) :
    Batch P s (e::todo) :=
  ⟨other.state,silent e.tail::other.actions,other.finishes,by simp [silent,other.sites],
    by simpa [silent,Trace.visits] using other.marked,other.subjects,by simpa [silent,Trace.cost] using other.paid⟩

private def execute (s : State d) (e : Arc G points home Q) {todo : List (Arc G points home Q)}
    (below : Batch P (NativeSCCDFS.enter s e.target 0) (P.rows e.target))
    (rest : Batch P (NativeSCCDFS.leave below.state e.target) todo) :
    Batch P s (e::todo) := by
  let localWalk := P.sweep e.target e.head e.within
  let align : localWalk.visits=below.actions.map Stop.site := (P.sites _ _ _).trans below.sites.symm
  let stopped := weave localWalk below.actions align
  let trip := Trace.excursion e.leg (stopped.append (Trace.single e.head))
  refine ⟨rest.state,⟨e.tail,trip⟩::rest.actions,below.finishes++(e.target,e.head)::rest.finishes,?_,?_,?_,?_⟩
  · simp [rest.sites]
  · simp only [List.flatMap_cons,trip,Trace.excursion_visits,Trace.append_visits,Trace.single_visits,stopped,
      NativeFinishSweeps.weave_visits,below.marked,rest.marked,List.map_append,List.map_cons,List.append_assoc,List.singleton_append]
  · rw [rest.subjects]
    change _++e.target::below.state.finished=_
    rw [below.subjects]
    simp [NativeSCCDFS.enter,List.append_assoc]
  · have walk := P.fee e.target e.head e.within
    have first := below.paid
    have last := rest.paid
    have cheap := e.cheap
    simp only [List.map_cons,List.sum_cons,List.map_append,List.sum_append,trip,Trace.excursion_cost,Trace.append_cost,
      Trace.single_cost,add_zero,stopped,NativeFinishSweeps.weave_cost,localWalk]
    change _≤_+(P.allowance e.target+2*Q+_)
    linarith

def scan : Nat → (s : State d) → (todo : List (Arc G points home Q)) → Batch P s todo
  | 0,s,todo => idle P s todo
  | _+1,s,[] => idle P s []
  | k+1,s,e::es =>
    if s.owner.get e.target=none then
      let below := scan k (NativeSCCDFS.enter s e.target 0) (P.rows e.target)
      execute P s e below (scan k (NativeSCCDFS.leave below.state e.target) es)
    else skip P s e (scan k s es)

/-- The instrumented execution visits the same states and finishes as
the actual finite-fuel dense DFS on the supplied ordered arc lists. -/
theorem project (k : Nat) (s : State d) (todo : List (Arc G points home Q)) :
    (scan P k s todo).state=NativeSCCDFS.scan (ids P) 0 k s (todo.map Arc.target) := by
  induction k generalizing s todo with
  | zero => rfl
  | succ k ih =>
    cases todo with
    | nil => rfl
    | cons e es =>
      by_cases fresh : s.owner.get e.target=none
      · simp only [scan,ite_eq_left fresh,execute,List.map_cons,NativeSCCDFS.scan,ids_read,ih]
      · simp only [scan,ite_eq_right fresh,skip,List.map_cons,NativeSCCDFS.scan,ih]

end UndirectedSSSP.NativeFinishProgram
