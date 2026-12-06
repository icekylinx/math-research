import NativeSoftDemand

/-! The demanded raw tickets select finite original-body prefixes.
Loading their shared raw program requires only the predecessor
inequalities for those selected prefixes. -/

noncomputable section

namespace UndirectedSSSP.NativeRawSelection

open scoped NNReal
open NativeRoles (Address Role)
open NativeSelectedPaths (Context graph initial)
open NativeExteriorWriters (Writer)
open NativeSoftDemand (Owners Metric RawLayout)
open NativeShortestDependencies (Crossing)
open NativeBodyPaths (BodySite BodyWalk IsReceipt IsTerminalClone Leg Seed)
open NativeSelectedLegs (RawLeg)
open RawRetirement (Protected)
open OriginalOutput (OriginalWalk IsDistance)
open ProxyCalendar.ObservedForest (Nonnegative barrier)

variable {n m k : Nat} {s : Fin n} {es : OriginalMarks.Original n m}
variable {p : OriginalMarks.Prepared es s k} {g : HardeningPipeline.Geometry es p}
variable {dist : Fin n → ℝ≥0} {j : Fin g.bodyCount} {v : Fin n}

private theorem entered (cross : Crossing g dist j v) : OriginalWalk (graph es) s cross.head (dist cross.head) :=
  cross.first ▸ cross.pathToTail.snoc cross.edge trivial

private theorem lift {a b : Fin n} {w : ℝ≥0} (owners : Owners g)
    (route : OriginalOutput.Walk (graph es) (fun x _ y => g.owner.get x = some j ∧ g.owner.get y = some j) a b w) :
    BodyWalk g j a b w := by
  have site (x : Fin n) (owner : g.owner.get x = some j) : BodySite g j x := by
    constructor
    · rw [NativeRoles.table_read]
      apply Bool.eq_false_of_not_eq_true
      intro hard
      have empty := (owners x).mpr hard
      rw [owner] at empty
      contradiction
    · rw [NativeRoles.table_read]
      exact owner
  induction route with
  | nil => exact .nil
  | snoc _ last membership ih => exact .snoc ih last ⟨site _ membership.1,site _ membership.2⟩

/-- A strictly positive chosen prefix ends at its own passive receipt
or its separately requested terminal clone. A zero-edge prefix uses I. -/
structure Checkpoint (cross : Crossing g dist j v) (ticket : Address n) : Prop where
  receiver : IsReceipt ticket.role
  prefixRoute : ∃ w, BodyWalk g j cross.head ticket.site w ∧ 0 < w ∧ dist cross.head + w = dist ticket.site

theorem checkpoint_of_split (metric : Metric (s := s) (es := es) dist)
    (cross : Crossing g dist j v) {x : Fin n} {role : Role} (receiver : IsReceipt role)
    {a b : ℝ≥0} (begun : BodyWalk g j cross.head x a) (rest : BodyWalk g j x v b)
    (positive : 0 < a) (length : a + b = cross.rest) : Checkpoint cross ⟨x,role⟩ := by
  have exactEnd : IsDistance (graph es) s v ((dist cross.head + a) + b) := by
    rw [add_assoc,length,cross.length]
    exact metric v
  have fromSource := (entered cross).append begun.forget
  have best := BodyAssembly.shortest_prefix fromSource rest.forget exactEnd
  exact ⟨receiver,⟨a,begun,positive,le_antisymm (best.2 _ (metric x).1) ((metric x).2 _ fromSource)⟩⟩

theorem terminal_checkpoint (owners : Owners g) (cross : Crossing g dist j v) {clone : Role}
    (terminal : IsTerminalClone clone) (positive : 0 < cross.rest) : Checkpoint cross ⟨v,clone⟩ :=
  ⟨.inr terminal,⟨cross.rest,lift owners cross.suffix,positive,cross.length⟩⟩

theorem Checkpoint.protected (cross : Crossing g dist j v) (metric : Metric (s := s) (es := es) dist)
    {ticket : Address n} (atTicket : Checkpoint cross ticket) :
    Protected (Seed cross.head) (Leg g j) ticket := by
  obtain ⟨q,role⟩ := ticket
  obtain ⟨mode,w,path,positive,value⟩ := atTicket
  have best : IsDistance (graph es) s q (dist cross.head + w) := value.symm ▸ metric q
  rcases mode with standard | terminal
  · change role = .receipt at standard
    subst role
    cases path with
    | nil => exact False.elim ((lt_irrefl _) positive)
    | @snoc previous _ a b id before edge inside =>
      have last : OriginalWalk (graph es) previous q b := by
        simpa only [zero_add] using (show OriginalWalk (graph es) previous q (0+b) from .snoc .nil edge trivial)
      have endBest : IsDistance (graph es) s q ((dist cross.head+a)+b) := by rwa [add_assoc]
      have beforeBest := BodyAssembly.shortest_prefix ((entered cross).append before.forget) last endBest
      obtain ⟨donor,allowed,earlier⟩ := NativeBodyPaths.interior_prefix (entered cross) before beforeBest
      exact .step earlier ⟨inside.1,inside.2,allowed,.inl rfl,⟨id,edge⟩,_,beforeBest,endBest⟩
  · exact NativeBodyPaths.terminal_prefix (entered cross) path positive best terminal

private theorem extend {T : Type*} {seed : T → Prop} {left right : List (RawLeg T)} {t : T}
    (selected : Protected seed (fun x w y => (x,w,y) ∈ left) t)
    (contains : ∀ r ∈ left, r ∈ right) : Protected seed (fun x w y => (x,w,y) ∈ right) t := by
  induction selected with
  | entry start => exact .entry start
  | step _ edge ih => exact .step ih (contains _ edge)

/-- A common finite program contains the selected original dependencies
for every ready and terminal ticket needed by a finite episode. -/
theorem finite_selection (cross : Crossing g dist j v) (metric : Metric (s := s) (es := es) dist)
    (targets : List (Address n)) (onPath : ∀ t ∈ targets, Checkpoint cross t) :
    ∃ rows : List (RawLeg (Address n)),
      (∀ x w y, (x,w,y) ∈ rows → Leg g j x w y) ∧
      ∀ t ∈ targets, Protected (Seed cross.head) (fun x w y => (x,w,y) ∈ rows) t := by
  induction targets with
  | nil =>
    exact ⟨[],fun _ _ _ impossible => (List.not_mem_nil impossible).elim,fun _ impossible => (List.not_mem_nil impossible).elim⟩
  | cons ticket rest ih =>
    obtain ⟨earlier,valid,provided⟩ := ih (fun t found => onPath t (List.mem_cons_of_mem _ found))
    obtain ⟨path,registered,chosen⟩ := NativeSelectedLegs.finite_path
      ((onPath ticket List.mem_cons_self).protected cross metric)
    refine ⟨path ++ earlier,?_,?_⟩
    · intro x w y occurs
      cases List.mem_append.mp occurs with
      | inl first => exact registered x w y first
      | inr old => exact valid x w y old
    · intro t occurs
      rcases List.mem_cons.mp occurs with rfl | older
      · exact extend chosen (fun _ found => List.mem_append_left _ found)
      · exact extend (provided t older) (fun _ found => List.mem_append_right _ found)

/-- This list is read only by the proof, after the chronological
layout and all original edge registrations have been built. -/
def selected (cross : Crossing g dist j v) (metric : Metric (s := s) (es := es) dist)
    (targets : List (Address n)) (onPath : ∀ t ∈ targets, Checkpoint cross t) : List (RawLeg (Address n)) :=
  Classical.choose (finite_selection cross metric targets onPath)

theorem selected_valid (cross : Crossing g dist j v) (metric : Metric (s := s) (es := es) dist)
    (targets : List (Address n)) (onPath : ∀ t ∈ targets, Checkpoint cross t) :
    ∀ x w y, (x,w,y) ∈ selected cross metric targets onPath → Leg g j x w y :=
  (Classical.choose_spec (finite_selection cross metric targets onPath)).1

/-- Turn the chosen numbered shortest prefixes into an actual
restricted program. Only the selected predecessor rows need a
placement inequality. Neither exact nor populated receipt is assumed. -/
def layout (C : Context g) (cross : Crossing g dist j v) (metric : Metric (s := s) (es := es) dist)
    (writer : Writer C cross.tail (dist cross.tail))
    (targets : List (Address n)) (onPath : ∀ t ∈ targets, Checkpoint cross t)
    (release : NativeEntryRelease.EntryPlacement C writer.seen cross.head (dist cross.head))
    (nonnegative : ∀ job ∈ C.jobs, Nonnegative job.tree)
    (barriers : ∀ job ∈ C.jobs, ∀ x w y, (x,w,y) ∈ selected cross metric targets onPath →
      let loc := job.location
      loc.ports.ticketRoot x < loc.ports.ticketRoot y ∨
        (loc.ports.ticketRoot x = loc.ports.ticketRoot y ∧
          loc.ports.adjust x (dist x.site) + barrier (loc.address (loc.ports.ticket x))
            (loc.address (loc.ports.ticket y)) ≤ loc.ports.adjust y (dist y.site))) :
    RawLayout C cross writer :=
  ⟨selected cross metric targets onPath,selected_valid cross metric targets onPath,release,nonnegative,barriers⟩

theorem layout_protected (C : Context g) (cross : Crossing g dist j v) (metric : Metric (s := s) (es := es) dist)
    (owners : Owners g) (writer : Writer C cross.tail (dist cross.tail))
    (targets : List (Address n)) (onPath : ∀ t ∈ targets, Checkpoint cross t)
    (release nonnegative barriers) {ticket : Address n} (requested : ticket ∈ targets) :
    let result := layout C cross metric writer targets onPath release nonnegative barriers
    Protected (result.program metric owners).seed (result.program metric owners).leg ticket :=
  (Classical.choose_spec (finite_selection cross metric targets onPath)).2 ticket requested

end UndirectedSSSP.NativeRawSelection
