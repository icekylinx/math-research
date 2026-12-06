import NativeSchedule

/-! A concrete scalar business bank for the ordered native interpreter.
The proof checks every firing against the final offer ledger while retaining
the forcing value that was valid at that actual firing. -/
noncomputable section
namespace UndirectedSSSP.ScalarExecution
open ProxyCalendar (Fire Offer firedPrice)
open NativeSchedule (Action Plan Layout Reading lowerCut)
open NativeCuts (Cut Clock)
local instance : Clock ℝ := ProxyCalendar.realClock

inductive Chain {σ : Type*} (step : σ → Fire → σ → Prop) : Nat → σ → List Fire → σ → Prop where
  | nil (n : Nat) (s : σ) : Chain step n s [] s
  | cons {n : Nat} {s t u : σ} {f : Fire} {tail : List Fire} (serial : f.serial=n)
      (event : step s f t) (later : Chain step (n+1) t tail u) : Chain step n s (f::tail) u

theorem Chain.append {σ : Type*} {step : σ → Fire → σ → Prop} {s t u : σ} {n : Nat} {xs ys : List Fire}
    (early : Chain step n s xs t) (later : Chain step (n+xs.length) t ys u) :
    Chain step n s (xs++ys) u := by
  induction early with
  | nil => simpa using later
  | @cons n s m t f tail serial event rest ih =>
    apply Chain.cons serial event
    apply ih
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using later

def SoundAction {σ : Type*} (step : σ → Fire → σ → Prop) (a : Action σ) : Prop :=
  ∀ s f, a.pending s = some f → ∀ n,
    let y := {f with serial := n}
    step s y (a.business y s)

def Licensed {σ : Type*} (step : σ → Fire → σ → Prop) :
    {g : MarkTree.Tree ℝ} → {lo : ℝ} → {hi : Cut ℝ} → Plan σ g lo hi → Prop
  | _, _, _, .skip _ => True
  | _, _, _, .leaf _ _ act => SoundAction step act
  | _, _, _, .choose _ k => ∀ s, Licensed step (k s)
  | _, _, _, .cell _ a b => Licensed step a ∧ Licensed step b
  | _, _, _, .within _ a _ => Licensed step a
  | _, _, _, .next a _ b => Licensed step a ∧ Licensed step b

theorem executed {σ : Type*} (step : σ → Fire → σ → Prop)
    {g : MarkTree.Tree ℝ} {lo : ℝ} {hi : Cut ℝ} (p : Plan σ g lo hi)
    (valid : Licensed step p) (n : Nat) (state : σ) :
    Chain step n state ((NativeSchedule.run p n state).2.map Reading.event) (NativeSchedule.run p n state).1 := by
  classical
  induction p generalizing n state with
  | skip _ => exact .nil _ _
  | choose _ k ih => exact ih state (valid state) n state
  | @leaf m lo hi bounds act =>
    cases found : act.pending state with
    | none => simpa [NativeSchedule.run,found] using Chain.nil (step := step) n state
    | some f =>
      by_cases selected : NativeSchedule.Contains lo hi f.key
      · let y := {f with serial:=n}
        have done : Chain step n state [y] (act.business y state) :=
          .cons rfl (valid state f found n) (.nil _ _)
        simpa [NativeSchedule.run,found,selected,y] using done
      · simpa [NativeSchedule.run,found,selected] using Chain.nil (step := step) n state
  | cell j left right il ir =>
    let old := NativeSchedule.run left n state
    have a := il valid.1 n state
    have b := ir valid.2 (n+old.2.length) old.1
    have b' : Chain step (n+(old.2.map Reading.event).length) old.1
        ((NativeSchedule.run right (n+old.2.length) old.1).2.map Reading.event)
        (NativeSchedule.run right (n+old.2.length) old.1).1 := by simpa using b
    simpa [NativeSchedule.run,old,Function.comp_def,NativeSchedule.fromLeft,NativeSchedule.fromRight] using Chain.append a b'
  | within _ _ _ ih => exact ih valid n state
  | next first sep later il ir =>
    let old := NativeSchedule.run first n state
    have a := il valid.1 n state
    have b := ir valid.2 (n+old.2.length) old.1
    have b' : Chain step (n+(old.2.map Reading.event).length) old.1
        ((NativeSchedule.run later (n+old.2.length) old.1).2.map Reading.event)
        (NativeSchedule.run later (n+old.2.length) old.1).1 := by simpa using b
    simpa [NativeSchedule.run,old] using Chain.append a b'

def GoodLayout {σ : Type*} (step : σ → Fire → σ → Prop) :
    {g : MarkTree.Tree ℝ} → Layout σ g → Prop
  | _, .leaf _ work => SoundAction step work
  | _, .node _ _ _ left right => GoodLayout step left ∧ GoodLayout step right

theorem grid_licensed {σ : Type*} {g : MarkTree.Tree ℝ} (step : σ → Fire → σ → Prop)
    (origin w : ℝ) (hi cap : Cut ℝ) (build : ∀ (index : Nat) (lo : ℝ),
      let j := NativeSchedule.clipped origin w index lo hi cap
      (lowerCut j.lower).Included j.rightCut → Plan σ g j.lower j.rightCut)
    (sub : ∀ i lo ok, Licensed step (build i lo ok)) (n i : Nat) (lo : ℝ) (ok : (lowerCut lo).Included hi) :
    Licensed step (NativeSchedule.scanGrid origin w hi cap build n i lo ok) := by
  classical
  induction n generalizing i lo with
  | zero => trivial
  | succ n ih =>
    rw [NativeSchedule.scanGrid]
    split
    · split
      · exact ⟨sub _ _ _,ih _ _ _⟩
      · exact sub _ _ _
    · exact ih _ _ _

theorem compiled {σ : Type*} {g : MarkTree.Tree ℝ} (step : σ → Fire → σ → Prop) (p : Layout σ g)
    (good : GoodLayout step p) (lo : ℝ) (hi : Cut ℝ) (ok : (lowerCut lo).Included hi) :
    Licensed step (NativeSchedule.compile p lo hi ok) := by
  induction p generalizing lo hi with
  | leaf m work => exact good
  | node w pos window left right il ir =>
    intro s
    cases h : window s with
    | none => simp [NativeSchedule.compile,h,Licensed]
    | some frame =>
      simp only [NativeSchedule.compile,h]
      apply grid_licensed
      intro i a current
      exact ⟨il good.1 _ _ current,ir good.2 _ _ current⟩

structure State (B : Type*) where
  body : B
  offers : List Offer
  history : List (Fire × ℝ)

/-- An ordinary business row supplies a finite scalar to its registered
receiver. The current native cursor supplies that receiver's frontier. -/
structure Proposal where
  target : Fire
  scalar : ℝ
  frontier : Cut ℝ

def Proposal.written (c : Fire) (q : Proposal) : Offer :=
  ProxyCalendar.emit c q.target q.scalar (fun _ => q.frontier)

def current (id : Nat) (forcing : ℝ) : List Offer → ℝ
  | [] => forcing
  | o::later => if o.destination=id then min o.scalar (current id forcing later)
                else current id forcing later

def finished {B : Type*} (s : State B) (id : Nat) : Bool :=
  s.history.any fun h => h.1.address == id

/-- The gate knows its force in the current opened hierarchy state.
The history retains this exact force when its live window is exhausted. -/
structure Gate (B : Type*) where
  template : Fire
  force : B → ℝ
  perform : Fire → B → B × List Proposal

def Gate.act {B : Type*} (g : Gate B) : Action (State B) where
  pending := fun s =>
    if finished s g.template.address then none
    else some {g.template with key := current g.template.address (g.force s.body) s.offers}
  business := fun f s =>
    let result := g.perform f s.body
    ⟨result.1,result.2.map (Proposal.written f) ++ s.offers,(f,g.force s.body)::s.history⟩

def Transition {B : Type*} (s : State B) (c : Fire) (t : State B) : Prop :=
  ∃ force added, c.key = current c.address force s.offers ∧
    (∀ o ∈ added, o.sentAt=c.serial) ∧ (∀ o ∈ added, o.sourceRoot=c.root) ∧
    t.offers=added++s.offers ∧ t.history=(c,force)::s.history

theorem gate_logic {B : Type*} (g : Gate B) : SoundAction Transition g.act := by
  intro s f selected n
  by_cases old : finished s g.template.address
  · simp [Gate.act,old] at selected
  · simp only [Gate.act,old,Bool.false_eq_true,if_false,Option.some.injEq] at selected
    subst f
    let c := {g.template with serial:=n,key:=current g.template.address (g.force s.body) s.offers}
    let added := (g.perform c s.body).2.map (Proposal.written c)
    refine ⟨g.force s.body,added,rfl,?_,?_,rfl,rfl⟩
    all_goals
      intro o ho
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp ho
      rfl

structure Invariant {B : Type*} (n : Nat) (s : State B) : Prop where
  written : ∀ o ∈ s.offers, o.sentAt < n
  earlier : ∀ v ∈ s.history, v.1.serial < n
  price : ∀ v ∈ s.history, v.1.key = firedPrice v.1 v.2 s.offers

theorem zero {B : Type*} (body : B) (n : Nat) : Invariant n (⟨body,[],[]⟩ : State B) := by
  constructor <;> simp

theorem current_agrees (y : Fire) (force : ℝ) (rows : List Offer)
    (past : ∀ o ∈ rows, o.sentAt < y.serial) : current y.address force rows = firedPrice y force rows := by
  induction rows with
  | nil => rfl
  | cons o rest ih =>
    have before := past o (List.mem_cons_self ..)
    have tail := ih (fun a ha => past a (List.mem_cons_of_mem _ ha))
    simp [current,firedPrice,ProxyCalendar.ongoing,before,tail]

theorem no_retroactive (y : Fire) (force : ℝ) (later old : List Offer)
    (newer : ∀ o ∈ later, y.serial ≤ o.sentAt) :
    firedPrice y force (later++old) = firedPrice y force old := by
  induction later with
  | nil => rfl
  | cons o rest ih =>
    have beyond := newer o (List.mem_cons_self ..)
    have impossible := not_lt_of_ge beyond
    simpa [firedPrice,ProxyCalendar.ongoing,impossible] using ih (fun a ha => newer a (List.mem_cons_of_mem _ ha))

theorem event_valid {B : Type*} {s t : State B} {n : Nat} {c : Fire}
    (inv : Invariant n s) (serial : c.serial=n) (step : Transition s c t) :
    Invariant (n+1) t := by
  obtain ⟨force,added,selected,stamp,_,offers,history⟩ := step
  constructor
  · intro o ho
    rw [offers] at ho
    rcases List.mem_append.mp ho with fresh | old
    · have h := stamp o fresh
      omega
    · exact Nat.lt_succ_of_lt (inv.written o old)
  · intro v hv
    rw [history] at hv
    rcases List.mem_cons.mp hv with rfl | old
    · simp [serial]
    · exact Nat.lt_succ_of_lt (inv.earlier v old)
  · intro v hv
    rw [history] at hv
    rw [offers]
    rcases List.mem_cons.mp hv with rfl | old
    · rw [no_retroactive _ _ _ _ (fun _ h => le_of_eq (stamp _ h).symm)]
      exact selected.trans (current_agrees c force _ (serial ▸ inv.written))
    · have h := inv.earlier v old
      rw [no_retroactive _ _ _ _ (fun o ho => by have := stamp o ho; omega)]
      exact inv.price v old

theorem Chain.close {B : Type*} {s t : State B} {n : Nat} {xs : List Fire}
    (trace : Chain Transition n s xs t) (valid : Invariant n s) :
    Invariant (n+xs.length) t ∧ (∀ y ∈ s.history, y ∈ t.history) ∧
    ∀ y ∈ xs, ∃ force, (y,force) ∈ t.history := by
  induction trace with
  | nil => exact ⟨by simpa using valid,fun _ h => h,fun _ h => by simp at h⟩
  | @cons n s m t first rest stamp step next ih =>
    obtain ⟨final,keep,known⟩ := ih (event_valid valid stamp step)
    obtain ⟨force,_,_,_,_,_,archive⟩ := step
    refine ⟨by simpa [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using final,?_,?_⟩
    · intro y member
      apply keep
      rw [archive]
      exact List.mem_cons_of_mem _ member
    · intro y member
      rcases List.mem_cons.mp member with rfl | later
      · refine ⟨force,keep _ ?_⟩
        rw [archive]
        exact List.mem_cons_self ..
      · exact known y later

/-- The true terminal force is recovered from the business history, not the
current live window. Full equality suffices even for a static leaf looked up
long after its hierarchy root has finished. -/
def remembered {B : Type*} (s : State B) (f : Fire) : ℝ := by
  classical
  exact ((s.history.find? (fun p => decide (p.1=f))).map Prod.snd).getD 0

theorem remembered_actual {B : Type*} {s : State B} {n : Nat} (valid : Invariant n s) (f : Fire)
    (seen : ∃ u, (f,u) ∈ s.history) : f.key = firedPrice f (remembered s f) s.offers := by
  classical
  obtain ⟨force,mem⟩ := seen
  unfold remembered
  cases found : s.history.find? (fun p => decide (p.1=f)) with
  | none =>
    exact False.elim ((List.find?_eq_none.mp found) (f,force) mem (by simp))
  | some p =>
    have record := List.mem_of_find?_eq_some found
    have same : p.1 = f := by
      simpa only [decide_eq_true_eq] using (List.find?_some (p := fun v : Fire × ℝ => decide (v.1=f)) found)
    simpa [same] using valid.price p record

/-- Static registered gate table with state-dependent grid activation and
the program's literal scalar business routine at each leaf. -/
inductive Table (B : Type*) : MarkTree.Tree ℝ → Type _ where
  | leaf (mark : Bool) (gate : Gate B) : Table B (.vertex mark)
  | node {l r : MarkTree.Tree ℝ} (w : ℝ) (positive : 0 < w)
      (window : State B → Option NativeSchedule.Window) (left : Table B l) (right : Table B r) :
      Table B (.join l w r)

def Table.layout {B : Type*} : {g : MarkTree.Tree ℝ} → Table B g → Layout (State B) g
  | _, .leaf m gate => .leaf m gate.act
  | _, .node w pos window left right => .node w pos window left.layout right.layout

theorem Table.certified {B : Type*} {g : MarkTree.Tree ℝ} (t : Table B g) :
    GoodLayout Transition t.layout := by
  induction t with
  | leaf _ gate => exact gate_logic gate
  | node _ _ _ _ _ i j => exact ⟨i,j⟩

/-- The exact scalar minimum, including forcing, is a theorem about every
actual firing of the generated native program. No forcing or receipt history
is supplied for its output events. -/
theorem table_run {B : Type*} {g : MarkTree.Tree ℝ} (t : Table B g)
    (lo : ℝ) (hi : Cut ℝ) (bounds : (lowerCut lo).Included hi) (n : Nat)
    (state : State B) (initial : Invariant n state) :
    let result := NativeSchedule.execute t.layout lo hi bounds n state
    Invariant (n+result.2.length) result.1 ∧
      NativeSchedule.Serial n (result.2.map Reading.event) ∧
      (∀ i : MarkTree.Site g, NativeCuts.Occurrences (lowerCut lo) hi (result.2.map fun r => r.cut i)) ∧
      (∀ r ∈ result.2, NativeSchedule.Positioned lo hi r) ∧
      ∀ f ∈ result.2.map Reading.event, f.key = firedPrice f (remembered result.1 f) result.1.offers := by
  let p := NativeSchedule.compile t.layout lo hi bounds
  have trace := executed Transition p (compiled Transition t.layout t.certified lo hi bounds) n state
  have archive := trace.close initial
  have native := NativeSchedule.execute_spec t.layout lo hi bounds n state
  refine ⟨by simpa [NativeSchedule.execute,p] using archive.1,native.1,native.2.1,native.2.2,?_⟩
  intro f ever
  exact remembered_actual archive.1 f (archive.2.2 f ever)

def Table.Uniform {B : Type*} (id : Nat) : {g : MarkTree.Tree ℝ} → Table B g → Prop
  | _, .leaf _ gate => gate.template.root = id
  | _, .node _ _ _ a b => a.Uniform id ∧ b.Uniform id

theorem uniform_layout {B : Type*} {g : MarkTree.Tree ℝ} (table : Table B g) (id : Nat)
    (root : table.Uniform id) : GoodLayout (fun (_ : State B) c _ => c.root=id) table.layout := by
  induction table with
  | leaf m gate =>
    intro s f selected k
    by_cases old : finished s gate.template.address
    · simp [Gate.act,old] at selected
    · simp only [Gate.act,old,Bool.false_eq_true,if_false,Option.some.injEq] at selected
      subst f
      exact root
  | node _ _ _ _ _ il ir => exact ⟨il root.1,ir root.2⟩

theorem Chain.events {α : Type*} {P : Fire → Prop} {s t : α} {n : Nat} {xs : List Fire}
    (trace : Chain (fun _ c _ => P c) n s xs t) : ∀ y ∈ xs, P y := by
  induction trace with
  | nil => simp
  | cons _ event _ ih =>
    intro y hy
    rcases List.mem_cons.mp hy with rfl | later
    · exact event
    · exact ih _ later

def addressCut {g : MarkTree.Tree ℝ} (log : List (Reading g)) (fallback : Cut ℝ)
    (receiver observer : Fire) : Cut ℝ :=
  ((NativeSchedule.readingAt log receiver).map
    (fun target => NativeSchedule.cutAt log fallback target.address observer)).getD fallback

theorem address_order {σ : Type*} {g : MarkTree.Tree ℝ} {lo : ℝ} {hi : Cut ℝ}
    (p : Plan σ g lo hi) (n : Nat) (s : σ) (c h y : Fire)
    (hc : c ∈ (NativeSchedule.run p n s).2.map Reading.event)
    (hh : h ∈ (NativeSchedule.run p n s).2.map Reading.event)
    (hy : y ∈ (NativeSchedule.run p n s).2.map Reading.event) (seq : c.serial ≤ h.serial) :
    (addressCut (NativeSchedule.run p n s).2 (lowerCut lo) y c).Included
    (addressCut (NativeSchedule.run p n s).2 (lowerCut lo) y h) := by
  let log := (NativeSchedule.run p n s).2
  have sorted := (NativeSchedule.serials p n s).sorted
  obtain ⟨yr,yHere,rfl⟩ := List.mem_map.mp hy
  have located := NativeSchedule.readingAt_this log yr sorted yHere
  have obs := (NativeSchedule.occurrences p yr.address n s).chronological
  have ordered : (log.map Reading.event).Pairwise (fun a b =>
      (NativeSchedule.cutAt log (lowerCut lo) yr.address a).Included
       (NativeSchedule.cutAt log (lowerCut lo) yr.address b)) := by
    apply List.pairwise_map.mp
    rw [NativeSchedule.cuts_of_log _ _ _ sorted]
    exact obs
  have same := ProxyCalendar.time_relation (log.map Reading.event) sorted ordered
    (fun _ => Cut.inc_refl _) hc hh seq
  simpa [addressCut,log] using (show
    (addressCut log (lowerCut lo) yr.event c).Included (addressCut log (lowerCut lo) yr.event h) by
      simpa [addressCut,located] using same)

theorem same_root {B : Type*} {g : MarkTree.Tree ℝ} (table : Table B g) (root : Nat)
    (uniform : table.Uniform root) (lo : ℝ) (hi : Cut ℝ) (bounds : (lowerCut lo).Included hi)
    (n : Nat) (state : State B) :
    ∀ f ∈ (NativeSchedule.execute table.layout lo hi bounds n state).2.map Reading.event, f.root=root := by
  let rule : State B → Fire → State B → Prop := fun _ f _ => f.root=root
  exact (executed rule _ (compiled rule table.layout (uniform_layout table root uniform) lo hi bounds)
    n state).events

/-- The complete single-root ledger interface, built from static gate
tables and an initialized business state. Its native cuts, forcing values,
event serials and accepted scalar minima all come from the actual run. -/
def rootLedger {B : Type*} {g : MarkTree.Tree ℝ} (table : Table B g) (root : Nat)
    (uniform : table.Uniform root) (lo : ℝ) (hi : Cut ℝ) (bounds : (lowerCut lo).Included hi)
    (n : Nat) (state : State B) (initial : Invariant n state) : ProxyCalendar.Ledger := by
  let p := NativeSchedule.compile table.layout lo hi bounds
  let result := NativeSchedule.run p n state
  have valid := table_run table lo hi bounds n state initial
  have fixed := same_root table root uniform lo hi bounds n state
  exact ⟨result.2.map Reading.event,valid.2.1.sorted,result.1.offers,remembered result.1,
    addressCut result.2 (lowerCut lo),valid.2.2.2.2,
    fun c hc y hy lt => by rw [fixed c hc,fixed y hy] at lt; omega,
    fun c hc h hh y hy seq _ _ _ => address_order p n state c h y hc hh hy seq⟩

theorem Chain.provenance {B : Type*} {s t : State B} {n : Nat} {xs : List Fire}
    (trace : Chain Transition n s xs t) :
    (∀ o ∈ s.offers, o ∈ t.offers) ∧
    (∀ o ∈ t.offers, o ∈ s.offers ∨ ∃ x ∈ xs, o.sourceRoot=x.root) := by
  induction trace with
  | nil => exact ⟨fun _ h => h,fun _ h => .inl h⟩
  | @cons n s m t first rest stamp step next ih =>
    obtain ⟨_,added,_,_,root,archive,_⟩ := step
    constructor
    · intro o ho
      exact ih.1 _ (archive ▸ List.mem_append_right added ho)
    · intro o ho
      rcases ih.2 _ ho with current | ⟨later,member,source⟩
      · rw [archive] at current
        rcases List.mem_append.mp current with now | old
        · exact .inr ⟨first,List.mem_cons_self ..,root _ now⟩
        · exact .inl old
      · exact .inr ⟨later,List.mem_cons_of_mem _ member,source⟩

end UndirectedSSSP.ScalarExecution
