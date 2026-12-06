import ForestExecution

/-! Physical original-edge business for a native callback. Dedicated direct
slots, passive ticket slots and exterior recovery slots are distinct. The
raw minimum closure runs before a first group's compatible once-only items.
Every accepted physical value is proved to be an actual original walk. -/
noncomputable section
namespace UndirectedSSSP.PhysicalBusiness
open scoped NNReal
open OriginalOutput (Graph OriginalWalk Incident)
open ProxyCalendar (Fire Kind)
open ScalarExecution (Proposal)
open NativeCuts (Cut Clock)
local instance : Clock ℝ := ProxyCalendar.realClock

variable {T V Id : Type*}

def Feasible (g : Graph V ℝ≥0 Id) (s : V) (point : T → V) (slot : T → Option ℝ≥0) : Prop :=
  ∀ i p, slot i=some p → OriginalWalk g s (point i) p

theorem writes [DecidableEq T] {g : Graph V ℝ≥0 Id} {s : V} {point : T → V}
    {slot : T → Option ℝ≥0} (old : Feasible g s point slot)
    (i : T) {p : ℝ≥0} (walk : OriginalWalk g s (point i) p) :
    Feasible g s point (RawRetirement.write slot i p) := by
  intro k z got
  by_cases equals : k=i
  · subst k
    cases stored : slot i with
    | none =>
      obtain rfl : p=z := by simpa [RawRetirement.write,RawRetirement.improved,stored] using got
      exact walk
    | some u =>
      by_cases less : u ≤ p
      · obtain rfl : u=z := by simpa [RawRetirement.write,RawRetirement.improved,less,stored] using got
        exact old i _ stored
      · obtain rfl : p=z := by simpa [RawRetirement.write,RawRetirement.improved,less,stored] using got
        exact walk
  · exact old k z (by simpa [RawRetirement.write,equals] using got)

theorem relaxes [DecidableEq T] {g : Graph V ℝ≥0 Id} {s : V} {point : T → V}
    {slot : T → Option ℝ≥0} (old : Feasible g s point slot) {x : T} {p : ℝ≥0}
    (walk : OriginalWalk g s (point x) p) (rows : List (T × ℝ≥0))
    (physical : ∀ v w, (v,w) ∈ rows → ∃ id, Incident g id (point x) w (point v)) :
    Feasible g s point (RawRetirement.relax slot p rows) := by
  induction rows generalizing slot with
  | nil => exact old
  | cons row rest ih =>
    obtain ⟨v,w⟩ := row
    obtain ⟨id,edge⟩ := physical v w (List.mem_cons_self ..)
    exact ih (writes old v (.snoc walk edge trivial))
      (fun y z hy => physical y z (List.mem_cons_of_mem _ hy))

def BankSound (g : Graph V ℝ≥0 Id) (s : V) (point : T → V) (bank : RawRetirement.Bank T ℝ≥0) :=
  Feasible g s point bank.raw ∧ Feasible g s point bank.done

theorem raw_runs [DecidableEq T] {g : Graph V ℝ≥0 Id} {s : V} {point : T → V}
    (admit : T → ℝ≥0 → Prop) [∀ i z, Decidable (admit i z)]
    (rows : T → List (T × ℝ≥0)) (sites : List T)
    (physical : ∀ x v w, (v,w) ∈ rows x → ∃ id, Incident g id (point x) w (point v))
    (n : Nat) (bank : RawRetirement.Bank T ℝ≥0) (sound : BankSound g s point bank) :
    BankSound g s point (RawRetirement.run admit rows sites n bank) := by
  induction n generalizing bank with
  | zero => exact sound
  | succ n ih =>
    rw [RawRetirement.run]
    cases chosen : RawRetirement.minimum (RawRetirement.eligible bank admit) sites with
    | none => exact sound
    | some pair =>
      obtain ⟨x,p⟩ := pair
      have spec := RawRetirement.minimum_spec (RawRetirement.eligible bank admit) sites
      rw [chosen] at spec
      have stored := (RawRetirement.eligible_some.mp spec.2.1).2.1
      have walk := sound.1 x p stored
      apply ih
      refine ⟨relaxes sound.1 walk (rows x) (physical x),?_⟩
      intro i z seen
      by_cases eq : i=x
      · subst i
        obtain rfl : p=z := by simpa [RawRetirement.retire,RawRetirement.mark] using seen
        exact walk
      · exact sound.2 i z (by simpa [RawRetirement.retire,RawRetirement.mark,eq] using seen)

structure Body (T : Type*) where
  bank : RawRetirement.Bank T ℝ≥0
  direct : T → Option ℝ≥0
  exterior : T → Option ℝ≥0
  spent : List Nat

def Sound (g : Graph V ℝ≥0 Id) (s : V) (point : T → V) (b : Body T) : Prop :=
  BankSound g s point b.bank ∧ Feasible g s point b.direct ∧ Feasible g s point b.exterior

/-- A source initialization has a physical price only at its own addressed
direct slot. Native clock scalars are maintained by the independent ledger. -/
def initial [DecidableEq T] (t : T) : Body T :=
  ⟨RawRetirement.emptyBank T ℝ≥0,RawRetirement.write (fun _ => none) t 0,fun _ => none,[]⟩

theorem initial_sound [DecidableEq T] (g : Graph V ℝ≥0 Id) (s : V) (point : T → V) (t : T)
    (atSource : point t=s) : Sound g s point (initial t) := by
  have nilSlots : Feasible g s point (fun _ => none) := fun _ _ h => by contradiction
  refine ⟨⟨nilSlots,nilSlots⟩,writes nilSlots t ?_,nilSlots⟩
  rw [atSource]
  exact .nil

inductive Order where
  | receipt | direct | exterior

def put [DecidableEq T] (b : Body T) (i : T) (order : Order) (z : ℝ≥0) : Body T :=
  match order with
  | .receipt => {b with bank := {b.bank with raw:=RawRetirement.write b.bank.raw i z}}
  | .direct => {b with direct:=RawRetirement.write b.direct i z}
  | .exterior => {b with exterior:=RawRetirement.write b.exterior i z}

theorem put_sound [DecidableEq T] {g : Graph V ℝ≥0 Id} {s : V} {point : T → V} {b : Body T}
    (sound : Sound g s point b) {i : T} (order : Order) {z : ℝ≥0}
    (walk : OriginalWalk g s (point i) z) : Sound g s point (put b i order z) := by
  cases order with
  | receipt => exact ⟨⟨writes sound.1.1 i walk,sound.1.2⟩,sound.2⟩
  | direct => exact ⟨sound.1,writes sound.2.1 i walk,sound.2.2⟩
  | exterior => exact ⟨sound.1,sound.2.1,writes sound.2.2 i walk⟩

inductive Phase where
  | hard
  | sentinel (radius envelope : ℝ)
  | early (radius beta : ℝ)
  | late (radius beta : ℝ)

def Phase.offset : Phase → ℝ
  | .hard => 0
  | .sentinel r b => r-b
  | .early r beta => r-8*beta
  | .late r beta => r+16*beta

/-- A raw action always names the original edge ID, weight and the exact
head bank. A scalar-only action cannot write any physical price. -/
inductive Row (g : Graph V ℝ≥0 Id) (point : T → V) (x : T) where
  | physical (y : T) (id : Id) (weight : ℝ≥0) (edge : Incident g id (point x) weight (point y))
      (which : Order) : Row g point x
  | scalar (y : T) (id : Id) (weight : ℝ≥0) (edge : Incident g id (point x) weight (point y))
      (target : Fire) (phase : Phase) : Row g point x
  | hostWake (target : Fire) (beta : ℝ) : Row g point x

def row [DecidableEq T] {g : Graph V ℝ≥0 Id} {point : T → V} {x : T} (z : ℝ≥0)
    (front : Fire → Cut ℝ) (r : Row g point x) (acc : Body T × List Proposal) : Body T × List Proposal :=
  match r with
  | .physical y _ w _ which => (put acc.1 y which (z+w),acc.2)
  | .scalar _ _ w _ target phase => (acc.1,⟨target,(z:ℝ)+w+phase.offset,front target⟩::acc.2)
  | .hostWake target beta => (acc.1,⟨target,(z:ℝ)+16*beta,front target⟩::acc.2)

theorem row_sound [DecidableEq T] {g : Graph V ℝ≥0 Id} {s : V} {point : T → V} {x : T}
    {z : ℝ≥0} (walk : OriginalWalk g s (point x) z) (front : Fire → Cut ℝ) (r : Row g point x)
    (acc : Body T × List Proposal) (sound : Sound g s point acc.1) :
    Sound g s point (row z front r acc).1 := by
  cases r with
  | physical y id w e which => exact put_sound sound which (.snoc walk e trivial)
  | scalar | hostWake => exact sound

theorem all_rows [DecidableEq T] {g : Graph V ℝ≥0 Id} {s : V} {point : T → V} {x : T}
    {z : ℝ≥0} (walk : OriginalWalk g s (point x) z) (front : Fire → Cut ℝ) (rs : List (Row g point x))
    (acc : Body T × List Proposal) (sound : Sound g s point acc.1) :
    Sound g s point (rs.foldl (fun a r => row z front r a) acc).1 := by
  induction rs generalizing acc with
  | nil => exact sound
  | cons r rest ih => exact ih _ (row_sound walk front r acc sound)

inductive Donor where
  | direct (address : Nat)
  | terminal (address : Nat)
  | ready (item root body container : Nat)

structure Batch (g : Graph V ℝ≥0 Id) (point : T → V) where
  ticket : T
  donor : Donor
  rows : List (Row g point ticket)

/-- A ready item tests its exact retired price, the actual first group,
the root, body and container, and its own consumed flag. All batches in
the callback read the same post-passive snapshots. -/
def source {g : Graph V ℝ≥0 Id} {point : T → V} (b : Batch g point) (c : Fire)
    (snapshot running : Body T) : Option (ℝ≥0 × List Nat) :=
  match b.donor with
  | .direct addr =>
    if c.address=addr then (snapshot.direct b.ticket).map (fun z => (z,running.spent)) else none
  | .terminal addr =>
    if c.address=addr then (snapshot.bank.done b.ticket).map (fun z => (z,running.spent)) else none
  | .ready item root body place =>
    if c.kind=.firstGroup ∧ c.root=root ∧ c.body=body ∧ c.container=place ∧ item ∉ running.spent
    then (snapshot.bank.done b.ticket).map (fun z => (z,item::running.spent)) else none

theorem source_sound {g : Graph V ℝ≥0 Id} {s : V} {point : T → V} (b : Batch g point) (c : Fire)
    (snapshot running : Body T) (sound : Sound g s point snapshot) {z : ℝ≥0} {flags : List Nat}
    (got : source b c snapshot running=some (z,flags)) : OriginalWalk g s (point b.ticket) z := by
  cases donated : b.donor with
  | direct addr =>
    by_cases atSite : c.address=addr
    · cases h : snapshot.direct b.ticket with
      | none => simp [source,donated,atSite,h] at got
      | some u =>
        have eq := (show u=z ∧ running.spent=flags by simpa [source,donated,atSite,h] using got).1
        exact eq ▸ sound.2.1 _ _ h
    · simp [source,donated,atSite] at got
  | terminal addr =>
    by_cases atSite : c.address=addr
    · cases h : snapshot.bank.done b.ticket with
      | none => simp [source,donated,atSite,h] at got
      | some u =>
        have eq := (show u=z ∧ running.spent=flags by simpa [source,donated,atSite,h] using got).1
        exact eq ▸ sound.1.2 _ _ h
    · simp [source,donated,atSite] at got
  | ready item root body place =>
    by_cases suitable : c.kind=.firstGroup ∧ c.root=root ∧ c.body=body ∧ c.container=place ∧ item ∉ running.spent
    · cases h : snapshot.bank.done b.ticket with
      | none => simp [source,donated,suitable,h] at got
      | some u =>
        have eq := (show u=z ∧ item::running.spent=flags by simpa [source,donated,suitable,h] using got).1
        exact eq ▸ sound.1.2 _ _ h
    · simp [source,donated,suitable] at got

def send [DecidableEq T] {g : Graph V ℝ≥0 Id} {point : T → V} (c : Fire) (snapshot : Body T)
    (front : Fire → Cut ℝ) (acc : Body T × List Proposal) (batch : Batch g point) : Body T × List Proposal :=
  match source batch c snapshot acc.1 with
  | none => acc
  | some (z,flags) =>
    batch.rows.foldl (fun a r => row z front r a) ({acc.1 with spent:=flags},acc.2)

theorem sends_sound [DecidableEq T] {g : Graph V ℝ≥0 Id} {s : V} {point : T → V} (c : Fire)
    (snapshot : Body T) (base : Sound g s point snapshot) (front : Fire → Cut ℝ)
    (acc : Body T × List Proposal) (sound : Sound g s point acc.1) (batches : List (Batch g point)) :
    Sound g s point (batches.foldl (send c snapshot front) acc).1 := by
  induction batches generalizing acc with
  | nil => exact sound
  | cons b rest ih =>
    apply ih
    unfold send
    cases chosen : source b c snapshot acc.1 with
    | none => exact sound
    | some pick =>
      obtain ⟨z,flags⟩ := pick
      exact all_rows (source_sound b c snapshot acc.1 base chosen) front b.rows _ sound

structure GraphRows (g : Graph V ℝ≥0 Id) (point : T → V) where
  tickets : List T
  internal : T → List (T × ℝ≥0)
  actual : ∀ x y w, (y,w) ∈ internal x → ∃ id, Incident g id (point x) w (point y)
  batches : List (Batch g point)

def GraphRows.passive [DecidableEq T] {g : Graph V ℝ≥0 Id} {point : T → V} (p : GraphRows g point)
    (admit : Fire → T → ℝ≥0 → Bool) (c : Fire) (old : Body T) : Body T :=
  let event : RawRetirement.Event T ℝ≥0 := ⟨[],admit c⟩
  let bank := RawRetirement.run (RawRetirement.InCut event) p.internal p.tickets p.tickets.length old.bank
  {old with bank:=bank}

def GraphRows.deliver [DecidableEq T] {g : Graph V ℝ≥0 Id} {point : T → V} (p : GraphRows g point)
    (c : Fire) (front : Fire → Cut ℝ) (snapshot : Body T) : Body T × List Proposal :=
  p.batches.foldl (send c snapshot front) (snapshot,[])

def GraphRows.perform [DecidableEq T] {g : Graph V ℝ≥0 Id} {point : T → V} (p : GraphRows g point)
    (admit : Fire → T → ℝ≥0 → Bool) (front : Fire → Fire → Cut ℝ) (c : Fire) (old : Body T) :
    Body T × List Proposal :=
  p.deliver c (front c) (p.passive admit c old)

theorem GraphRows.sound [DecidableEq T] {g : Graph V ℝ≥0 Id} {s : V} {point : T → V}
    (p : GraphRows g point) (admit : Fire → T → ℝ≥0 → Bool) (front : Fire → Fire → Cut ℝ)
    (c : Fire) (old : Body T) (valid : Sound g s point old) :
    Sound g s point (p.perform admit front c old).1 := by
  let event : RawRetirement.Event T ℝ≥0 := ⟨[],admit c⟩
  have pass := raw_runs (RawRetirement.InCut event) p.internal p.tickets p.actual p.tickets.length old.bank valid.1
  let snapshot := {old with bank:=RawRetirement.run (RawRetirement.InCut event) p.internal p.tickets p.tickets.length old.bank}
  have physical : Sound g s point snapshot := ⟨pass,valid.2⟩
  exact sends_sound c snapshot physical (front c) (snapshot,[]) physical p.batches

open NativeSchedule (Plan Reading lowerCut)
open MarkTree (Site)

structure Coordinates (T : Type*) (full : MarkTree.Tree ℝ) where
  root : Nat
  ticketRoot : T → Nat
  ticketAddress : T → Site full
  realAddress : Fire → Site full
  adjust : T → ℝ≥0 → ℝ

def Coordinates.admitted {full : MarkTree.Tree ℝ} (loc : Coordinates T full)
    (seen : Site full → Cut ℝ) (_ : Fire) (i : T) (p : ℝ≥0) : Bool := by
  classical
  exact decide (loc.ticketRoot i < loc.root ∨
    (loc.ticketRoot i = loc.root ∧ (seen (loc.ticketAddress i)).Admits (loc.adjust i p)))

def Coordinates.frontier {full : MarkTree.Tree ℝ} (loc : Coordinates T full)
    (seen : Site full → Cut ℝ) (_ : Fire) (y : Fire) : Cut ℝ :=
  if y.root=loc.root then seen (loc.realAddress y) else lowerCut 0

/-- A root's finite registered template. Leaf actions are compiled below
using the inherited actual cursor, so the native frontier is supplied by
the program that descends through the clipped cells. -/
inductive Program (T : Type*) : MarkTree.Tree ℝ → Type _ where
  | leaf (mark : Bool) (template : Fire) (forcing : Body T → ℝ) : Program T (.vertex mark)
  | branch {l r} (width : ℝ) (positive : 0<width)
      (openWindow : ScalarExecution.State (Body T) → Option NativeSchedule.Window)
      (left : Program T l) (right : Program T r) : Program T (.join l width r)

def leftView {l r : MarkTree.Tree ℝ} (j : NativeCuts.Slice ℝ) (child : Site l → Cut ℝ) :
    Site (.join l j.width r) → Cut ℝ
  | .left i => child i
  | .right _ => lowerCut j.lower

def rightView {l r : MarkTree.Tree ℝ} (j : NativeCuts.Slice ℝ) (child : Site r → Cut ℝ) :
    Site (.join l j.width r) → Cut ℝ
  | .left _ => j.rightCut
  | .right i => child i

def compile [DecidableEq T] {g : Graph V ℝ≥0 Id} {point : T → V} {full : MarkTree.Tree ℝ}
    (rows : GraphRows g point) (loc : Coordinates T full) : {tree : MarkTree.Tree ℝ} → Program T tree →
    ((Site tree → Cut ℝ) → (Site full → Cut ℝ)) →
    (lo : ℝ) → (hi : Cut ℝ) → (lowerCut lo).Included hi → Plan (ScalarExecution.State (Body T)) tree lo hi
  | _, .leaf m template force, lift, _, hi, bounds =>
    let cursor := lift (fun _ => hi)
    let gate : ScalarExecution.Gate (Body T) :=
      ⟨{template with root:=loc.root},force,rows.perform (loc.admitted cursor) (loc.frontier cursor)⟩
    .leaf m bounds gate.act
  | _, .branch w _ opens left right, lift, lo, hi, bounds => .choose bounds fun state =>
    match opens state with
    | none => .skip bounds
    | some window => NativeSchedule.scanGrid window.origin w hi window.cap (fun i a inside =>
        let j := NativeSchedule.clipped window.origin w i a hi window.cap
        .cell j
          (compile rows loc left (fun lookup => lift (leftView j lookup)) j.lower j.rightCut inside)
          (compile rows loc right (fun lookup => lift (rightView j lookup)) j.lower j.rightCut inside))
      window.count window.first lo bounds

def Honest (g : Graph V ℝ≥0 Id) (point : T → V) (root : Nat)
    (s : ScalarExecution.State (Body T)) (c : Fire) (t : ScalarExecution.State (Body T)) : Prop :=
  ScalarExecution.Transition s c t ∧ c.root=root ∧ ∀ src, Sound g src point s.body → Sound g src point t.body

theorem lawful [DecidableEq T] {g : Graph V ℝ≥0 Id} {point : T → V} {full : MarkTree.Tree ℝ}
    (rows : GraphRows g point) (loc : Coordinates T full) {tree : MarkTree.Tree ℝ} (program : Program T tree)
    (lift : (Site tree → Cut ℝ) → Site full → Cut ℝ) (lo : ℝ) (hi : Cut ℝ)
    (bounds : (lowerCut lo).Included hi) :
    ScalarExecution.Licensed (Honest g point loc.root) (compile rows loc program lift lo hi bounds) := by
  induction program generalizing lo hi with
  | leaf m template force =>
    let seen := lift (fun _ => hi)
    let gate : ScalarExecution.Gate (Body T) :=
      ⟨{template with root:=loc.root},force,rows.perform (loc.admitted seen) (loc.frontier seen)⟩
    intro s f selected n
    have numerical := ScalarExecution.gate_logic gate s f selected n
    refine ⟨numerical,?_,?_⟩
    · by_cases old : ScalarExecution.finished s template.address
      · simp [ScalarExecution.Gate.act,gate,old] at selected
      · have same : f = {gate.template with key:=ScalarExecution.current gate.template.address (force s.body) s.offers} := by
          simpa [ScalarExecution.Gate.act,gate,old] using selected.symm
        rw [same]
    · intro src valid
      exact rows.sound (loc.admitted seen) (loc.frontier seen) {f with serial:=n} s.body valid
  | branch w pos opens left right il ir =>
    intro s
    cases op : opens s with
    | none => simp [compile,op,ScalarExecution.Licensed]
    | some window =>
      simp only [compile,op]
      apply ScalarExecution.grid_licensed
      intro i a inside
      exact ⟨il _ _ _ inside,ir _ _ _ inside⟩

theorem physical_trace {g : Graph V ℝ≥0 Id} {point : T → V} {root : Nat} {n : Nat}
    {first last : ScalarExecution.State (Body T)} {fires : List Fire}
    (chain : ScalarExecution.Chain (Honest g point root) n first fires last) :
    ScalarExecution.Chain ScalarExecution.Transition n first fires last ∧
    (∀ c ∈ fires, c.root=root) ∧ (∀ src, Sound g src point first.body → Sound g src point last.body) := by
  induction chain with
  | nil => exact ⟨.nil ..,fun _ h => by simp at h,fun _ h => h⟩
  | cons serial step _ ih =>
    refine ⟨.cons serial step.1 ih.1,?_,fun src hs => ih.2.2 _ (step.2.2 src hs)⟩
    intro c present
    rcases List.mem_cons.mp present with rfl | tail
    · exact step.2.1
    · exact ih.2.1 c tail

/-- A single original graph's registered rows run inside the actual native
calendar. All physical banks contain realizable original walks, every
registered scalar uses its own real callback, with a force and clamped
scalar minimum preserved in the final ledger. -/
theorem original_run [DecidableEq T] {g : Graph V ℝ≥0 Id} {point : T → V} {tree : MarkTree.Tree ℝ}
    (rows : GraphRows g point) (loc : Coordinates T tree) (program : Program T tree)
    (lo : ℝ) (hi : Cut ℝ) (bounds : (lowerCut lo).Included hi)
    (n : Nat) (initialState : ScalarExecution.State (Body T)) (src : V)
    (honest : Sound g src point initialState.body) (fresh : ScalarExecution.Invariant n initialState) :
    let plan := compile rows loc program id lo hi bounds
    let result := NativeSchedule.run plan n initialState
    let fires := result.2.map Reading.event
    Sound g src point result.1.body ∧
      (∀ c ∈ fires, c.root=loc.root ∧ c.key=ProxyCalendar.firedPrice c
        (ScalarExecution.remembered result.1 c) result.1.offers) ∧
      NativeSchedule.Serial n fires ∧
      (∀ i, NativeCuts.Occurrences (lowerCut lo) hi (result.2.map fun r => r.cut i)) ∧
      (∀ r ∈ result.2, NativeSchedule.Positioned lo hi r) := by
  let p := compile rows loc program id lo hi bounds
  have actual := ScalarExecution.executed (Honest g point loc.root) p
    (lawful rows loc program id lo hi bounds) n initialState
  have h := physical_trace actual
  have history := h.1.close fresh
  exact ⟨h.2.2 _ honest,fun c member => ⟨h.2.1 _ member,
    ScalarExecution.remembered_actual history.1 _ (history.2.2 c member)⟩,
    NativeSchedule.serials p n initialState,fun i => NativeSchedule.occurrences p i n initialState,
    NativeSchedule.positioned p n initialState⟩

end UndirectedSSSP.PhysicalBusiness
