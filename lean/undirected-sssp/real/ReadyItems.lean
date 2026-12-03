import RegisteredReceivers

/-! A first-group callback physically drains its registered, one-use
item. The final archive contains the correctly stamped scalar from the
first matching observer after that exact ticket retired. -/
noncomputable section
namespace UndirectedSSSP.ReadyItems
open scoped NNReal
open PhysicalBusiness (Body Row Batch GraphRows)
open ScalarExecution (Proposal)
open ProxyCalendar (Fire)
open ClosedPhysicalRoot (Book Ports)
open NativeCuts (Cut Clock)
local instance : Clock ℝ := ProxyCalendar.realClock
variable {A T V Id : Type*} [DecidableEq T] [DecidableEq A]
variable {g : OriginalOutput.Graph V ℝ≥0 Id} {point : T → V}

def Distinct (id : Nat) (b : Batch g point) : Prop :=
  match b.donor with
  | .ready item .. => item ≠ id
  | _ => True

/-- A compiler registers one batch per consumed item identifier. Other
batches may have the same site, root or container and still have their
own independent consumed bit. -/
structure Registration (rows : GraphRows g point) where
  batch : Batch g point
  id : Nat
  root : Nat
  body : Nat
  container : Nat
  mode : batch.donor=.ready id root body container
  before : List (Batch g point)
  after : List (Batch g point)
  installed : rows.batches=before++batch::after
  left : ∀ b ∈ before, Distinct id b
  right : ∀ b ∈ after, Distinct id b

def Matching {rows : GraphRows g point} (i : Registration rows) (c : Fire) :=
  c.kind=.firstGroup ∧ c.root=i.root ∧ c.body=i.body ∧ c.container=i.container

def Eligible {rows : GraphRows g point} (i : Registration rows) (c : Fire) (snap : Body T) :=
  Matching i c ∧ ∃ z, snap.bank.done i.batch.ticket=some z

def Emitted {rows : GraphRows g point} (i : Registration rows) (z : ℝ≥0)
    (front : Fire → Cut ℝ) (log : List Proposal) :=
  ∀ r ∈ i.batch.rows, ∀ y scalar, RegisteredReceivers.intended z r=some (y,scalar) →
    (⟨y,scalar,front y⟩ : Proposal) ∈ log

omit [DecidableEq A] in
theorem row_flags {x : T} (z : ℝ≥0) (front : Fire → Cut ℝ) (rs : List (Row g point x))
    (acc : Body T × List Proposal) :
    (rs.foldl (fun a r=>PhysicalBusiness.row z front r a) acc).1.spent=acc.1.spent ∧
    (rs.foldl (fun a r=>PhysicalBusiness.row z front r a) acc).1.bank.done=acc.1.bank.done := by
  induction rs generalizing acc with
  | nil => exact ⟨rfl,rfl⟩
  | cons r rest ih =>
    have later := ih (PhysicalBusiness.row z front r acc)
    cases r with
    | physical y id w edge which => cases which <;> exact later
    | scalar | hostWake => exact later

omit [DecidableEq A] in
theorem different (item : Nat) (b : Batch g point) (distinct : Distinct item b)
    (c : Fire) (snap : Body T) (front : Fire → Cut ℝ) (acc : Body T × List Proposal) :
    (item ∈ (PhysicalBusiness.send c snap front acc b).1.spent ↔ item ∈ acc.1.spent) := by
  classical
  unfold PhysicalBusiness.send
  cases chose : PhysicalBusiness.source b c snap acc.1 with
  | none => exact Iff.rfl
  | some pair =>
    obtain ⟨z,flags⟩ := pair
    rw [(row_flags z front b.rows _).1]
    change (item ∈ flags ↔ item ∈ acc.1.spent)
    cases mode : b.donor with
    | direct addr =>
      by_cases same : c.address=addr
      · cases has : snap.direct b.ticket with
        | none => simp [PhysicalBusiness.source,mode,same,has] at chose
        | some v =>
          obtain ⟨_,rfl⟩ : v=z ∧ acc.1.spent=flags := by simpa [PhysicalBusiness.source,mode,same,has] using chose
          rfl
      · simp [PhysicalBusiness.source,mode,same] at chose
    | terminal addr =>
      by_cases same : c.address=addr
      · cases has : snap.bank.done b.ticket with
        | none => simp [PhysicalBusiness.source,mode,same,has] at chose
        | some v =>
          obtain ⟨_,rfl⟩ : v=z ∧ acc.1.spent=flags := by simpa [PhysicalBusiness.source,mode,same,has] using chose
          rfl
      · simp [PhysicalBusiness.source,mode,same] at chose
    | ready nonce root body container =>
      have other : nonce ≠ item := by simpa [Distinct,mode] using distinct
      by_cases yes : c.kind=.firstGroup ∧ c.root=root ∧ c.body=body ∧ c.container=container ∧ nonce ∉ acc.1.spent
      · cases has : snap.bank.done b.ticket with
        | none => simp [PhysicalBusiness.source,mode,yes,has] at chose
        | some v =>
          obtain ⟨_,rfl⟩ : v=z ∧ nonce::acc.1.spent=flags := by
            simpa [PhysicalBusiness.source,mode,yes,has] using chose
          simp [Ne.symm other]
      · simp [PhysicalBusiness.source,mode,yes] at chose

omit [DecidableEq A] in
theorem around (item : Nat) (bs : List (Batch g point)) (distinct : ∀ b ∈ bs, Distinct item b)
    (c : Fire) (snap : Body T) (front : Fire → Cut ℝ) (acc : Body T × List Proposal) :
    (item ∈ (bs.foldl (PhysicalBusiness.send c snap front) acc).1.spent ↔ item ∈ acc.1.spent) := by
  induction bs generalizing acc with
  | nil => exact Iff.rfl
  | cons b later ih =>
    exact (ih (fun x hx=>distinct x (List.mem_cons_of_mem _ hx)) _).trans
      (different item b (distinct b (List.mem_cons_self ..)) c snap front acc)

/- The actual callback changes this item's flag exactly if it is an
eligible new observation. On its first change all its installed scalar
rows are present with the actual target frontiers. -/
omit [DecidableEq A] in
theorem drain (rows : GraphRows g point) (i : Registration rows) (c : Fire) (snap : Body T)
    (front : Fire → Cut ℝ) :
    let out := rows.deliver c front snap
    (i.id ∈ out.1.spent ↔ i.id ∈ snap.spent ∨ Eligible i c snap) ∧
    (i.id ∉ snap.spent → Matching i c → ∀ z, snap.bank.done i.batch.ticket=some z → Emitted i z front out.2) := by
  classical
  let send := PhysicalBusiness.send (g:=g) (point:=point) c snap front
  let prior := i.before.foldl send (snap,[])
  let now := send prior i.batch
  have priorFlag := around i.id i.before i.left c snap front (snap,[])
  have finalFlag := around i.id i.after i.right c snap front now
  have ordered : rows.deliver c front snap = i.after.foldl send now := by
    simp [PhysicalBusiness.GraphRows.deliver,i.installed,List.foldl_append,send,prior,now]
  rw [ordered]
  change (i.id ∈ (i.after.foldl send now).1.spent ↔ i.id ∈ snap.spent ∨ Eligible i c snap) ∧ _
  constructor
  · apply finalFlag.trans
    by_cases old : i.id ∈ snap.spent
    · have h : i.id ∈ prior.1.spent := priorFlag.mpr old
      have skip : PhysicalBusiness.source i.batch c snap prior.1=none := by
        simp [PhysicalBusiness.source,i.mode,h]
      have unchanged : now=prior := by simp [now,send,PhysicalBusiness.send,skip]
      rw [unchanged]
      exact ⟨fun _=>.inl old,fun _=>h⟩
    · have unused : i.id ∉ prior.1.spent := fun h=>old (priorFlag.mp h)
      by_cases compatible : Matching i c
      · obtain ⟨kind,root,body,place⟩ := compatible
        cases has : snap.bank.done i.batch.ticket with
        | none =>
          have skip : PhysicalBusiness.source i.batch c snap prior.1=none := by
            simp [PhysicalBusiness.source,i.mode,kind,root,body,place,unused,has]
          have unchanged : now=prior := by simp [now,send,PhysicalBusiness.send,skip]
          simp [unchanged,unused,old,Eligible,has]
        | some z =>
          have picked : PhysicalBusiness.source i.batch c snap prior.1=some (z,i.id::prior.1.spent) := by
            simp [PhysicalBusiness.source,i.mode,kind,root,body,place,unused,has]
          have stored : i.id ∈ now.1.spent := by
            simp only [now,send,PhysicalBusiness.send,picked]
            rw [(row_flags z front i.batch.rows _).1]
            exact List.mem_cons_self ..
          exact ⟨fun _=>.inr ⟨⟨kind,root,body,place⟩,z,has⟩,fun _=>stored⟩
      · have skip : PhysicalBusiness.source i.batch c snap prior.1=none := by
          have reject : ¬(c.kind=.firstGroup ∧ c.root=i.root ∧ c.body=i.body ∧ c.container=i.container ∧ i.id∉prior.1.spent) :=
            fun h=>compatible ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1⟩
          simp [PhysicalBusiness.source,i.mode,reject]
        have unchanged : now=prior := by simp [now,send,PhysicalBusiness.send,skip]
        simp [unchanged,unused,old,Eligible,compatible]
  · intro fresh matching z has r registered target scalar price
    have live : i.id ∉ prior.1.spent := fun h=>fresh (priorFlag.mp h)
    obtain ⟨kind,root,body,place⟩ := matching
    have picked : PhysicalBusiness.source i.batch c snap prior.1=some (z,i.id::prior.1.spent) := by
      simp [PhysicalBusiness.source,i.mode,kind,root,body,place,live,has]
    apply RegisteredReceivers.batches_keep c snap front i.after now
    simp only [now,send,PhysicalBusiness.send,picked]
    exact RegisteredReceivers.row_writes z front i.batch.rows _ r registered target scalar price

omit [DecidableEq A] in
theorem frozen (admit : T → ℝ≥0 → Prop) [∀ i z, Decidable (admit i z)] (internal : T → List (T × ℝ≥0))
    (tickets : List T) (n : Nat) (bank : RawRetirement.Bank T ℝ≥0) (ticket : T) (z : ℝ≥0)
    (old : bank.done ticket=some z) : (RawRetirement.run admit internal tickets n bank).done ticket=some z := by
  induction n generalizing bank with
  | zero => exact old
  | succ n ih =>
    rw [RawRetirement.run]
    cases picked : RawRetirement.minimum (RawRetirement.eligible bank admit) tickets with
    | none => exact old
    | some pair =>
      obtain ⟨v,w⟩ := pair
      have spec := RawRetirement.minimum_spec (RawRetirement.eligible bank admit) tickets
      rw [picked] at spec
      have absent := (RawRetirement.eligible_some.mp spec.2.1).1
      have distinct : ticket ≠ v := fun same=>by rw [←same,old] at absent; contradiction
      apply ih
      simpa [RawRetirement.retire,RawRetirement.mark,distinct] using old

omit [DecidableEq A] in
theorem business_frozen (c : Fire) (snap : Body T) (front : Fire → Cut ℝ) (bs : List (Batch g point))
    (acc : Body T × List Proposal) :
    (bs.foldl (PhysicalBusiness.send c snap front) acc).1.bank.done=acc.1.bank.done := by
  induction bs generalizing acc with
  | nil => rfl
  | cons b later ih =>
    apply (ih (PhysicalBusiness.send c snap front acc b)).trans
    unfold PhysicalBusiness.send
    cases pick : PhysicalBusiness.source b c snap acc.1 with
    | none => rfl
    | some pair =>
      obtain ⟨z,flags⟩ := pair
      exact (row_flags z front b.rows _).2

/-- Ordinary original-row archives retain the precise source serial.
All the outgoing rows in a once-only batch use its same retired value. -/
def Source {rows : GraphRows g point} (i : Registration rows) (book : Book A T) (src : Fire) (z : ℝ≥0) :=
  Matching i src ∧ ∃ snap, (src,snap) ∈ book.samples ∧ snap.bank.done i.batch.ticket=some z ∧
    ∀ r ∈ i.batch.rows, ∀ y scalar, RegisteredReceivers.intended z r=some (y,scalar) →
      RegisteredReceivers.Archived book src y scalar

omit [DecidableEq A] [DecidableEq T] in
theorem Source.keeps {rows : GraphRows g point} {i : Registration rows} {old new : Book A T} {c : Fire} {z : ℝ≥0}
    (donor : Source i old c z) (extendsBook : GraphActivation.Extension old new) : Source i new c z := by
  obtain ⟨mat,snap,seen,has,send⟩ := donor
  refine ⟨mat,snap,extendsBook.sample _ seen,has,?_⟩
  intro r registered target scalar price
  obtain ⟨front,member⟩ := send r registered target scalar price
  exact ⟨front,extendsBook.offer _ member⟩

structure History {rows : GraphRows g point} (i : Registration rows) (book : Book A T) : Prop where
  permanent : ∀ rec ∈ book.samples, ∀ z, rec.2.bank.done i.batch.ticket=some z →
    book.physical.bank.done i.batch.ticket=some z
  consumed : i.id ∈ book.physical.spent → ∃ c z, c.serial<book.next ∧ Source i book c z
  observed : ∀ rec ∈ book.samples, Matching i rec.1 → ∀ z, rec.2.bank.done i.batch.ticket=some z →
    ∃ c, c.serial≤rec.1.serial ∧ Source i book c z

omit [DecidableEq A] in
theorem commit (p : Ports A T) (rows : GraphRows g point) (i : Registration rows) (cuts : A → Cut ℝ)
    (a : A) (key : ℝ) (b : Book A T) (past : History i b) :
    History i (ClosedPhysicalRoot.work p rows cuts a key b).1 := by
  let c := ClosedPhysicalRoot.event p a key b.next
  let gate := ClosedPhysicalRoot.gate p cuts
  let e : RawRetirement.Event T ℝ≥0 := ⟨[],gate c⟩
  let snap := rows.passive gate c b.physical
  let front := fun target=>cuts (p.destination target)
  let work := ClosedPhysicalRoot.work p rows cuts a key b
  have ext : GraphActivation.Extension b work.1 :=
    ⟨Nat.le_succ _,fun e h=>List.mem_cons_of_mem _ h,fun s h=>List.mem_cons_of_mem _ h,
       fun o h=>List.mem_append_right _ h⟩
  have persist (z : ℝ≥0) (old : b.physical.bank.done i.batch.ticket=some z) : snap.bank.done i.batch.ticket=some z :=
    frozen (RawRetirement.InCut e) rows.internal rows.tickets rows.tickets.length b.physical.bank i.batch.ticket z old
  have immutable : work.1.physical.bank.done=snap.bank.done := business_frozen c snap front rows.batches (snap,[])
  have drained := drain rows i c snap front
  have receiver (ok : Matching i c) (z : ℝ≥0) (got : snap.bank.done i.batch.ticket=some z) :
      ∃ src, src.serial≤c.serial ∧ Source i work.1 src z := by
    by_cases prior : i.id ∈ b.physical.spent
    · obtain ⟨src,u,time,donor⟩ := past.consumed prior
      have kept := donor.keeps ext
      obtain ⟨_,sourceSnap,sourceSeen,sourceHas,_⟩ := donor
      have same : u=z := Option.some.inj ((persist u (past.permanent _ sourceSeen u sourceHas)).symm.trans got)
      exact ⟨src,time.le,same ▸ kept⟩
    · refine ⟨c,le_rfl,ok,snap,List.mem_cons_self ..,got,?_⟩
      intro r registered target scalar price
      have proposal := drained.2 prior ok z got r registered target scalar price
      exact ⟨front target,List.mem_append_left _ (List.mem_map.mpr ⟨_,proposal,rfl⟩)⟩
  constructor
  · intro rec recorded z got
    change rec ∈ (c,snap)::b.samples at recorded
    change work.1.physical.bank.done i.batch.ticket=some z
    rw [immutable]
    rcases List.mem_cons.mp recorded with rfl | old
    · exact got
    · exact persist z (past.permanent _ old z got)
  · intro used
    rcases drained.1.mp used with old | ⟨ok,z,got⟩
    · obtain ⟨src,z,time,source⟩ := past.consumed old
      exact ⟨src,z,Nat.lt.step time,source.keeps ext⟩
    · obtain ⟨src,time,source⟩ := receiver ok z got
      exact ⟨src,z,Nat.lt_succ_of_le time,source⟩
  · intro rec recorded ok z got
    change rec ∈ (c,snap)::b.samples at recorded
    rcases List.mem_cons.mp recorded with rfl | old
    · exact receiver ok z got
    · obtain ⟨src,time,source⟩ := past.observed rec old ok z got
      exact ⟨src,time,source.keeps ext⟩

/-- At any actual first-group observation that finds this specific ticket
ready, the physical forest already contains all registered offers from a
real compatible observer at or before it, at this same retired price. -/
theorem actual (rows : GraphRows g point) (i : Registration rows) (seeds : List Nat)
    (jobs : List (GraphForest.Root A T)) (source : T) :
    History i (GraphForest.run rows seeds jobs (GraphForest.initial source)) := by
  have all (js : List (GraphForest.Root A T)) (b : Book A T) (prior : History i b) :
      History i (GraphForest.run rows seeds js b) := by
    induction js generalizing b with
    | nil => exact prior
    | cons j later ih =>
      by_cases on : GraphForest.rootEnabled seeds b j.ports.root
      · have stored : History i (j.run rows b) := GraphForest.pass j.ports rows (commit j.ports rows i) _ id _ prior
        simpa [GraphForest.run,on] using ih _ stored
      · simpa [GraphForest.run,on] using ih _ prior
  exact all jobs _ ⟨fun _ h=>by contradiction,fun h=>by contradiction,fun _ h=>by contradiction⟩

end UndirectedSSSP.ReadyItems
