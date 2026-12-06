import DirectReceipts

/-! A cross-root original edge activates a genuine named physical head
and places its exact direct raw in the very bank at that callback.
Source and target scalar values from different roots are never compared. -/
noncomputable section
namespace UndirectedSSSP.EnteredRoles
open scoped NNReal
open OriginalOutput (Graph Incident IsDistance)
open PhysicalBusiness (Body Row Batch GraphRows)
open ProxyCalendar (Fire)
open ClosedPhysicalRoot (Book Ports)
open NativeCuts (Cut Clock)
open GraphForest (Root)
local instance : Clock ℝ := ProxyCalendar.realClock
variable {A T V Id : Type*} [DecidableEq T] [DecidableEq A]
variable {g : Graph V ℝ≥0 Id} {point : T → V}

structure Ranked (b : Book A T) : Prop where
  time : ∀ rec ∈ b.samples, rec.1.serial<b.next
  forward : ∀ l ∈ b.samples, ∀ r ∈ b.samples, l.1.root<r.1.root → l.1.serial<r.1.serial

def Before (b : Book A T) (id : Nat) := ∀ r ∈ b.samples, r.1.root≤id

omit [DecidableEq A] in
theorem commit (p : Ports A T) (rows : GraphRows g point) (cuts : A → Cut ℝ) (a : A) (z : ℝ)
    (b : Book A T) (old : Ranked b ∧ Before b p.root) :
    let next := (ClosedPhysicalRoot.work p rows cuts a z b).1
    Ranked next ∧ Before next p.root := by
  let c := ClosedPhysicalRoot.event p a z b.next
  let snapshot := rows.passive (ClosedPhysicalRoot.gate p cuts) c b.physical
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro rec seen
    change rec ∈ (c,snapshot)::b.samples at seen
    rcases List.mem_cons.mp seen with rfl | prior
    · exact Nat.lt_succ_self _
    · exact Nat.lt.step (old.1.time rec prior)
  · intro l hl r hr forward
    change l ∈ (c,snapshot)::b.samples at hl
    change r ∈ (c,snapshot)::b.samples at hr
    rcases List.mem_cons.mp hl with rfl | left
    · rcases List.mem_cons.mp hr with rfl | right
      · exact False.elim (Nat.lt_irrefl _ forward)
      · exact False.elim ((Nat.not_lt_of_ge (old.2 r right)) forward)
    · rcases List.mem_cons.mp hr with rfl | right
      · exact old.1.time l left
      · exact old.1.forward l left r right forward
  · intro rec seen
    change rec ∈ (c,snapshot)::b.samples at seen
    rcases List.mem_cons.mp seen with rfl | prior
    · exact Nat.le_refl _
    · exact old.2 rec prior

theorem ranked (rows : GraphRows g point) (seeds : List Nat) (jobs : List (Root A T))
    (ordered : jobs.Pairwise (fun a b=>a.ports.root<b.ports.root)) (source : T) :
    Ranked (GraphForest.run rows seeds jobs (GraphForest.initial source)) := by
  have all (js : List (Root A T)) (order : js.Pairwise (fun a b=>a.ports.root<b.ports.root))
      (b : Book A T) (old : Ranked b) (below : ∀ j ∈ js, Before b j.ports.root) :
      Ranked (GraphForest.run rows seeds js b) := by
    induction js generalizing b with
    | nil => exact old
    | cons j later ih =>
      by_cases on : GraphForest.rootEnabled seeds b j.ports.root
      · simp only [GraphForest.run,on,if_true]
        have start : Ranked b ∧ Before b j.ports.root := ⟨old,below j (List.mem_cons_self ..)⟩
        have done : Ranked (j.run rows b) ∧ Before (j.run rows b) j.ports.root :=
          GraphForest.pass j.ports rows (commit j.ports rows) _ id _ start
        apply ih order.tail _ done.1
        intro k present r seen
        exact (done.2 r seen).trans ((List.pairwise_cons.mp order).1 k present).le
      · simpa [GraphForest.run,on] using ih order.tail b old (fun k h=>below k (List.mem_cons_of_mem _ h))
  exact all jobs ordered _ ⟨fun _ h=>by contradiction,fun _ h=>by contradiction⟩ (fun _ _ _ h=>by contradiction)

/-- The source's registered scalar activates the exterior head; its
independent physical row writes to the specific direct slot. The head
therefore reads the true original shortest cost at its own real observation.
This covers the first high sentinel when its passive I uses another address. -/
theorem cross_root (rows : GraphRows g point) (seeds : List Nat) (jobs : List (Root A T))
    (ordered : jobs.Pairwise (fun a b=>a.ports.root<b.ports.root)) (src : V) (source : T)
    (atSource : point source=src) (j : Root A T) (registeredRoot : j ∈ jobs)
    (a : A) (owned : j.sites.Owns a) (sender : Fire) (handle : A) (snapshot : Body T)
    (fired : (handle,sender) ∈ (GraphForest.run rows seeds jobs (GraphForest.initial source)).events)
    (sample : (sender,snapshot) ∈ (GraphForest.run rows seeds jobs (GraphForest.initial source)).samples)
    (b : Batch g point) (installed : b ∈ rows.batches) (z : ℝ≥0) (donor : ExteriorWrites.FixedSource b sender snapshot z)
    (y : T) (id : Id) (w : ℝ≥0) (edge : Incident g id (point b.ticket) w (point y))
    (target : Fire) (phase : PhysicalBusiness.Phase)
    (scalarRow : Row.scalar y id w edge target phase ∈ b.rows) (directRow : Row.physical y id w edge .direct ∈ b.rows)
    (targetTemplate : target=ClosedPhysicalRoot.event j.ports a target.key target.serial)
    (later : sender.root<target.root) (best : IsDistance g src (point y) (z+w)) :
    let out := GraphForest.run rows seeds jobs (GraphForest.initial source)
    ∃ f snap, (a,f) ∈ out.events ∧ (f,snap) ∈ out.samples ∧ f.address=target.address ∧
      f.kind=target.kind ∧ sender.serial<f.serial ∧ snap.direct y=some (z+w) := by
  let out := GraphForest.run rows seeds jobs (GraphForest.initial source)
  obtain ⟨_,f,event,detail,address,kind⟩ := RegisteredReceivers.registered_receiver rows seeds jobs ordered src source atSource
    j registeredRoot a owned sender handle snapshot fired sample b installed z donor _ scalarRow target
    ((z:ℝ)+w+phase.offset) rfl targetTemplate later.le
  obtain ⟨snap,seen⟩ := detail.2
  have targetRoot : f.root=target.root :=
    (congrArg Fire.root detail.1).trans (congrArg Fire.root targetTemplate).symm
  have step : sender.serial<f.serial := (ranked rows seeds jobs ordered source).forward _ sample _ seen (later.trans_eq targetRoot.symm)
  have written : DirectReceipts.Written rows (sender,snapshot) y .direct (z+w) :=
    ⟨b,installed,z,donor,id,w,edge,directRow,rfl⟩
  exact ⟨f,snap,event,seen,address,kind,step,DirectReceipts.exact rows seeds jobs src source atSource _ _ sample seen step
    y .direct (z+w) written best⟩

/-- A previously registered once-only physical item actually activates
the selected head, including when the serving callback belongs to a
different high site in the same container. -/
theorem proxy_receiver (rows : GraphRows g point) (item : ReadyItems.Registration rows)
    (seeds : List Nat) (jobs : List (Root A T)) (ordered : jobs.Pairwise (fun a b=>a.ports.root<b.ports.root))
    (src : V) (source : T) (atSource : point source=src) (j : Root A T) (inside : j ∈ jobs)
    (a : A) (owned : j.sites.Owns a) (handle : A) (ideal : Fire) (snap : Body T)
    (event : (handle,ideal) ∈ (GraphForest.run rows seeds jobs (GraphForest.initial source)).events)
    (seen : (ideal,snap) ∈ (GraphForest.run rows seeds jobs (GraphForest.initial source)).samples)
    (suitable : ReadyItems.Matching item ideal) (z : ℝ≥0) (ready : snap.bank.done item.batch.ticket=some z)
    (r : Row g point item.batch.ticket) (row : r ∈ item.batch.rows) (target : Fire) (scalar : ℝ)
    (offer : RegisteredReceivers.intended z r=some (target,scalar))
    (targetTemplate : target=ClosedPhysicalRoot.event j.ports a target.key target.serial) (forward : ideal.root≤target.root) :
    let out := GraphForest.run rows seeds jobs (GraphForest.initial source)
    ∃ c f, c.serial≤ideal.serial ∧ ReadyItems.Source item out c z ∧ (a,f)∈out.events ∧
      GraphActivation.From j.ports (a,f) out ∧ f.address=target.address ∧ f.kind=target.kind := by
  let out := GraphForest.run rows seeds jobs (GraphForest.initial source)
  obtain ⟨c,hc,donor⟩ := (ReadyItems.actual rows item seeds jobs source).observed (ideal,snap) seen suitable z ready
  obtain ⟨other,cs,sourceSeen,sourceCost,sends⟩ := donor
  have cr : c.root=ideal.root := other.2.1.trans suitable.2.1.symm
  have head : target.root=j.ports.root := congrArg Fire.root targetTemplate
  have entered : j.ports.root ∈ seeds ∨ ∃ o ∈ out.offers, o.targetRoot=j.ports.root ∧ o.sourceRoot<j.ports.root := by
    rcases lt_or_eq_of_le forward with early | same
    · obtain ⟨front,h⟩ := sends r row target scalar offer
      exact .inr ⟨_,h,head,(cr.trans_lt early).trans_eq head⟩
    · have on := GraphActivation.event_enabled rows seeds jobs source (handle,ideal) event
      change GraphForest.rootEnabled seeds out ideal.root=true at on
      rw [same,head] at on
      exact (GraphActivation.enabled_iff ..).mp on
  obtain ⟨f,hf,detail⟩ := GraphActivation.actual_sample rows seeds jobs ordered src source atSource j inside a owned entered
  exact ⟨c,f,hc,⟨other,cs,sourceSeen,sourceCost,sends⟩,hf,detail,
    (congrArg Fire.address detail.1).trans (congrArg Fire.address targetTemplate).symm,
    (congrArg Fire.kind detail.1).trans (congrArg Fire.kind targetTemplate).symm⟩

end UndirectedSSSP.EnteredRoles
