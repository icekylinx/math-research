import GraphActivation

/-! Literal scalar rows realize positive forward or same-root receivers.
A hard-host wake and a physical incoming original edge have different
row semantics but both use an actual selected donor snapshot. -/
noncomputable section
namespace UndirectedSSSP.RegisteredReceivers
open scoped NNReal
open PhysicalBusiness (Row Body Batch GraphRows)
open ProxyCalendar (Fire Offer)
open ScalarExecution (Proposal)
open NativeCuts (Cut Clock)
open ExteriorWrites (FixedSource)
open ClosedPhysicalRoot (Book Ports)
open GraphForest (Root)
local instance : Clock ℝ := ProxyCalendar.realClock
variable {T A V Id : Type*} [DecidableEq T] [DecidableEq A]
variable {g : OriginalOutput.Graph V ℝ≥0 Id} {point : T → V}

/-- Public output of a scalar row evaluated at its own donor price. -/
def intended {x : T} (z : ℝ≥0) : Row g point x → Option (Fire × ℝ)
  | .physical .. => none
  | .scalar _ _ w _ y phi => some (y,(z:ℝ)+w+phi.offset)
  | .hostWake y beta => some (y,(z:ℝ)+16*beta)

omit [DecidableEq A] in
theorem row_keeps {x : T} (z : ℝ≥0) (front : Fire → Cut ℝ) (r : Row g point x)
    (acc : Body T × List Proposal) (q : Proposal) (seen : q ∈ acc.2) :
    q ∈ (PhysicalBusiness.row z front r acc).2 := by
  cases r <;> first | exact seen | exact List.mem_cons_of_mem _ seen

omit [DecidableEq A] in
theorem rows_keep {x : T} (z : ℝ≥0) (front : Fire → Cut ℝ) (rs : List (Row g point x))
    (acc : Body T × List Proposal) (q : Proposal) (seen : q ∈ acc.2) :
    q ∈ (rs.foldl (fun a r=>PhysicalBusiness.row z front r a) acc).2 := by
  induction rs generalizing acc with
  | nil => exact seen
  | cons r rest ih => exact ih _ (row_keeps z front r acc q seen)

omit [DecidableEq A] in
theorem row_writes {x : T} (z : ℝ≥0) (front : Fire → Cut ℝ) (rs : List (Row g point x))
    (acc : Body T × List Proposal) (r : Row g point x) (registered : r ∈ rs)
    (target : Fire) (scalar : ℝ) (price : intended z r=some (target,scalar)) :
    (⟨target,scalar,front target⟩ : Proposal) ∈ (rs.foldl (fun a r=>PhysicalBusiness.row z front r a) acc).2 := by
  induction rs generalizing acc with
  | nil => simp at registered
  | cons head later ih =>
    rcases List.mem_cons.mp registered with rfl | rest
    · apply rows_keep z front later (PhysicalBusiness.row z front r acc)
      cases r with
      | physical => contradiction
      | scalar y id w edge i phi =>
        obtain ⟨rfl,rfl⟩ := (Prod.mk_inj.mp (Option.some.inj price))
        exact List.mem_cons_self ..
      | hostWake y beta =>
        obtain ⟨rfl,rfl⟩ := (Prod.mk_inj.mp (Option.some.inj price))
        exact List.mem_cons_self ..
    · exact ih _ rest

omit [DecidableEq A] in
theorem batches_keep (c : Fire) (snap : Body T) (front : Fire → Cut ℝ) (bs : List (Batch g point))
    (acc : Body T × List Proposal) (q : Proposal) (old : q ∈ acc.2) :
    q ∈ (bs.foldl (PhysicalBusiness.send c snap front) acc).2 := by
  induction bs generalizing acc with
  | nil => exact old
  | cons b rest ih =>
    apply ih
    unfold PhysicalBusiness.send
    cases source : PhysicalBusiness.source b c snap acc.1 with
    | none => exact old
    | some pair =>
      obtain ⟨z,flags⟩ := pair
      exact rows_keep z front b.rows _ q old

omit [DecidableEq A] in
theorem sent (c : Fire) (snap : Body T) (front : Fire → Cut ℝ) (bs : List (Batch g point))
    (acc : Body T × List Proposal) (b : Batch g point) (installed : b ∈ bs)
    (z : ℝ≥0) (donor : FixedSource b c snap z) (r : Row g point b.ticket) (registered : r ∈ b.rows)
    (target : Fire) (scalar : ℝ) (price : intended z r=some (target,scalar)) :
    (⟨target,scalar,front target⟩ : Proposal) ∈ (bs.foldl (PhysicalBusiness.send c snap front) acc).2 := by
  induction bs generalizing acc with
  | nil => simp at installed
  | cons first later ih =>
    rcases List.mem_cons.mp installed with rfl | rest
    · apply batches_keep c snap front later (PhysicalBusiness.send c snap front acc b)
      obtain ⟨flags,h⟩ := donor acc.1
      simp only [PhysicalBusiness.send,h]
      exact row_writes z front b.rows _ r registered target scalar price
    · exact ih _ rest

/-- The same-root entry also stores the actual frontier used when paid.
For a cross-root entry the scalar is the literal row price. -/
def Archived (book : Book A T) (sender target : Fire) (scalar : ℝ) :=
  ∃ frontier : Cut ℝ, ProxyCalendar.emit sender target scalar (fun _=>frontier) ∈ book.offers

def Honors (rows : GraphRows g point) (book : Book A T) := ∀ rec ∈ book.samples,
  ∀ b ∈ rows.batches, ∀ z, FixedSource b rec.1 rec.2 z →
    ∀ r ∈ b.rows, ∀ target scalar, intended z r=some (target,scalar) → Archived book rec.1 target scalar

omit [DecidableEq A] in
theorem commit (p : Ports A T) (rows : GraphRows g point) (cuts : A → Cut ℝ) (a : A) (key : ℝ)
    (book : Book A T) (prior : Honors rows book) :
    Honors rows (ClosedPhysicalRoot.work p rows cuts a key book).1 := by
  let c := ClosedPhysicalRoot.event p a key book.next
  let snap := rows.passive (ClosedPhysicalRoot.gate p cuts) c book.physical
  let front := fun y => cuts (p.destination y)
  let added := (rows.deliver c front snap).2.map (Proposal.written c)
  intro rec seen b installed z donor r registered target scalar price
  change rec ∈ (c,snap)::book.samples at seen
  rcases List.mem_cons.mp seen with rfl | old
  · refine ⟨front target,List.mem_append_left _ ?_⟩
    exact List.mem_map.mpr ⟨⟨target,scalar,front target⟩,
      sent c snap front rows.batches (snap,[]) b installed z donor r registered target scalar price,rfl⟩
  · obtain ⟨f,ho⟩ := prior rec old b installed z donor r registered target scalar price
    exact ⟨f,List.mem_append_right added ho⟩

theorem forest (rows : GraphRows g point) (seeds : List Nat) (jobs : List (Root A T)) (source : T) :
    Honors rows (GraphForest.run rows seeds jobs (GraphForest.initial source)) := by
  have all (jobs : List (Root A T)) (book : Book A T) (valid : Honors rows book) :
      Honors rows (GraphForest.run rows seeds jobs book) := by
    induction jobs generalizing book with
    | nil => exact valid
    | cons j rest ih =>
      by_cases on : GraphForest.rootEnabled seeds book j.ports.root
      · have h : Honors rows (j.run rows book) := GraphForest.pass j.ports rows (commit j.ports rows) _ id _ valid
        simpa [GraphForest.run,on] using ih _ h
      · simpa [GraphForest.run,on] using ih _ valid
  exact all jobs _ (fun _ h => by contradiction)

/-- A literal original incoming/scalar row or an independent host wake
from a previously justified physical price secures the real native head.
Both the template and the destination callback's post-passive bank are returned. -/
theorem registered_receiver (rows : GraphRows g point) (seeds : List Nat) (jobs : List (Root A T))
    (ordered : jobs.Pairwise (fun a b=>a.ports.root<b.ports.root)) (src : V) (source : T)
    (atSource : point source=src) (j : Root A T) (registeredRoot : j ∈ jobs) (a : A) (registeredSite : j.sites.Owns a)
    (c : Fire) (ticket : A) (snap : Body T)
    (fired : (ticket,c) ∈ (GraphForest.run rows seeds jobs (GraphForest.initial source)).events)
    (sample : (c,snap) ∈ (GraphForest.run rows seeds jobs (GraphForest.initial source)).samples)
    (b : Batch g point) (installed : b ∈ rows.batches) (z : ℝ≥0) (donor : FixedSource b c snap z)
    (r : Row g point b.ticket) (registered : r ∈ b.rows) (target : Fire) (scalar : ℝ)
    (price : intended z r=some (target,scalar))
    (targetTemplate : target=ClosedPhysicalRoot.event j.ports a target.key target.serial) (forward : c.root≤target.root) :
    let out := GraphForest.run rows seeds jobs (GraphForest.initial source)
    Archived out c target scalar ∧ ∃ f, (a,f) ∈ out.events ∧ GraphActivation.From j.ports (a,f) out ∧
      f.address=target.address ∧ f.kind=target.kind := by
  let out := GraphForest.run rows seeds jobs (GraphForest.initial source)
  have retained := forest rows seeds jobs source (c,snap) sample b installed z donor r registered target scalar price
  have head : target.root=j.ports.root := congrArg Fire.root targetTemplate
  have entered : j.ports.root ∈ seeds ∨ ∃ o ∈ out.offers, o.targetRoot=j.ports.root ∧ o.sourceRoot<j.ports.root := by
    rcases lt_or_eq_of_le forward with later | same
    · obtain ⟨frontier,recorded⟩ := retained
      exact .inr ⟨_,recorded,head,later.trans_eq head⟩
    · have active := GraphActivation.event_enabled rows seeds jobs source (ticket,c) fired
      change GraphForest.rootEnabled seeds out c.root=true at active
      rw [same,head] at active
      exact (GraphActivation.enabled_iff ..).mp active
  obtain ⟨f,seen,detail⟩ := GraphActivation.actual_sample rows seeds jobs ordered src source atSource j
    registeredRoot a registeredSite entered
  exact ⟨retained,f,seen,detail,(congrArg Fire.address detail.1).trans (congrArg Fire.address targetTemplate).symm,
    (congrArg Fire.kind detail.1).trans (congrArg Fire.kind targetTemplate).symm⟩

end UndirectedSSSP.RegisteredReceivers
