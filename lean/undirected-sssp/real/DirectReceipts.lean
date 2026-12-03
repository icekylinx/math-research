import ReadyItems
import NativePrices

/-! Timestamped physical rows in the actual positive graph forest.
A direct external high J, distinct from its passive I, receives its
true source price in its own snapshot once its real writer precedes it. -/
noncomputable section
namespace UndirectedSSSP.DirectReceipts
open scoped NNReal
open NativeCuts (Cut Clock)
open PhysicalBusiness (Body Row Order Batch GraphRows)
open ClosedPhysicalRoot (Book Ports)
open ProxyCalendar (Fire)
open OriginalOutput (Graph Incident IsDistance)
open ExteriorWrites (FixedSource slot)
local instance : Clock ℝ := ProxyCalendar.realClock
variable {A T V Id : Type*} [DecidableEq T] [DecidableEq A]
variable {g : Graph V ℝ≥0 Id} {point : T → V}

structure Written (rows : GraphRows g point) (record : Fire × Body T) (site : T) (order : Order) (price : ℝ≥0) : Prop where
  copied : ∃ batch ∈ rows.batches, ∃ cost, FixedSource batch record.1 record.2 cost ∧
    ∃ id w, ∃ e : Incident g id (point batch.ticket) w (point site), Row.physical site id w e order ∈ batch.rows ∧ cost+w=price

def Covers (b : Body T) (site : T) (order : Order) (z : ℝ≥0) := RawRetirement.Covers (slot b order site) z

omit [DecidableEq A] in
theorem passive (rows : GraphRows g point) (gate : Fire → T → ℝ≥0 → Bool) (c : Fire)
    (old : Body T) (i : T) (order : Order) (z : ℝ≥0) (known : Covers old i order z) :
    Covers (rows.passive gate c old) i order z := by
  cases order with
  | receipt =>
    let e : RawRetirement.Event T ℝ≥0 := ⟨[],gate c⟩
    exact RawRetirement.run_keeps (RawRetirement.InCut e) rows.internal rows.tickets rows.tickets.length old.bank known
  | direct | exterior => exact known

structure History (rows : GraphRows g point) (book : Book A T) : Prop where
  earlier : ∀ r ∈ book.samples, r.1.serial<book.next
  delivered : ∀ r ∈ book.samples, ∀ y o p, Written rows r y o p → Covers book.physical y o p
  thenRead : ∀ r ∈ book.samples, ∀ later ∈ book.samples, r.1.serial<later.1.serial →
    ∀ y o p, Written rows r y o p → Covers later.2 y o p

omit [DecidableEq A] in
theorem commit (p : Ports A T) (rows : GraphRows g point) (cuts : A → Cut ℝ) (a : A) (key : ℝ)
    (b : Book A T) (before : History rows b) :
    History rows (ClosedPhysicalRoot.work p rows cuts a key b).1 := by
  let c := ClosedPhysicalRoot.event p a key b.next
  let gate := ClosedPhysicalRoot.gate p cuts
  let snap := rows.passive gate c b.physical
  let front := fun y=>cuts (p.destination y)
  constructor
  · intro rec present
    change rec ∈ (c,snap)::b.samples at present
    rcases List.mem_cons.mp present with rfl | old
    · exact Nat.lt_succ_self _
    · exact Nat.lt.step (before.earlier rec old)
  · intro rec present y order z write
    change rec ∈ (c,snap)::b.samples at present
    change Covers (rows.deliver c front snap).1 y order z
    rcases List.mem_cons.mp present with rfl | old
    · obtain ⟨batch,installed,cost,selected,id,w,edge,registered,rfl⟩ := write.copied
      exact ExteriorWrites.registered_send c snap front rows.batches (snap,[]) batch installed cost selected y id w edge order registered
    · exact ExteriorWrites.sends_keep c snap front rows.batches (snap,[]) y order z
        (passive rows gate c b.physical y order z (before.delivered rec old y order z write))
  · intro rec recorded later read earlier y order z write
    change rec ∈ (c,snap)::b.samples at recorded
    change later ∈ (c,snap)::b.samples at read
    rcases List.mem_cons.mp read with rfl | oldRead
    · rcases List.mem_cons.mp recorded with rfl | oldWriter
      · exact False.elim (Nat.lt_irrefl _ earlier)
      · exact passive rows gate c b.physical y order z (before.delivered rec oldWriter y order z write)
    · rcases List.mem_cons.mp recorded with rfl | oldWriter
      · exact False.elim ((Nat.not_lt_of_ge (before.earlier later oldRead).le) earlier)
      · exact before.thenRead rec oldWriter later oldRead earlier y order z write

theorem forest (rows : GraphRows g point) (seeds : List Nat) (jobs : List (GraphForest.Root A T)) (source : T) :
    History rows (GraphForest.run rows seeds jobs (GraphForest.initial source)) := by
  have all (js : List (GraphForest.Root A T)) (b : Book A T) (before : History rows b) :
      History rows (GraphForest.run rows seeds js b) := by
    induction js generalizing b with
    | nil => exact before
    | cons j later ih =>
      by_cases on : GraphForest.rootEnabled seeds b j.ports.root
      · have next : History rows (j.run rows b) := GraphForest.pass j.ports rows (commit j.ports rows) _ id _ before
        simpa [GraphForest.run,on] using ih _ next
      · simpa [GraphForest.run,on] using ih _ before
  exact all jobs _ ⟨fun _ h=>by contradiction,fun _ h=>by contradiction,fun _ h=>by contradiction⟩

/-- Soundness is true for snapshots as they were observed, even when
a later root has improved a direct slot further. -/
def Honest (g : Graph V ℝ≥0 Id) (src : V) (point : T → V) (book : Book A T) :=
  PhysicalBusiness.Sound g src point book.physical ∧ ∀ rec ∈ book.samples, PhysicalBusiness.Sound g src point rec.2

omit [DecidableEq A] in
theorem commit_honest (p : Ports A T) (rows : GraphRows g point) (src : V) (cuts : A → Cut ℝ)
    (a : A) (key : ℝ) (b : Book A T) (old : Honest g src point b) :
    Honest g src point (ClosedPhysicalRoot.work p rows cuts a key b).1 := by
  let c := ClosedPhysicalRoot.event p a key b.next
  let gate := ClosedPhysicalRoot.gate p cuts
  let snap := rows.passive gate c b.physical
  let front := fun y=>cuts (p.destination y)
  let e : RawRetirement.Event T ℝ≥0 := ⟨[],gate c⟩
  have reaches : PhysicalBusiness.Sound g src point snap := ⟨PhysicalBusiness.raw_runs (RawRetirement.InCut e)
    rows.internal rows.tickets rows.actual rows.tickets.length b.physical.bank old.1.1,old.1.2⟩
  refine ⟨rows.sound gate (fun _=>front) c b.physical old.1,?_⟩
  intro record seen
  rcases List.mem_cons.mp seen with rfl | wasPresent
  · exact reaches
  · exact old.2 record wasPresent

theorem honest (rows : GraphRows g point) (seeds : List Nat) (jobs : List (GraphForest.Root A T))
    (src : V) (source : T) (atSource : point source=src) :
    Honest g src point (GraphForest.run rows seeds jobs (GraphForest.initial source)) := by
  have all (js : List (GraphForest.Root A T)) (b : Book A T) (before : Honest g src point b) :
      Honest g src point (GraphForest.run rows seeds js b) := by
    induction js generalizing b with
    | nil => exact before
    | cons j later ih =>
      by_cases on : GraphForest.rootEnabled seeds b j.ports.root
      · have next : Honest g src point (j.run rows b) := GraphForest.pass j.ports rows (commit_honest j.ports rows src) _ id _ before
        simpa [GraphForest.run,on] using ih _ next
      · simpa [GraphForest.run,on] using ih _ before
  exact all jobs _ ⟨PhysicalBusiness.initial_sound g src point source atSource,fun _ h=>by contradiction⟩

/-- An original shortest-price row already physically written reads exactly
at any strictly later real callback, including the separate direct-J slot.
It can therefore serve as the actual next registered batch donor. -/
theorem exact (rows : GraphRows g point) (seeds : List Nat) (jobs : List (GraphForest.Root A T))
    (src : V) (source : T) (atSource : point source=src) (writer receiver : Fire × Body T)
    (wrote : writer ∈ (GraphForest.run rows seeds jobs (GraphForest.initial source)).samples)
    (read : receiver ∈ (GraphForest.run rows seeds jobs (GraphForest.initial source)).samples)
    (earlier : writer.1.serial<receiver.1.serial) (y : T) (order : Order) (d : ℝ≥0)
    (row : Written rows writer y order d) (shortest : IsDistance g src (point y) d) :
    slot receiver.2 order y=some d := by
  have present := (forest rows seeds jobs source).thenRead writer wrote receiver read earlier y order d row
  exact ExteriorWrites.exact_slot ((honest rows seeds jobs src source atSource).2 receiver read) order shortest present

end UndirectedSSSP.DirectReceipts
