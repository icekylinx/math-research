import ClosedPhysicalRoot
import ExteriorWrites

/-! Physical protected entry and last-entry recovery across all opened
positive native roots, from concrete original-ID registrations. -/
noncomputable section
namespace UndirectedSSSP.GraphForest
open scoped NNReal
open NativeCuts (Cut Clock)
open ProxyCalendar (Fire)
open PhysicalBusiness (GraphRows Body Row Order Batch Sound)
open ClosedPhysicalRoot (Book Ports)
open WindowExhaustion (Machine Sites Sweep)
open OriginalOutput (Graph Incident OriginalWalk IsDistance)
open ExteriorWrites (FixedSource)
local instance : Clock ℝ := ProxyCalendar.realClock

variable {T A V Id : Type*} [DecidableEq T] [DecidableEq A]
variable {g : Graph V ℝ≥0 Id} {point : T → V}

/-- The snapshot carried by each real callback is the bank after the
complete raw phase and before any of its business rows. Past reports
remain in the actual recovery slots even as later roots add more offers. -/
def Honors (rows : GraphRows g point) (book : Book A T) : Prop :=
  ∀ record ∈ book.samples, ∀ batch ∈ rows.batches, ∀ z, FixedSource batch record.1 record.2 z →
    ∀ y id w (edge : Incident g id (point batch.ticket) w (point y)),
      Row.physical y id w edge .exterior ∈ batch.rows →
      RawRetirement.Covers (book.physical.exterior y) (z+w)

omit [DecidableEq A] in
theorem commit_honors (p : Ports A T) (rows : GraphRows g point) (c : A) (key : ℝ)
    (cuts : A → Cut ℝ) (book : Book A T) (before : Honors rows book) :
    Honors rows (ClosedPhysicalRoot.work p rows cuts c key book).1 := by
  let f := ClosedPhysicalRoot.event p c key book.next
  let snapshot := rows.passive (ClosedPhysicalRoot.gate p cuts) f book.physical
  let front := fun y => cuts (p.destination y)
  intro record seen batch installed z donor y id w edge registered
  change record ∈ (f,snapshot)::book.samples at seen
  change RawRetirement.Covers ((rows.deliver f front snapshot).1.exterior y) (z+w)
  rcases List.mem_cons.mp seen with rfl | old
  · exact ExteriorWrites.registered_send f snapshot front rows.batches (snapshot,[]) batch installed
      z donor y id w edge .exterior registered
  · apply ExteriorWrites.sends_keep f snapshot front rows.batches (snapshot,[]) y .exterior (z+w)
    exact before record old batch installed z donor y id w edge registered

/-- State invariants for the real original-row callback compose through
every spatial child and native temporal subdivision, including skipped
or already exhausted probes. -/
theorem pass {P : Book A T → Prop} (p : Ports A T) (rows : GraphRows g point)
    (step : ∀ cuts a z book, P book → P (ClosedPhysicalRoot.work p rows cuts a z book).1)
    {sites : Sites A} {lo hi : ℝ} {closed : Bool} (plan : Sweep A sites lo hi closed)
    (lift : (A → Cut ℝ) → A → Cut ℝ) (m : Machine A (Book A T)) (prior : P m.body) :
    P (ClosedPhysicalRoot.execute p rows plan lift m).body := by
  classical
  induction plan generalizing lift m with
  | @leaf a lo hi closed =>
    let cuts := lift (fun _ => (⟨hi,closed⟩ : Cut ℝ))
    change P (WindowExhaustion.probe (ClosedPhysicalRoot.work p rows cuts) ⟨a,lo,hi,closed⟩ m).body
    unfold WindowExhaustion.probe
    split
    · exact prior
    · split
      · rw [(ClosedPhysicalRoot.delivered _ _).1]
        exact step cuts a _ _ prior
      · exact prior
  | @children l r lo hi closed lhs rhs il ir =>
    let left := fun sub : A → Cut ℝ => lift (fun a => if l.Owns a then sub a else ClosedPhysicalRoot.lower lo)
    let right := fun sub : A → Cut ℝ => lift (fun a => if r.Owns a then sub a else ⟨hi,closed⟩)
    exact ir right _ (il left m prior)
  | @cut sites lo mid hi closed lhs rhs il ir =>
    have unfoldCut : ClosedPhysicalRoot.execute p rows (.cut lhs rhs) lift m =
        ClosedPhysicalRoot.execute p rows rhs lift (ClosedPhysicalRoot.execute p rows lhs lift m) := by
      cases sites <;> rfl
    rw [unfoldCut]
    exact ir lift _ (il lift m prior)

/-- A root chooses a finite opening from the actual entry archive. The
capacity is a discrete normalization operand. The resident force stays in
its closed interval. These data are independent of protected distances. -/
structure Root (A T : Type*) where
  ports : Ports A T
  sites : Sites A
  opening : Book A T → ℝ
  cap : Book A T → ℝ
  width : ℝ
  positive : 0<width
  capacity : Book A T → Nat
  enough : ∀ b, cap b ≤ opening b+(capacity b:ℝ)*width
  initialKey : Book A T → A → ℝ
  bounds : ∀ b a, opening b ≤ initialKey b a ∧ initialKey b a ≤ cap b

def Root.run (p : Root A T) (rows : GraphRows g point) (book : Book A T) : Book A T :=
  let m : Machine A (Book A T) := ⟨book,p.initialKey book,fun _ => p.opening book,fun _ => false⟩
  let plan := WindowExhaustion.grid p.sites p.width (p.cap book) p.positive
    (WindowExhaustion.scanAll p.sites) (p.capacity book) (p.opening book) (p.enough book)
  (ClosedPhysicalRoot.execute p.ports rows plan id m).body

def rootEnabled (seeds : List Nat) (book : Book A T) (id : Nat) : Bool :=
  seeds.contains id || book.offers.any (fun o => decide (o.targetRoot=id ∧ o.sourceRoot<id))

def run (rows : GraphRows g point) (seeds : List Nat) : List (Root A T) → Book A T → Book A T
  | [], b => b
  | j::later,b => if rootEnabled seeds b j.ports.root then run rows seeds later (j.run rows b)
                  else run rows seeds later b

theorem Root.correct (p : Root A T) (rows : GraphRows g point) (book : Book A T) (src : V)
    (sound : Sound g src point book.physical) (reports : Honors rows book) :
    Sound g src point (p.run rows book).physical ∧ Honors rows (p.run rows book) ∧
      ∀ a, p.sites.Owns a → ∃ f, (a,f) ∈ (p.run rows book).events ∧ f.root=p.ports.root ∧
        f.address=(p.ports.template a).address := by
  let m : Machine A (Book A T) := ⟨book,p.initialKey book,fun _ => p.opening book,fun _ => false⟩
  let plan := WindowExhaustion.grid p.sites p.width (p.cap book) p.positive
    (WindowExhaustion.scanAll p.sites) (p.capacity book) (p.opening book) (p.enough book)
  have safe : WindowExhaustion.Admissible (p.cap book) m := fun a _ => p.bounds book a
  have recorded : ClosedPhysicalRoot.Recorded p.ports m := fun _ h => by contradiction
  have out := ClosedPhysicalRoot.run_spec p.ports rows src plan id m safe sound recorded
    (fun _ _ => .inr (le_refl _)) (fun _ => rfl)
  have bank := pass p.ports rows (P:=Honors rows) (fun cuts a z b hb => commit_honors p.ports rows a z cuts b hb)
    plan id m reports
  exact ⟨out.2.1,bank,fun a ha => out.2.2.1 a (out.2.2.2.1 a ha)⟩

theorem all_roots (rows : GraphRows g point) (seeds : List Nat) (roots : List (Root A T))
    (book : Book A T) (src : V) (honest : Sound g src point book.physical) (reports : Honors rows book) :
    Sound g src point (run rows seeds roots book).physical ∧ Honors rows (run rows seeds roots book) := by
  induction roots generalizing book with
  | nil => exact ⟨honest,reports⟩
  | cons root rest ih =>
    by_cases opened : rootEnabled seeds book root.ports.root
    · have now := root.correct rows book src honest reports
      simpa [run,opened] using ih (root.run rows book) now.1 now.2.1
    · simpa [run,opened] using ih book honest reports

def initial (source : T) : Book A T := ⟨PhysicalBusiness.initial source,0,[],[],[]⟩

theorem actual_forest (rows : GraphRows g point) (seeds : List Nat) (roots : List (Root A T))
    (src : V) (source : T) (atSource : point source = src) :
    let result := run rows seeds roots (initial source)
    Sound g src point result.physical ∧ Honors rows result :=
  all_roots rows seeds roots (initial source) src (PhysicalBusiness.initial_sound g src point source atSource)
    (fun _ h => by contradiction)

/-- A real, recorded native callback and its post-passive physical donor,
plus the literal original edge ID written into this named exterior slot.
The structure makes no assertion about the final value read from that slot. -/
structure Exterior (rows : GraphRows g point) (book : Book A T) (x : V) (y : T)
    (id : Id) (p w : ℝ≥0) : Type _ where
  record : Fire × Body T
  fired : record ∈ book.samples
  batch : Batch g point
  installed : batch ∈ rows.batches
  tail : point batch.ticket=x
  donor : FixedSource batch record.1 record.2 p
  edge : Incident g id (point batch.ticket) w (point y)
  registered : Row.physical y id w edge .exterior ∈ batch.rows

/-- A selected positive source word uses the actual physical row above at
each interbody crossing. Interior edges need only be original incidences.
The global shortest-path interpretation is proved backwards from its end. -/
inductive Route {D : Type*} (rows : GraphRows g point) (book : Book A T) (body : V → D)
    (port : V → T) (src : V) : V → ℝ≥0 → Prop where
  | nil : Route rows book body port src src 0
  | snoc {x y id p w} (first : Route rows book body port src x p) (edge : Incident g id x w y)
      (crossing : body x ≠ body y → Nonempty (Exterior rows book x (port y) id p w)) :
      Route rows book body port src y (p+w)

omit [DecidableEq T] [DecidableEq A] in
theorem Route.original {D : Type*} {rows : GraphRows g point} {book : Book A T} {body : V → D}
    {port : V → T} {src x : V} {p : ℝ≥0} (word : Route rows book body port src x p) : OriginalWalk g src x p := by
  induction word with
  | nil => exact .nil
  | snoc _ edge _ ih => exact .snoc ih edge trivial

omit [DecidableEq T] [DecidableEq A] in
theorem Route.received {D : Type*} {rows : GraphRows g point} {book : Book A T} {body : V → D}
    {port : V → T} (atSite : ∀ v, point (port v) = v) {src x : V} {cost : ℝ≥0}
    (word : Route rows book body port src x cost) (best : IsDistance g src x cost)
    (sound : Sound g src point book.physical) (reports : Honors rows book) :
    OriginalOutput.ReceivedPath g body (fun v => book.physical.exterior (port v)) src x cost := by
  induction word with
  | nil => exact .nil
  | @snoc u v id p w prev edge cross ih =>
    have previous : IsDistance g src u p := by
      refine ⟨prev.original,?_⟩
      intro other walk
      exact le_of_add_le_add_right (best.2 _ (.snoc walk edge trivial))
    refine .snoc (ih previous) edge ?_
    intro different
    obtain ⟨emitted⟩ := cross different
    have write := reports emitted.record emitted.fired emitted.batch emitted.installed p emitted.donor
      (port v) id w emitted.edge emitted.registered
    have exactD : IsDistance g src (point (port v)) (p+w) := by simpa [atSite] using best
    exact ExteriorWrites.exact_slot sound .exterior exactD write

/-- The literal last exterior entry of the actual forest gives a candidate
of the true full distance, even when the path previously exited this body. -/
theorem last_entry {D : Type*} (rows : GraphRows g point) (seeds : List Nat) (roots : List (Root A T))
    (src v : V) (source : T) (atSource : point source=src) (part : D) (body : V → D)
    (port : V → T) (ports : ∀ v, point (port v)=v) (inside : body v=part) (outside : body src≠part)
    (cost : ℝ≥0) (best : IsDistance g src v cost)
    (route : Route rows (run rows seeds roots (initial source)) body port src v cost) :
    let result := run rows seeds roots (initial source)
    OriginalOutput.LocalCandidate g body (fun x => result.physical.exterior (port x)) part v cost := by
  have real := actual_forest rows seeds roots src source atSource
  exact (route.received ports best real.1 real.2).last_entry outside inside

end UndirectedSSSP.GraphForest
