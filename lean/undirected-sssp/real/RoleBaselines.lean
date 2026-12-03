import GraphForest

/-! The actual receiver role determines an ordinary scalar's phase.
Every honest registered row, including an independent hard-host wake,
respects that receiver's physical lower baseline. -/
noncomputable section
namespace UndirectedSSSP.RoleBaselines
open scoped NNReal
open NativeCuts (Cut Clock)
open ProxyCalendar (Kind Fire Offer)
open PhysicalBusiness (Phase Body Row GraphRows Sound)
open OriginalOutput (Graph IsDistance OriginalWalk)
local instance : Clock ℝ := ProxyCalendar.realClock
variable {A T V Id : Type*} [DecidableEq T]

structure Model (V : Type*) where
  vertex : Nat → V
  host : Nat → V
  kind : Nat → Kind
  radius : Nat → ℝ
  beta : Nat → ℝ
  envelope : Nat → ℝ
  distance : V → ℝ≥0
  betaNonnegative : ∀ i, 0≤beta i
  hostArm : ∀ i, (distance (host i):ℝ) ≤ distance (vertex i)+radius i

def Model.phase (s : Model V) (i : Nat) : Phase :=
  match s.kind i with
  | .hard => .hard
  | .firstGroup => .sentinel (s.radius i) (s.envelope i)
  | .early => .early (s.radius i) (s.beta i)
  | .late => .late (s.radius i) (s.beta i)

def Model.baseline (s : Model V) (i : Nat) : ℝ :=
  match s.kind i with
  | .hard => s.distance (s.vertex i)
  | .firstGroup => s.distance (s.host i)-s.envelope i
  | .early => s.distance (s.host i)-16*s.beta i
  | .late => s.distance (s.host i)+16*s.beta i

/-- The static finite role table checks the head site and its actual phase.
A wake uses its own attaining hard host, carries a scalar only, and
shares no physical donor slot with the late terminal. -/
def Model.Typed (s : Model V) {g : Graph V ℝ≥0 Id} {point : T → V} {x : T} : Row g point x → Prop
  | .physical .. => True
  | .scalar y _ _ _ target phase =>
    point y=s.vertex target.address ∧ target.kind=s.kind target.address ∧ phase=s.phase target.address
  | .hostWake target beta =>
    s.kind target.address=.late ∧ target.kind=.late ∧ point x=s.host target.address ∧ beta=s.beta target.address

theorem Model.ordinary (s : Model V) (i : Nat) (q : ℝ) (real : (s.distance (s.vertex i):ℝ) ≤ q) :
    s.baseline i ≤ q+(s.phase i).offset := by
  cases k : s.kind i <;> unfold Model.baseline Model.phase <;> rw [k] <;>
    simp only [Phase.offset] <;> linarith [s.hostArm i,s.betaNonnegative i]

def Safe (s : Model V) (proposals : List ScalarExecution.Proposal) :=
  ∀ q ∈ proposals, s.baseline q.target.address ≤ q.scalar

def SafeArchive (s : Model V) (offers : List Offer) :=
  ∀ o ∈ offers, s.baseline o.destination ≤ o.scalar

theorem typed_row (s : Model V) {g : Graph V ℝ≥0 Id} {src : V} {point : T → V} {x : T}
    (metric : ∀ v, IsDistance g src v (s.distance v))
    {z : ℝ≥0} (walk : OriginalWalk g src (point x) z) (front : Fire → Cut ℝ) (r : Row g point x)
    (typed : s.Typed r) (acc : Body T × List ScalarExecution.Proposal) (safe : Safe s acc.2) :
    Safe s (PhysicalBusiness.row z front r acc).2 := by
  cases r with
  | physical => exact safe
  | scalar y id w edge target phase =>
    intro q member
    rcases List.mem_cons.mp member with rfl | old
    · obtain ⟨here,_,rfl⟩ := typed
      have bound := (metric (point y)).2 _ (.snoc walk edge trivial)
      rw [here] at bound
      have real : (s.distance (s.vertex target.address):ℝ) ≤ (z:ℝ)+w := by exact_mod_cast bound
      exact s.ordinary _ _ real
    · exact safe q old
  | hostWake target beta =>
    intro q member
    rcases List.mem_cons.mp member with rfl | old
    · obtain ⟨late,_,host,rfl⟩ := typed
      have bound := (metric (point x)).2 _ walk
      rw [host] at bound
      have real : (s.distance (s.host target.address):ℝ) ≤ z := by exact_mod_cast bound
      simpa [Model.baseline,late] using add_le_add_right real (16*s.beta target.address)
    · exact safe q old

theorem typed_rows (s : Model V) {g : Graph V ℝ≥0 Id} {src : V} {point : T → V} {x : T}
    (metric : ∀ v, IsDistance g src v (s.distance v))
    {z : ℝ≥0} (walk : OriginalWalk g src (point x) z) (front : Fire → Cut ℝ) (rs : List (Row g point x))
    (typed : ∀ r ∈ rs, s.Typed r) (acc : Body T × List ScalarExecution.Proposal) (safe : Safe s acc.2) :
    Safe s (rs.foldl (fun a r => PhysicalBusiness.row z front r a) acc).2 := by
  induction rs generalizing acc with
  | nil => exact safe
  | cons r later ih =>
    exact ih (fun q h => typed q (List.mem_cons_of_mem _ h)) _
      (typed_row s metric walk front r (typed r (List.mem_cons_self ..)) acc safe)

theorem typed_deliver (s : Model V) {g : Graph V ℝ≥0 Id} {src : V} {point : T → V}
    (rows : GraphRows g point) (metric : ∀ v, IsDistance g src v (s.distance v))
    (typed : ∀ b ∈ rows.batches, ∀ r ∈ b.rows, s.Typed r) (c : Fire) (snap : Body T)
    (real : Sound g src point snap) (front : Fire → Cut ℝ) :
    Safe s (rows.deliver c front snap).2 := by
  have aux (bs : List (PhysicalBusiness.Batch g point)) (inside : ∀ b ∈ bs, b ∈ rows.batches)
      (acc : Body T × List ScalarExecution.Proposal) (valid : Safe s acc.2) :
      Safe s (bs.foldl (PhysicalBusiness.send c snap front) acc).2 := by
    induction bs generalizing acc with
    | nil => exact valid
    | cons b later ih =>
      apply ih (fun v hv => inside v (List.mem_cons_of_mem _ hv))
      unfold PhysicalBusiness.send
      cases chosen : PhysicalBusiness.source b c snap acc.1 with
      | none => exact valid
      | some x =>
        obtain ⟨z,flags⟩ := x
        exact typed_rows s metric (PhysicalBusiness.source_sound b c snap acc.1 real chosen)
          front b.rows (typed b (inside b (List.mem_cons_self ..))) _ valid
  exact aux rows.batches (fun _ h => h) (snap,[]) (fun _ h => by simp at h)

theorem emitted (s : Model V) (c : Fire) (qs : List ScalarExecution.Proposal) (valid : Safe s qs) :
    SafeArchive s (qs.map (ScalarExecution.Proposal.written c)) := by
  intro o inLog
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp inLog
  have bound := valid q hq
  change s.baseline q.target.address ≤ (if c.root=q.target.root then max q.scalar q.frontier.endpoint else q.scalar)
  split
  · exact bound.trans (le_max_left ..)
  · exact bound

theorem fired_above (s : Model V) (y : Fire) (force : ℝ) (rows : List Offer)
    (calibrated : s.baseline y.address ≤ force) (valid : SafeArchive s rows) :
    s.baseline y.address ≤ ProxyCalendar.firedPrice y force rows := by
  induction rows with
  | nil => exact calibrated
  | cons o later ih =>
    have tail := ih (fun a ha => valid a (List.mem_cons_of_mem _ ha))
    by_cases live : ProxyCalendar.ongoing y o
    · have price := valid o (List.mem_cons_self ..)
      rw [live.1] at price
      simpa [ProxyCalendar.firedPrice,live] using le_min price tail
    · simpa [ProxyCalendar.firedPrice,live] using tail

/-- Frozen offers are checked at the original physical callback that
produced them. Every later root inherits the same archive. -/
def Valid (s : Model V) (g : Graph V ℝ≥0 Id) (src : V) (point : T → V) (book : ClosedPhysicalRoot.Book A T) :=
  Sound g src point book.physical ∧ SafeArchive s book.offers

theorem commit (s : Model V) {g : Graph V ℝ≥0 Id} {src : V} {point : T → V}
    (p : ClosedPhysicalRoot.Ports A T) (rows : GraphRows g point)
    (metric : ∀ v, IsDistance g src v (s.distance v))
    (typed : ∀ b ∈ rows.batches, ∀ r ∈ b.rows, s.Typed r)
    (cuts : A → Cut ℝ) (a : A) (key : ℝ) (book : ClosedPhysicalRoot.Book A T)
    (old : Valid s g src point book) :
    Valid s g src point (ClosedPhysicalRoot.work p rows cuts a key book).1 := by
  let f := ClosedPhysicalRoot.event p a key book.next
  let gate := ClosedPhysicalRoot.gate p cuts
  let snap := rows.passive gate f book.physical
  let front := fun y => cuts (p.destination y)
  let e : RawRetirement.Event T ℝ≥0 := ⟨[],gate f⟩
  have pass : Sound g src point snap :=
    ⟨PhysicalBusiness.raw_runs (RawRetirement.InCut e) rows.internal rows.tickets rows.actual
        rows.tickets.length book.physical.bank old.1.1,old.1.2⟩
  refine ⟨rows.sound gate (fun _ => front) f book.physical old.1,?_⟩
  intro offer recorded
  change offer ∈ ((rows.deliver f front snap).2.map (ScalarExecution.Proposal.written f))++book.offers at recorded
  rcases List.mem_append.mp recorded with now | before
  · exact emitted s f _ (typed_deliver s rows metric typed f snap pass front) _ now
  · exact old.2 _ before

theorem forest [DecidableEq A] (s : Model V) {g : Graph V ℝ≥0 Id} {src : V} {point : T → V}
    (rows : GraphRows g point) (metric : ∀ v, IsDistance g src v (s.distance v))
    (typed : ∀ b ∈ rows.batches, ∀ r ∈ b.rows, s.Typed r)
    (seeds : List Nat) (roots : List (GraphForest.Root A T)) (source : T) (atSource : point source=src) :
    Valid s g src point (GraphForest.run rows seeds roots (GraphForest.initial source)) := by
  have all (jobs : List (GraphForest.Root A T)) (book : ClosedPhysicalRoot.Book A T)
      (valid : Valid s g src point book) : Valid s g src point (GraphForest.run rows seeds jobs book) := by
    induction jobs generalizing book with
    | nil => exact valid
    | cons j rest ih =>
      by_cases active : GraphForest.rootEnabled seeds book j.ports.root
      · have h : Valid s g src point (j.run rows book) :=
          GraphForest.pass j.ports rows (commit s j.ports rows metric typed) _ id _ valid
        simpa [GraphForest.run,active] using ih (j.run rows book) h
      · simpa [GraphForest.run,active] using ih book valid
  exact all roots _ ⟨PhysicalBusiness.initial_sound g src point source atSource,fun _ h => by contradiction⟩

/-- The vertical coordinate in a station's certificate metric. -/
def Model.shift (s : Model V) (i : Nat) : ℝ :=
  match s.kind i with
  | .hard => 0
  | .firstGroup => -s.envelope i
  | .early => -16*s.beta i
  | .late => 16*s.beta i

theorem Model.project (s : Model V) (i : Nat) (hard : s.kind i=.hard → s.host i=s.vertex i) :
    s.baseline i = (s.distance (s.host i):ℝ)+s.shift i := by
  cases k : s.kind i with
  | hard => simp [Model.baseline,Model.shift,k,hard k]
  | firstGroup | early | late => simp [Model.baseline,Model.shift,k,sub_eq_add_neg]

/-- A certificate edge with a real original walk between the hosts and
enough vertical length transfers the lower baseline. Iterating gives the
administrative force bound along any finite such certificate path. -/
theorem certificate (s : Model V) {g : Graph V ℝ≥0 Id} {src : V}
    (metric : ∀ v, IsDistance g src v (s.distance v)) (i j : Nat)
    (hardI : s.kind i=.hard → s.host i=s.vertex i) (hardJ : s.kind j=.hard → s.host j=s.vertex j)
    (w : ℝ≥0) (walk : OriginalWalk g (s.host i) (s.host j) w)
    (vertical : ℝ) (rise : s.shift j ≤ s.shift i + vertical)
    (base : ℝ) (known : s.baseline i ≤ base) :
    s.baseline j ≤ base + (w:ℝ) + vertical := by
  have dist := (metric (s.host j)).2 _ ((metric (s.host i)).1.append walk)
  have real : (s.distance (s.host j):ℝ) ≤ (s.distance (s.host i):ℝ) + (w:ℝ) := by exact_mod_cast dist
  rw [s.project i hardI] at known
  rw [s.project j hardJ]
  linarith

/-- The first external high J's direct physical writer is strictly
earlier than J whenever the paid LCA margin obeys the displayed bounds.
This comparison uses the true receiver lower baseline, even if J has an
unrelated earlier scalar offer. -/
theorem first_high_gap (d D r e B movement before : ℝ) (positive : 0<r)
    (high : d+r/64<D) (budget : e≤r/8) (envelope : B≤r/64)
    (move : movement≤r/8) (paid : before≤d-r+e+movement) :
    before<D-B := by linarith

end UndirectedSSSP.RoleBaselines
