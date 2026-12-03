import GraphForest

/-! Archive the cut map and spatial spine at every successful callback of
`GraphForest.run`. Each record takes the sample already emitted by `work`.
The executor keeps the existing probes, offers, and root activation rule. -/

noncomputable section

namespace UndirectedSSSP.RecordedCalendar

open scoped NNReal
open NativeCuts (Clock Cut)
open ProxyCalendar (Fire)
open ClosedPhysicalRoot (Book Ports)
open PhysicalBusiness (Body GraphRows)
open OriginalOutput (Graph)
open WindowExhaustion (Machine Sites Sweep Offer Probe)

local instance : Clock ℝ := ProxyCalendar.realClock

variable {A T V Id : Type*} [DecidableEq A] [DecidableEq T]
variable {g : Graph V ℝ≥0 Id} {point : T → V}

structure Cell where
  lower : ℝ
  upper : ℝ
  final : Bool

def Cell.right (cell : Cell) : Cut ℝ := ⟨cell.upper, cell.final⟩
def Cell.left (cell : Cell) : Cut ℝ := ⟨cell.lower, false⟩
def Cell.contains (cell : Cell) (key : ℝ) : Prop :=
  cell.lower ≤ key ∧ WindowExhaustion.Ready cell.upper key cell.final

inductive Side where
  | left
  | right

/-- The two child address sets and actual shared boundaries of a spatial
split on the observer's path. `observer` is the child visited by the probe. -/
structure Frame (A : Type*) where
  left : Sites A
  right : Sites A
  observer : Side
  cell : Cell

def Frame.stays (frame : Frame A) (address : A) : Prop :=
  match frame.observer with
  | .left => frame.left.Owns address
  | .right => frame.right.Owns address

def Frame.boundary (frame : Frame A) : Cut ℝ :=
  match frame.observer with
  | .left => frame.cell.left
  | .right => frame.cell.right

def Frame.lift (frame : Frame A) (inner : A → Cut ℝ) (address : A) : Cut ℝ := by
  classical
  exact if frame.stays address then inner address else frame.boundary

/-- Innermost frame first. Each extension is one cons cell; the ancestors
are shared by all descendants and by the archived observations. -/
def lookup : List (Frame A) → (A → Cut ℝ) → A → Cut ℝ
  | [], inner => inner
  | frame :: tail, inner => lookup tail (frame.lift inner)

structure Observation (A T : Type*) where
  ports : Ports A T
  address : A
  fire : Fire
  before : Body T
  snapshot : Body T
  cuts : A → Cut ℝ
  cell : Cell
  spine : List (Frame A)

structure Log (A T : Type*) where
  book : Book A T
  observations : List (Observation A T)

/-- This action uses one invocation of `work` and a head read of its
nonempty sample list. The functions and list spine are retained by
reference, with no per-address queries or traversal here. -/
def work (p : Ports A T) (rows : GraphRows g point) (cuts : A → Cut ℝ)
    (cell : Cell) (spine : List (Frame A)) (a : A) (z : ℝ) (current : Log A T) :
    Log A T × List (Offer A) :=
  let result := ClosedPhysicalRoot.work p rows cuts a z current.book
  let sample := result.1.samples.head (by simp [result, ClosedPhysicalRoot.work])
  let record : Observation A T := ⟨p, a, sample.1, current.book.physical, sample.2, cuts, cell, spine⟩
  (⟨result.1, record :: current.observations⟩, result.2)

def project (m : Machine A (Log A T)) : Machine A (Book A T) :=
  ⟨m.body.book, m.key, m.reached, m.finished⟩

omit [DecidableEq T] in
@[simp] theorem project_update (m : Machine A (Log A T)) (o : Offer A) :
    project (WindowExhaustion.update m o) = WindowExhaustion.update (project m) o := rfl

omit [DecidableEq T] in
theorem project_updates (offers : List (Offer A)) (m : Machine A (Log A T)) :
    project (offers.foldl WindowExhaustion.update m) = offers.foldl WindowExhaustion.update (project m) := by
  induction offers generalizing m with
  | nil => rfl
  | cons first rest ih => rw [List.foldl_cons, ih, project_update, List.foldl_cons]

theorem project_probe (p : Ports A T) (rows : GraphRows g point) (cuts : A → Cut ℝ)
    (cell : Cell) (spine : List (Frame A)) (action : Probe A) (m : Machine A (Log A T)) :
    project (WindowExhaustion.probe (work p rows cuts cell spine) action m) =
      WindowExhaustion.probe (ClosedPhysicalRoot.work p rows cuts) action (project m) := by
  classical
  unfold WindowExhaustion.probe
  change (project (if m.finished action.address then m else _)) =
    (if m.finished action.address then project m else _)
  split
  · rfl
  · have tests : (action.lo ≤ (project m).key action.address ∧
        WindowExhaustion.Ready action.hi ((project m).key action.address) action.closed) ↔
        (action.lo ≤ m.key action.address ∧ WindowExhaustion.Ready action.hi (m.key action.address) action.closed) :=
      Iff.rfl
    split
    · rename_i ready
      rw [ite_eq_left (tests.mpr ready), project_updates]
      rfl
    · rename_i rejected
      rw [ite_eq_right (fun h => rejected (tests.mp h))]
      rfl

/-- Follow the literal spatial and temporal branches of the original sweep.
The cut closure follows the original recursion. `spine` records the same
spatial decisions for later LCA lookup. -/
def execute (p : Ports A T) (rows : GraphRows g point) :
    {sites : Sites A} → {lo hi : ℝ} → {closed : Bool} → Sweep A sites lo hi closed →
    ((A → Cut ℝ) → A → Cut ℝ) → List (Frame A) → Machine A (Log A T) → Machine A (Log A T)
  | _, lo, hi, closed, .leaf a .., lift, spine, m =>
    let cell : Cell := ⟨lo, hi, closed⟩
    WindowExhaustion.probe (work p rows (lift (fun _ => cell.right)) cell spine) ⟨a,lo,hi,closed⟩ m
  | .children ls rs, lo, hi, closed, .children l r, lift, spine, m =>
    let left : Frame A := ⟨ls, rs, .left, ⟨lo,hi,closed⟩⟩
    let right : Frame A := ⟨ls, rs, .right, ⟨lo,hi,closed⟩⟩
    let mid := execute p rows l (fun sub => lift (left.lift sub)) (left :: spine) m
    execute p rows r (fun sub => lift (right.lift sub)) (right :: spine) mid
  | _, _, _, _, .cut l r, lift, spine, m =>
    execute p rows r lift spine (execute p rows l lift spine m)

private theorem execute_cut (p : Ports A T) (rows : GraphRows g point)
    {sites : Sites A} {lo mid hi : ℝ} {closed : Bool} (left : Sweep A sites lo mid false)
    (right : Sweep A sites mid hi closed) (lift : (A → Cut ℝ) → A → Cut ℝ)
    (spine : List (Frame A)) (m : Machine A (Log A T)) :
    execute p rows (.cut left right) lift spine m = execute p rows right lift spine (execute p rows left lift spine m) := by
  cases sites <;> rfl

theorem project_execute (p : Ports A T) (rows : GraphRows g point)
    {sites : Sites A} {lo hi : ℝ} {closed : Bool} (plan : Sweep A sites lo hi closed)
    (lift : (A → Cut ℝ) → A → Cut ℝ) (spine : List (Frame A)) (m : Machine A (Log A T)) :
    project (execute p rows plan lift spine m) = ClosedPhysicalRoot.execute p rows plan lift (project m) := by
  classical
  induction plan generalizing lift spine m with
  | leaf => exact project_probe p rows ..
  | @children ls rs lo hi closed l r il ir =>
    change project (execute p rows r _ _ (execute p rows l _ _ m)) =
      ClosedPhysicalRoot.execute p rows r _ (ClosedPhysicalRoot.execute p rows l _ (project m))
    rw [ir, il]
    rfl
  | @cut sites lo mid hi closed l r il ir =>
    have step : execute p rows (.cut l r) lift spine m =
        execute p rows r lift spine (execute p rows l lift spine m) := by cases sites <;> rfl
    have original : ClosedPhysicalRoot.execute p rows (.cut l r) lift (project m) =
        ClosedPhysicalRoot.execute p rows r lift (ClosedPhysicalRoot.execute p rows l lift (project m)) := by
      cases sites <;> rfl
    rw [step, ir, il, original]

def runRoot (root : GraphForest.Root A T) (rows : GraphRows g point) (state : Log A T) : Log A T :=
  let book := state.book
  let m : Machine A (Log A T) := ⟨state,root.initialKey book,fun _ => root.opening book,fun _ => false⟩
  let plan := WindowExhaustion.grid root.sites root.width (root.cap book) root.positive
    (WindowExhaustion.scanAll root.sites) (root.capacity book) (root.opening book) (root.enough book)
  (execute root.ports rows plan id [] m).body

theorem project_root (root : GraphForest.Root A T) (rows : GraphRows g point) (state : Log A T) :
    (runRoot root rows state).book = root.run rows state.book := by
  unfold runRoot GraphForest.Root.run
  exact congrArg Machine.body (project_execute root.ports rows ..)

def run (rows : GraphRows g point) (seeds : List Nat) : List (GraphForest.Root A T) → Log A T → Log A T
  | [], state => state
  | root :: later, state =>
    if GraphForest.rootEnabled seeds state.book root.ports.root then run rows seeds later (runRoot root rows state)
    else run rows seeds later state

def initial (source : T) : Log A T := ⟨GraphForest.initial source, []⟩

theorem project_run (rows : GraphRows g point) (seeds : List Nat) (roots : List (GraphForest.Root A T))
    (state : Log A T) : (run rows seeds roots state).book = GraphForest.run rows seeds roots state.book := by
  induction roots generalizing state with
  | nil => rfl
  | cons root later ih =>
    by_cases on : GraphForest.rootEnabled seeds state.book root.ports.root = true
    · simp only [run, GraphForest.run, ite_eq_left on, ih, project_root]
    · simp only [run, GraphForest.run, ite_eq_right on, ih]


omit [DecidableEq T] in
private theorem updates_body (offers : List (Offer A)) (m : Machine A (Log A T)) :
    (offers.foldl WindowExhaustion.update m).body = m.body := by
  induction offers generalizing m with
  | nil => rfl
  | cons first rest ih => exact ih (WindowExhaustion.update m first)

private theorem probe_keeps {P : Log A T → Prop} (p : Ports A T) (rows : GraphRows g point)
    (cuts : A → Cut ℝ) (cell : Cell) (spine : List (Frame A)) (a : A) (m : Machine A (Log A T))
    (prior : P m.body) (step : ∀ z, cell.contains z → P (work p rows cuts cell spine a z m.body).1) :
    P (WindowExhaustion.probe (work p rows cuts cell spine) ⟨a,cell.lower,cell.upper,cell.final⟩ m).body := by
  unfold WindowExhaustion.probe
  split
  · exact prior
  · split
    · rename_i h
      rw [updates_body]
      exact step _ h
    · exact prior

private theorem execute_keeps {P : Log A T → Prop} (p : Ports A T) (rows : GraphRows g point)
    (step : ∀ cuts cell spine a z book, cell.contains z → P book → P (work p rows cuts cell spine a z book).1)
    {sites : Sites A} {lo hi : ℝ} {closed : Bool} (plan : Sweep A sites lo hi closed)
    (lift : (A → Cut ℝ) → A → Cut ℝ) (spine : List (Frame A)) (m : Machine A (Log A T))
    (prior : P m.body) : P (execute p rows plan lift spine m).body := by
  induction plan generalizing lift spine m with
  | leaf => exact probe_keeps p rows _ _ _ _ _ prior (fun z h => step _ _ _ _ z _ h prior)
  | children l r il ir =>
    change P (execute p rows r _ _ (execute p rows l _ _ m)).body
    exact ir _ _ _ (il _ _ _ prior)
  | @cut sites lo mid hi closed l r il ir =>
    have go : execute p rows (.cut l r) lift spine m = execute p rows r lift spine (execute p rows l lift spine m) := by
      cases sites <;> rfl
    rw [go]
    exact ir lift spine _ (il lift spine m prior)

/-- The two previous archives are exactly the projections of the richer
records. There is one log entry and one serial advance per real callback. -/
structure Aligned (state : Log A T) : Prop where
  events : state.book.events = state.observations.map (fun r => (r.address,r.fire))
  samples : state.book.samples = state.observations.map (fun r => (r.fire,r.snapshot))
  count : state.observations.length = state.book.next
  fresh : ∀ r ∈ state.observations, r.fire.serial < state.book.next
  newestFirst : state.observations.Pairwise (fun first second => second.fire.serial < first.fire.serial)
  real : ∀ r ∈ state.observations, r.cell.contains r.fire.key

omit [DecidableEq A] in
private theorem aligned_work {state : Log A T} (prior : Aligned state) (p : Ports A T)
    (rows : GraphRows g point) (cuts : A → Cut ℝ) (cell : Cell) (spine : List (Frame A))
    (a : A) (z : ℝ) (inside : cell.contains z) : Aligned (work p rows cuts cell spine a z state).1 := by
  let f := ClosedPhysicalRoot.event p a z state.book.next
  let snapshot := rows.passive (ClosedPhysicalRoot.gate p cuts) f state.book.physical
  let record : Observation A T := ⟨p, a, f, state.book.physical, snapshot, cuts, cell, spine⟩
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · change (a,f) :: state.book.events = (a,f) :: state.observations.map (fun r => (r.address,r.fire))
    rw [prior.events]
  · change (f,snapshot) :: state.book.samples = (f,snapshot) :: state.observations.map (fun r => (r.fire,r.snapshot))
    rw [prior.samples]
  · change state.observations.length + 1 = state.book.next + 1
    rw [prior.count]
  · change ∀ r ∈ record :: state.observations, r.fire.serial < state.book.next + 1
    intro r seen
    rcases List.mem_cons.mp seen with rfl | old
    · exact Nat.lt_succ_self _
    · exact (prior.fresh r old).trans (Nat.lt_succ_self _)
  · change (record :: state.observations).Pairwise _
    exact List.pairwise_cons.mpr ⟨prior.fresh, prior.newestFirst⟩
  · change ∀ r ∈ record :: state.observations, r.cell.contains r.fire.key
    intro r seen
    rcases List.mem_cons.mp seen with rfl | old
    · exact inside
    · exact prior.real r old

theorem aligned_root (root : GraphForest.Root A T) (rows : GraphRows g point) (state : Log A T)
    (prior : Aligned state) : Aligned (runRoot root rows state) := by
  unfold runRoot
  exact execute_keeps (P := Aligned) root.ports rows (fun cuts cell spine a z book inside known =>
    aligned_work known root.ports rows cuts cell spine a z inside) _ id [] _ prior

theorem aligned_run (rows : GraphRows g point) (seeds : List Nat) (roots : List (GraphForest.Root A T))
    (state : Log A T) (prior : Aligned state) : Aligned (run rows seeds roots state) := by
  induction roots generalizing state with
  | nil => exact prior
  | cons root rest ih =>
    unfold run
    split
    · exact ih _ (aligned_root root rows state prior)
    · exact ih _ prior

omit [DecidableEq A] in
theorem aligned_initial (source : T) : Aligned (initial (A := A) source) := by
  constructor <;> simp [initial, GraphForest.initial]

def Log.chronological (state : Log A T) : List (Observation A T) := state.observations.reverse

omit [DecidableEq A] [DecidableEq T] in
theorem chronological_serials (state : Log A T) (h : Aligned state) :
    (state.chronological.map Observation.fire).Pairwise (fun a b => a.serial < b.serial) := by
  simpa only [Log.chronological, List.pairwise_map, List.pairwise_reverse] using h.newestFirst

theorem actual_observation (rows : GraphRows g point) (seeds : List Nat) (roots : List (GraphForest.Root A T))
    (source : T) (o : Observation A T) (seen : o ∈ (run rows seeds roots (initial source)).observations) :
    let original := GraphForest.run rows seeds roots (GraphForest.initial source)
    (o.address,o.fire) ∈ original.events ∧ (o.fire,o.snapshot) ∈ original.samples := by
  have same := project_run rows seeds roots (initial source)
  change _ = GraphForest.run rows seeds roots (GraphForest.initial source) at same
  have known := aligned_run rows seeds roots (initial source) (aligned_initial source)
  change (o.address,o.fire) ∈ (GraphForest.run rows seeds roots (GraphForest.initial source)).events ∧
    (o.fire,o.snapshot) ∈ (GraphForest.run rows seeds roots (GraphForest.initial source)).samples
  rw [← same, known.events, known.samples]
  exact ⟨List.mem_map.mpr ⟨o,seen,rfl⟩, List.mem_map.mpr ⟨o,seen,rfl⟩⟩


def Cell.Fits (cell : Cell) (width : ℝ) : Prop :=
  cell.upper ≤ cell.lower + width ∧ (cell.final = true → cell.upper < cell.lower + width)

/-- A closed terminal singleton keeps the nominal root width, while its
recorded actual right cut remains at the permanent cap. -/
def Cell.slice (cell : Cell) (width : ℝ) (fit : cell.Fits width) : NativeCuts.Slice ℝ where
  nominal := cell.lower
  width := width
  lower := cell.lower
  rightCut := cell.right
  start_le := le_refl _
  right_le := fit.1
  closed_before_end := fun closed => not_le.mpr (fit.2 closed)

theorem Cell.native_contains {cell : Cell} {width : ℝ} (fit : cell.Fits width) {key : ℝ}
    (seen : cell.contains key) : (cell.slice width fit).Contains key := by
  change cell.lower ≤ key ∧ cell.right.Admits key
  refine ⟨seen.1, ?_⟩
  have h := seen.2
  cases final : cell.final <;> simpa [Cell.right, NativeCuts.Cut.Admits, WindowExhaustion.Ready, final, not_le] using h

/-- These facts recover the exact local spatial split data and nominal box
of the existing sweep. That sweep subdivides time at the root and scans
its full `Sites` tree in each box, so every spatial frame uses the same box. -/
structure Geometry (root : GraphForest.Root A T) (o : Observation A T) : Prop where
  ports : o.ports = root.ports
  owned : root.sites.Owns o.address
  fits : o.cell.Fits root.width
  replay : o.cuts = lookup o.spine (fun _ => o.cell.right)
  frames : ∀ f ∈ o.spine, f.stays o.address ∧ f.cell = o.cell

private theorem scan_geometry (root : GraphForest.Root A T) (rows : GraphRows g point)
    {P : Observation A T → Prop} (accept : ∀ o, Geometry root o → P o)
    (sites : Sites A) (cell : Cell) (fit : cell.Fits root.width)
    (lift : (A → Cut ℝ) → A → Cut ℝ) (spine : List (Frame A))
    (cutMap : lift = lookup spine) (owner : ∀ a, sites.Owns a → root.sites.Owns a)
    (frames : ∀ a, sites.Owns a → ∀ f ∈ spine, f.stays a ∧ f.cell = cell)
    (m : Machine A (Log A T)) (prior : ∀ o ∈ m.body.observations, P o) :
    ∀ o ∈ (execute root.ports rows (WindowExhaustion.scanAll sites cell.lower cell.upper cell.final) lift spine m).body.observations,
      P o := by
  induction sites generalizing lift spine m with
  | leaf a =>
    apply probe_keeps (P := fun state => ∀ o ∈ state.observations, P o) root.ports rows _ cell spine a m prior
    intro z inside o seen
    let f := ClosedPhysicalRoot.event root.ports a z m.body.book.next
    let snap := rows.passive (ClosedPhysicalRoot.gate root.ports (lift (fun _ => cell.right))) f m.body.book.physical
    let row : Observation A T := ⟨root.ports, a, f, m.body.book.physical, snap, lift (fun _ => cell.right), cell, spine⟩
    change o ∈ row :: m.body.observations at seen
    rcases List.mem_cons.mp seen with rfl | old
    · exact accept _ ⟨rfl, owner _ rfl, fit, congrFun cutMap _, frames _ rfl⟩
    · exact prior _ old
  | children left right il ir =>
    let lf : Frame A := ⟨left, right, .left, cell⟩
    let rf : Frame A := ⟨left, right, .right, cell⟩
    let ll := fun sub => lift (lf.lift sub)
    let rr := fun sub => lift (rf.lift sub)
    have cutLeft : ll = lookup (lf :: spine) := by rw [show ll = fun sub => lift (lf.lift sub) from rfl, cutMap]; rfl
    have cutRight : rr = lookup (rf :: spine) := by rw [show rr = fun sub => lift (rf.lift sub) from rfl, cutMap]; rfl
    have framesLeft (a : A) (on : left.Owns a) (f : Frame A) (mem : f ∈ lf :: spine) :
        f.stays a ∧ f.cell = cell := by
      rcases List.mem_cons.mp mem with rfl | tail
      · exact ⟨on,rfl⟩
      · exact frames a (.inl on) f tail
    have framesRight (a : A) (on : right.Owns a) (f : Frame A) (mem : f ∈ rf :: spine) :
        f.stays a ∧ f.cell = cell := by
      rcases List.mem_cons.mp mem with rfl | tail
      · exact ⟨on,rfl⟩
      · exact frames a (.inr on) f tail
    have mid := il ll (lf :: spine) cutLeft (fun a h => owner a (.inl h)) framesLeft m prior
    exact ir rr (rf :: spine) cutRight (fun a h => owner a (.inr h)) framesRight _ mid

private theorem grid_geometry (root : GraphForest.Root A T) (rows : GraphRows g point)
    {P : Observation A T → Prop} (accept : ∀ o, Geometry root o → P o)
    (cap : ℝ) (fuel : Nat) (lo : ℝ) (bound : cap ≤ lo + (fuel : ℝ) * root.width)
    (m : Machine A (Log A T)) (prior : ∀ o ∈ m.body.observations, P o) :
    ∀ o ∈ (execute root.ports rows
      (WindowExhaustion.grid root.sites root.width cap root.positive (WindowExhaustion.scanAll root.sites) fuel lo bound)
      id [] m).body.observations, P o := by
  classical
  have scan (b : Cell) (fit : b.Fits root.width) (m : Machine A (Log A T))
      (known : ∀ o ∈ m.body.observations, P o) :=
    scan_geometry root rows accept root.sites b fit id [] rfl (fun _ h => h) (by simp) m known
  induction fuel generalizing lo m with
  | zero =>
    have le : cap ≤ lo := by simpa using bound
    have lt : cap < lo + root.width := by linarith [root.positive]
    exact scan ⟨lo,cap,true⟩ ⟨lt.le, fun _ => lt⟩ m prior
  | succ fuel ih =>
    by_cases terminal : cap < lo + root.width
    · simpa [WindowExhaustion.grid, terminal] using scan ⟨lo,cap,true⟩ ⟨terminal.le, fun _ => terminal⟩ m prior
    · have rest : cap ≤ lo + root.width + (fuel : ℝ) * root.width := by
        push_cast at bound
        linarith
      let first := WindowExhaustion.scanAll root.sites lo (lo + root.width) false
      let later := WindowExhaustion.grid root.sites root.width cap root.positive
        (WindowExhaustion.scanAll root.sites) fuel (lo + root.width) rest
      have mid := scan ⟨lo,lo + root.width,false⟩ ⟨le_refl _, by simp⟩ m prior
      have go : WindowExhaustion.grid root.sites root.width cap root.positive
          (WindowExhaustion.scanAll root.sites) (fuel+1) lo bound = .cut first later := by
        simp [WindowExhaustion.grid, terminal, first, later]
      rw [go]
      rw [execute_cut]
      exact ih _ rest _ mid

theorem geometry_root (root : GraphForest.Root A T) (rows : GraphRows g point) (state : Log A T) :
    ∀ o ∈ (runRoot root rows state).observations, o ∈ state.observations ∨ Geometry root o := by
  unfold runRoot
  exact grid_geometry (P := fun o => o ∈ state.observations ∨ Geometry root o) root rows
    (fun _ h => .inr h) _ _ _ _ _ (fun _ h => .inl h)

theorem geometry_run (rows : GraphRows g point) (seeds : List Nat) (roots : List (GraphForest.Root A T))
    (state : Log A T) :
    ∀ o ∈ (run rows seeds roots state).observations,
      o ∈ state.observations ∨ ∃ root ∈ roots, Geometry root o := by
  induction roots generalizing state with
  | nil => exact fun _ h => .inl h
  | cons root rest ih =>
    unfold run
    split
    · intro o h
      rcases ih (runRoot root rows state) o h with earlier | ⟨j,hj,geo⟩
      · rcases geometry_root root rows state o earlier with before | geo
        · exact .inl before
        · exact .inr ⟨root,List.mem_cons_self ..,geo⟩
      · exact .inr ⟨j,List.mem_cons_of_mem _ hj,geo⟩
    · intro o h
      rcases ih state o h with before | ⟨j,hj,geo⟩
      · exact .inl before
      · exact .inr ⟨j,List.mem_cons_of_mem _ hj,geo⟩


/-- Return the outermost ancestor where the target is outside the chosen
child. It is the observer/target LCA when the root's child sets are disjoint
and the target belongs to the root. The root's proxy lookup can recover this
frame from the shared path, with no enumeration of target addresses. -/
def separatingFrame : List (Frame A) → A → Option (Frame A)
  | [], _ => none
  | frame :: up, target => by
    classical
    exact (separatingFrame up target).orElse (fun _ => if frame.stays target then none else some frame)

omit [DecidableEq A] [DecidableEq T] in
theorem lookup_separating (spine : List (Frame A)) (inner : A → Cut ℝ) (target : A) :
    lookup spine inner target =
      ((separatingFrame spine target).map Frame.boundary).getD (inner target) := by
  classical
  induction spine generalizing inner with
  | nil => rfl
  | cons f up ih =>
    rw [lookup, ih]
    simp only [separatingFrame]
    cases h : separatingFrame up target
    · by_cases same : f.stays target <;> simp [Frame.lift,same]
    · rfl

omit [DecidableEq A] [DecidableEq T] in
theorem separating_in {spine : List (Frame A)} {target : A} {frame : Frame A}
    (found : separatingFrame spine target = some frame) : frame ∈ spine ∧ ¬ frame.stays target := by
  classical
  induction spine with
  | nil => contradiction
  | cons head up ih =>
    unfold separatingFrame at found
    cases h : separatingFrame up target with
    | some outer =>
      simp only [h, Option.orElse_some, Option.some.injEq] at found
      subst outer
      exact ⟨List.mem_cons_of_mem _ (ih h).1, (ih h).2⟩
    | none =>
      simp only [h, Option.orElse_none] at found
      split at found
      · contradiction
      · cases Option.some.inj found
        exact ⟨List.mem_cons_self .., ‹¬ frame.stays target›⟩

def Frame.targetEarlier (frame : Frame A) : Bool :=
  match frame.observer with
  | .left => false
  | .right => true

def Observation.targetEarlier (o : Observation A T) (a : A) : Bool :=
  ((separatingFrame o.spine a).map Frame.targetEarlier).getD true

omit [DecidableEq A] [DecidableEq T] in
/-- The archived cut is the exact tagged side of the observer's enclosing
nominal cell, including equality when the cell is closed at its cap. -/
theorem Geometry.tagged {root : GraphForest.Root A T} {o : Observation A T}
    (geo : Geometry root o) (a : A) :
    o.cuts a = (o.cell.slice root.width geo.fits).admission (o.targetEarlier a) := by
  rw [geo.replay, lookup_separating]
  unfold Observation.targetEarlier
  cases sep : separatingFrame o.spine a with
  | none => rfl
  | some frame =>
    have cell := (geo.frames frame (separating_in sep).1).2
    cases h : frame.observer <;>
      simp [Frame.boundary, Frame.targetEarlier, Cell.slice, NativeCuts.Slice.admission, h, cell, Cell.left]

omit [DecidableEq A] [DecidableEq T] in
/-- Numerical clearance at the recorded LCA gives admission into the
literal archived gate. Calling code can use the concrete root-wide width
for the current reference executor. -/
theorem Geometry.admits {root : GraphForest.Root A T} {o : Observation A T}
    (geo : Geometry root o) (real : o.cell.contains o.fire.key) {i : T} {price : ℝ≥0}
    (due : o.ports.ticketRoot i < o.ports.root ∨
      (o.ports.ticketRoot i = o.ports.root ∧ o.ports.adjust i price +
        (if o.targetEarlier (o.ports.ticket i) then 0 else root.width) ≤ o.fire.key)) :
    ClosedPhysicalRoot.gate o.ports o.cuts o.fire i price = true := by
  classical
  unfold ClosedPhysicalRoot.gate
  apply decide_eq_true
  rcases due with previous | ⟨here, paid⟩
  · exact .inl previous
  · refine .inr ⟨here, ?_⟩
    rw [geo.tagged]
    exact NativeCuts.deadline _ (Cell.native_contains geo.fits real) _ paid


omit [DecidableEq A] [DecidableEq T] in
theorem Geometry.cut_bounds {root : GraphForest.Root A T} {o : Observation A T}
    (geo : Geometry root o) (real : o.cell.contains o.fire.key) (a : A) :
    o.cell.left.Included (o.cuts a) ∧ (o.cuts a).Included o.cell.right := by
  have included : o.cell.left.Included o.cell.right :=
    ProxyCalendar.ObservedForest.sliceOrdered (o.cell.slice root.width geo.fits) (Cell.native_contains geo.fits real)
  rw [geo.tagged]
  cases h : o.targetEarlier a with
  | false => exact ⟨NativeCuts.Cut.inc_refl _, included⟩
  | true => exact ⟨included, NativeCuts.Cut.inc_refl _⟩

omit [DecidableEq A] [DecidableEq T] in
/-- Exact transitive admission in the observed frame. A move from the
open left cut to the right cut needs the shared nominal width. -/
theorem Geometry.predecessor {root : GraphForest.Root A T} {o : Observation A T}
    (geo : Geometry root o) (real : o.cell.contains o.fire.key) (x y : A) {src dst : ℝ}
    (paid : src + (if o.targetEarlier x = false ∧ o.targetEarlier y = true then root.width else 0) ≤ dst)
    (due : (o.cuts y).Admits dst) : (o.cuts x).Admits src := by
  have inside := Cell.native_contains geo.fits real
  cases fromSide : o.targetEarlier x <;> cases toSide : o.targetEarlier y
  · have equal : o.cuts x = o.cuts y := by rw [geo.tagged x, geo.tagged y, fromSide, toSide]
    have price : src ≤ dst := by simpa [fromSide,toSide] using paid
    exact NativeCuts.predecessor_admission (.outside price equal) due
  · have price : src + root.width ≤ dst := by simpa [fromSide,toSide] using paid
    exact NativeCuts.predecessor_admission (ProxyCalendar.ObservedForest.backward_view (o.cell.slice root.width geo.fits) inside
      (geo.cut_bounds real x).1 (geo.cut_bounds real y).2 price) due
  · have price : src ≤ dst := by simpa [fromSide,toSide] using paid
    have targetIn : (o.cuts y).Included (o.cuts x) := by
      rw [geo.tagged x, fromSide]
      exact (geo.cut_bounds real y).2
    exact NativeCuts.predecessor_admission (.ordered price targetIn) due
  · have equal : o.cuts x = o.cuts y := by rw [geo.tagged x, geo.tagged y, fromSide, toSide]
    have price : src ≤ dst := by simpa [fromSide,toSide] using paid
    exact NativeCuts.predecessor_admission (.outside price equal) due


/-- The archived gate is the gate actually used on the recorded pre-callback
body to produce the post-passive sample, with the same callback template and
serial. -/
def NativeRecord (rows : GraphRows g point) (o : Observation A T) : Prop :=
  o.fire = ClosedPhysicalRoot.event o.ports o.address o.fire.key o.fire.serial ∧
  o.snapshot = rows.passive (ClosedPhysicalRoot.gate o.ports o.cuts) o.fire o.before

private theorem native_root (root : GraphForest.Root A T) (rows : GraphRows g point) (state : Log A T)
    (prior : ∀ o ∈ state.observations, NativeRecord rows o) :
    ∀ o ∈ (runRoot root rows state).observations, NativeRecord rows o := by
  unfold runRoot
  apply execute_keeps (P := fun state => ∀ o ∈ state.observations, NativeRecord rows o) root.ports rows
  · intro cuts cell spine a z book _ known o seen
    let f := ClosedPhysicalRoot.event root.ports a z book.book.next
    let snap := rows.passive (ClosedPhysicalRoot.gate root.ports cuts) f book.book.physical
    let row : Observation A T := ⟨root.ports, a, f, book.book.physical, snap, cuts, cell, spine⟩
    change o ∈ row :: book.observations at seen
    rcases List.mem_cons.mp seen with rfl | past
    · exact ⟨rfl,rfl⟩
    · exact known _ past
  · exact prior

theorem native_run (rows : GraphRows g point) (seeds : List Nat) (roots : List (GraphForest.Root A T))
    (state : Log A T) (prior : ∀ o ∈ state.observations, NativeRecord rows o) :
    ∀ o ∈ (run rows seeds roots state).observations, NativeRecord rows o := by
  induction roots generalizing state with
  | nil => exact prior
  | cons j js ih =>
    unfold run
    split
    · exact ih _ (native_root j rows state prior)
    · exact ih state prior

theorem verified_observation (rows : GraphRows g point) (seeds : List Nat) (roots : List (GraphForest.Root A T))
    (source : T) {o : Observation A T} (seen : o ∈ (run rows seeds roots (initial source)).observations) :
    NativeRecord rows o ∧ o.cell.contains o.fire.key ∧ ∃ root ∈ roots, Geometry root o := by
  refine ⟨native_run rows seeds roots (initial source) (by simp [initial]) o seen, ?_, ?_⟩
  · exact (aligned_run rows seeds roots (initial source) (aligned_initial source)).real o seen
  · exact (geometry_run rows seeds roots (initial source) o seen).resolve_left (by simp [initial])


/-- Distinct static children must not share a registered handle for that
handle's cuts to be chronological. -/
def Separate : Sites A → Prop
  | .leaf _ => True
  | .children left right =>
    (∀ a, left.Owns a → ¬ right.Owns a) ∧ Separate left ∧ Separate right

/-- The prefix of new callback records in chronological order, with the
native cut-interval proof for the queried handle. -/
def CutTrace (before after : Log A T) (target : A) (lo hi : Cut ℝ) : Prop :=
  ∃ fresh : List (Observation A T), after.observations = fresh.reverse ++ before.observations ∧
    NativeCuts.Occurrences lo hi (fresh.map (fun o => o.cuts target))

omit [DecidableEq A] [DecidableEq T] in
private theorem CutTrace.sequence {before middle after : Log A T} {a : A} {lo x y hi : Cut ℝ}
    (first : CutTrace before middle a lo x) (separate : x.Included y)
    (later : CutTrace middle after a y hi) : CutTrace before after a lo hi := by
  obtain ⟨early,he,oe⟩ := first
  obtain ⟨late,hl,ol⟩ := later
  refine ⟨early ++ late, ?_, ?_⟩
  · rw [hl,he,List.reverse_append,List.append_assoc]
  · rw [List.map_append]
    exact .sequence oe separate ol

omit [DecidableEq A] [DecidableEq T] in
private theorem Cell.included (cell : Cell) (order : cell.lower ≤ cell.upper) :
    cell.left.Included cell.right := by
  intro z below
  have hz : z < cell.lower := lt_of_not_ge below
  cases final : cell.final <;> simp [Cell.right, NativeCuts.Cut.Admits, final, not_le,
    (hz.trans_le order), (hz.trans_le order).le]

private theorem probe_cutTrace (p : Ports A T) (rows : GraphRows g point)
    (cuts : A → Cut ℝ) (cell : Cell) (spine : List (Frame A)) (a : A) (m : Machine A (Log A T))
    (destination : A) (lo hi : Cut ℝ) (h₁ : lo.Included (cuts destination)) (h₂ : (cuts destination).Included hi) :
    CutTrace m.body (WindowExhaustion.probe (work p rows cuts cell spine) ⟨a,cell.lower,cell.upper,cell.final⟩ m).body
      destination lo hi := by
  unfold WindowExhaustion.probe
  split
  · exact ⟨[],rfl,.silent (h₁.inc_trans h₂)⟩
  · split
    · rw [updates_body]
      let z := m.key a
      let f := ClosedPhysicalRoot.event p a z m.body.book.next
      let snap := rows.passive (ClosedPhysicalRoot.gate p cuts) f m.body.book.physical
      let o : Observation A T := ⟨p, a, f, m.body.book.physical, snap, cuts, cell, spine⟩
      exact ⟨[o],rfl,.nested h₁ (.observed _) h₂⟩
    · exact ⟨[],rfl,.silent (h₁.inc_trans h₂)⟩

private inductive CutMode where
  | live
  | fixed (cut : Cut ℝ)

private def CutMode.read : CutMode → Cut ℝ → Cut ℝ
  | .live, c => c
  | .fixed c, _ => c

private theorem CutMode.included (mode : CutMode) {x y : Cut ℝ} (h : x.Included y) :
    (mode.read x).Included (mode.read y) := by
  cases mode with
  | live => exact h
  | fixed c => exact c.inc_refl

private theorem scan_cutTrace (p : Ports A T) (rows : GraphRows g point) (target : A)
    (sites : Sites A) (disjoint : Separate sites) (cell : Cell) (order : cell.lower ≤ cell.upper)
    (lift : (A → Cut ℝ) → A → Cut ℝ) (spine : List (Frame A)) (mode : CutMode)
    (behavior : ∀ inner, lift inner target = mode.read (inner target)) (m : Machine A (Log A T)) :
    CutTrace m.body (execute p rows (WindowExhaustion.scanAll sites cell.lower cell.upper cell.final) lift spine m).body
      target (mode.read cell.left) (mode.read cell.right) := by
  classical
  induction sites generalizing lift spine mode m with
  | leaf a =>
    apply probe_cutTrace p rows _ cell spine a m
    · rw [behavior]
      exact mode.included (cell.included order)
    · rw [behavior]
      exact NativeCuts.Cut.inc_refl _
  | children l r il ir =>
    let lf : Frame A := ⟨l, r, .left, cell⟩
    let rf : Frame A := ⟨l, r, .right, cell⟩
    let leftLift := fun inner => lift (lf.lift inner)
    let rightLift := fun inner => lift (rf.lift inner)
    let leftMode := if l.Owns target then mode else CutMode.fixed (mode.read cell.left)
    let rightMode := if r.Owns target then mode else CutMode.fixed (mode.read cell.right)
    have leftBehavior (inner : A → Cut ℝ) : leftLift inner target = leftMode.read (inner target) := by
      change lift (lf.lift inner) target = _
      rw [behavior]
      by_cases h : l.Owns target <;> simp [Frame.lift, Frame.stays, Frame.boundary, lf, leftMode, h, CutMode.read]
    have rightBehavior (inner : A → Cut ℝ) : rightLift inner target = rightMode.read (inner target) := by
      change lift (rf.lift inner) target = _
      rw [behavior]
      by_cases h : r.Owns target <;> simp [Frame.lift, Frame.stays, Frame.boundary, rf, rightMode, h, CutMode.read]
    have starts : leftMode.read cell.left = mode.read cell.left := by
      by_cases owns : l.Owns target <;> simp [leftMode, owns, CutMode.read]
    have ends : rightMode.read cell.right = mode.read cell.right := by
      by_cases owns : r.Owns target <;> simp [rightMode, owns, CutMode.read]
    have bridge : (leftMode.read cell.right).Included (rightMode.read cell.left) := by
      by_cases hl : l.Owns target
      · have hr := disjoint.1 target hl
        simp only [leftMode, rightMode, ite_eq_left hl, ite_eq_right hr, CutMode.read]
        exact NativeCuts.Cut.inc_refl _
      · by_cases hr : r.Owns target
        · simp only [leftMode, rightMode, ite_eq_right hl, ite_eq_left hr, CutMode.read]
          exact NativeCuts.Cut.inc_refl _
        · simp only [leftMode, rightMode, ite_eq_right hl, ite_eq_right hr, CutMode.read]
          exact mode.included (cell.included order)
    have left := il disjoint.2.1 leftLift (lf :: spine) leftMode leftBehavior m
    have right := ir disjoint.2.2 rightLift (rf :: spine) rightMode rightBehavior
      (execute p rows (WindowExhaustion.scanAll l cell.lower cell.upper cell.final) leftLift (lf :: spine) m)
    rw [← starts, ← ends]
    exact left.sequence bridge right

private theorem grid_cutTrace (root : GraphForest.Root A T) (rows : GraphRows g point) (target : A)
    (disjoint : Separate root.sites) (cap : ℝ) (fuel : Nat) (lo : ℝ)
    (bound : cap ≤ lo + (fuel : ℝ) * root.width) (earlier : lo ≤ cap) (m : Machine A (Log A T)) :
    CutTrace m.body (execute root.ports rows
      (WindowExhaustion.grid root.sites root.width cap root.positive (WindowExhaustion.scanAll root.sites) fuel lo bound)
      id [] m).body target ⟨lo,false⟩ ⟨cap,true⟩ := by
  classical
  have scan (cell : Cell) (order : cell.lower ≤ cell.upper) (m : Machine A (Log A T)) :=
    scan_cutTrace root.ports rows target root.sites disjoint cell order id [] CutMode.live (fun _ => rfl) m
  induction fuel generalizing lo m with
  | zero => exact scan ⟨lo,cap,true⟩ earlier m
  | succ fuel ih =>
    by_cases terminal : cap < lo + root.width
    · simpa [WindowExhaustion.grid, terminal, CutMode.read, Cell.left, Cell.right] using
        scan ⟨lo,cap,true⟩ earlier m
    · have rest : cap ≤ lo + root.width + (fuel : ℝ) * root.width := by
        push_cast at bound
        linarith
      let first := WindowExhaustion.scanAll root.sites lo (lo + root.width) false
      let later := WindowExhaustion.grid root.sites root.width cap root.positive
        (WindowExhaustion.scanAll root.sites) fuel (lo + root.width) rest
      have go : WindowExhaustion.grid root.sites root.width cap root.positive
          (WindowExhaustion.scanAll root.sites) (fuel+1) lo bound = .cut first later := by
        simp [WindowExhaustion.grid, terminal, first, later]
      rw [go, execute_cut]
      exact (scan ⟨lo,lo + root.width,false⟩ (by linarith [root.positive]) m).sequence
        (NativeCuts.Cut.inc_refl _) (ih _ rest (le_of_not_gt terminal) _)

/-- For a fixed registered handle, the actual callbacks of an opened root
supply the native ordered cut occurrences, with the true permanent cap. -/
theorem root_cutTrace (root : GraphForest.Root A T) (rows : GraphRows g point) (target : A)
    (disjoint : Separate root.sites) (state : Log A T) :
    CutTrace state (runRoot root rows state) target ⟨root.opening state.book,false⟩ ⟨root.cap state.book,true⟩ := by
  exact grid_cutTrace root rows target disjoint _ _ _ _ ((root.bounds state.book target).1.trans
    (root.bounds state.book target).2) _

end UndirectedSSSP.RecordedCalendar
