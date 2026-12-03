import ArchiveRoot

/-! Genuine prices of the physical callbacks. Typed original rows and
calibrated administrative sources bound every actual firing from below
after all true same-root reductions and cold root openings. -/
noncomputable section
namespace UndirectedSSSP.NativePrices
open scoped NNReal
open OriginalOutput (Graph IsDistance)
open PhysicalBusiness (Body Row Batch GraphRows Sound)
open RoleBaselines (Model)
open ClosedPhysicalRoot (Ports Book)
open ProxyCalendar (Fire)
open NativeCuts (Clock Cut)
open WindowExhaustion (Sites Machine Sweep Probe)
local instance : Clock ℝ := ProxyCalendar.realClock
variable {A T V Id : Type*} [DecidableEq T] [DecidableEq A]
variable {g : Graph V ℝ≥0 Id} {point : T → V} {src : V}

def destination {x : T} : Row g point x → Option Fire
  | .physical .. => none
  | .scalar _ _ _ _ y _ => some y
  | .hostWake y _ => some y

def Registered (p : Ports A T) (rows : GraphRows g point) := ∀ b ∈ rows.batches, ∀ r ∈ b.rows,
  ∀ y, destination r=some y → y.root=p.root → (p.template (p.destination y)).address=y.address

omit [DecidableEq A] in
theorem delivery_targets (rows : GraphRows g point) (c : Fire) (snap : Body T) (front : Fire → Cut ℝ)
    (Pred : Fire → Prop) (valid : ∀ b ∈ rows.batches, ∀ r ∈ b.rows, ∀ y, destination r=some y → Pred y) :
    ∀ q ∈ (rows.deliver c front snap).2, Pred q.target := by
  let Good := fun qs : List ScalarExecution.Proposal => ∀ q ∈ qs, Pred q.target
  have written {x : T} (z : ℝ≥0) (rs : List (Row g point x))
      (allRows : ∀ r ∈ rs, ∀ y, destination r=some y → Pred y)
      (acc : Body T × List ScalarExecution.Proposal) (ok : Good acc.2) :
      Good (rs.foldl (fun a r=>PhysicalBusiness.row z front r a) acc).2 := by
    induction rs generalizing acc with
    | nil => exact ok
    | cons r later ih =>
      apply ih (fun u hu=>allRows u (List.mem_cons_of_mem _ hu))
      intro q hq
      cases r with
      | physical => exact ok q hq
      | scalar y id w edge target phase =>
        rcases List.mem_cons.mp hq with rfl | old
        · exact allRows _ (List.mem_cons_self ..) target rfl
        · exact ok q old
      | hostWake target beta =>
        rcases List.mem_cons.mp hq with rfl | old
        · exact allRows _ (List.mem_cons_self ..) target rfl
        · exact ok q old
  have batches (bs : List (Batch g point)) (installed : ∀ b ∈ bs, b ∈ rows.batches)
      (acc : Body T × List ScalarExecution.Proposal) (ok : Good acc.2) :
      Good (bs.foldl (PhysicalBusiness.send c snap front) acc).2 := by
    induction bs generalizing acc with
    | nil => exact ok
    | cons b later ih =>
      apply ih (fun u hu=>installed u (List.mem_cons_of_mem _ hu))
      unfold PhysicalBusiness.send
      cases pick : PhysicalBusiness.source b c snap acc.1 with
      | none => exact ok
      | some pair =>
        obtain ⟨z,flags⟩ := pair
        exact written z b.rows (valid b (installed b (List.mem_cons_self ..))) _ ok
  exact batches rows.batches (fun _ h=>h) (snap,[]) (fun _ h=>by contradiction)

def BookOK (s : Model V) (g : Graph V ℝ≥0 Id) (src : V) (point : T → V) (book : Book A T) :=
  RoleBaselines.Valid s g src point book ∧ ∀ e ∈ book.events, s.baseline e.2.address ≤ e.2.key

def Keys (s : Model V) (p : Ports A T) (sites : Sites A) (m : Machine A (Book A T)) :=
  ∀ a, sites.Owns a → s.baseline (p.template a).address ≤ m.key a

omit [DecidableEq T] in
theorem apply_offers (s : Model V) (p : Ports A T) (sites : Sites A) (m : Machine A (Book A T))
    (valid : Keys s p sites m) (xs : List (WindowExhaustion.Offer A))
    (paid : ∀ o ∈ xs, s.baseline (p.template o.destination).address ≤ o.candidate) :
    Keys s p sites (xs.foldl WindowExhaustion.update m) := by
  induction xs generalizing m with
  | nil => exact valid
  | cons o later ih =>
    apply ih _ _ (fun y hy=>paid y (List.mem_cons_of_mem _ hy))
    intro a own
    by_cases same : a=o.destination
    · subst a
      exact (show s.baseline (p.template o.destination).address ≤ (WindowExhaustion.update m o).key o.destination by
        simpa [WindowExhaustion.update] using le_min (valid _ own)
          ((paid o (List.mem_cons_self ..)).trans ((le_max_right o.nativeFloor o.candidate).trans (le_max_right ..))))
    · simpa [WindowExhaustion.update,same] using valid a own

theorem one (s : Model V) (p : Ports A T) (rows : GraphRows g point) (sites : Sites A)
    (metric : ∀ v, IsDistance g src v (s.distance v))
    (typed : ∀ b ∈ rows.batches, ∀ r ∈ b.rows, s.Typed r) (registered : Registered p rows)
    (cuts : A → Cut ℝ) (act : Probe A) (owns : sites.Owns act.address) (m : Machine A (Book A T))
    (prior : BookOK s g src point m.body) (keys : Keys s p sites m) :
    let out := WindowExhaustion.probe (ClosedPhysicalRoot.work p rows cuts) act m
    BookOK s g src point out.body ∧ Keys s p sites out := by
  classical
  unfold WindowExhaustion.probe
  split
  · exact ⟨prior,keys⟩
  · split
    · let f := ClosedPhysicalRoot.event p act.address (m.key act.address) m.body.next
      let gate := ClosedPhysicalRoot.gate p cuts
      let snap := rows.passive gate f m.body.physical
      let front := fun y=>cuts (p.destination y)
      let result := ClosedPhysicalRoot.work p rows cuts act.address (m.key act.address) m.body
      let start : Machine A (Book A T) := {m with body:=result.1,finished:=fun a=>a=act.address || m.finished a}
      let out := result.2.foldl WindowExhaustion.update start
      change BookOK s g src point out.body ∧ Keys s p sites out
      have retained := (ClosedPhysicalRoot.delivered result.2 start).1
      have event : s.baseline f.address≤f.key := keys act.address owns
      have book : BookOK s g src point result.1 := by
        refine ⟨RoleBaselines.commit s p rows metric typed cuts act.address (m.key act.address) m.body prior.1,?_⟩
        intro e he
        rcases List.mem_cons.mp he with rfl | past
        · exact event
        · exact prior.2 e past
      let rawEvent : RawRetirement.Event T ℝ≥0 := ⟨[],gate f⟩
      have real : Sound g src point snap := ⟨PhysicalBusiness.raw_runs (RawRetirement.InCut rawEvent)
        rows.internal rows.tickets rows.actual rows.tickets.length m.body.physical.bank prior.1.1.1,prior.1.1.2⟩
      have safe := RoleBaselines.typed_deliver s rows metric typed f snap real front
      have head := delivery_targets rows f snap front
        (fun y=>y.root=p.root → (p.template (p.destination y)).address=y.address) registered
      refine ⟨?_,apply_offers s p sites start keys result.2 ?_⟩
      · change BookOK s g src point (result.2.foldl WindowExhaustion.update start).body
        rw [retained]
        exact book
      · intro o member
        obtain ⟨q,hq,rfl⟩ := List.mem_map.mp member
        obtain ⟨inRows,inRoot⟩ := List.mem_filter.mp hq
        have eq : q.target.root=p.root := by simpa using inRoot
        have price := safe q inRows
        change s.baseline (p.template (p.destination q.target)).address ≤ q.scalar
        rw [head q inRows eq]
        exact price
    · exact ⟨prior,keys⟩

theorem scan (s : Model V) (p : Ports A T) (rows : GraphRows g point) (all : Sites A)
    (metric : ∀ v, IsDistance g src v (s.distance v))
    (typed : ∀ b ∈ rows.batches, ∀ r ∈ b.rows, s.Typed r) (registered : Registered p rows)
    {sites : Sites A} {lo hi : ℝ} {closed : Bool} (plan : Sweep A sites lo hi closed)
    (under : ∀ a, sites.Owns a → all.Owns a) (lift : (A → Cut ℝ) → A → Cut ℝ)
    (m : Machine A (Book A T)) (prior : BookOK s g src point m.body) (keys : Keys s p all m) :
    let out := ClosedPhysicalRoot.execute p rows plan lift m
    BookOK s g src point out.body ∧ Keys s p all out := by
  classical
  induction plan generalizing m lift with
  | @leaf a lo hi closed =>
    exact one s p rows all metric typed registered (lift (fun _=>⟨hi,closed⟩)) ⟨a,lo,hi,closed⟩
      (under a rfl) m prior keys
  | @children l r lo hi closed lhs rhs il ir =>
    let left := fun sub : A → Cut ℝ => lift (fun a=>if l.Owns a then sub a else ClosedPhysicalRoot.lower lo)
    let right := fun sub : A → Cut ℝ => lift (fun a=>if r.Owns a then sub a else ⟨hi,closed⟩)
    have first := il (fun a h=>under a (.inl h)) left m prior keys
    exact ir (fun a h=>under a (.inr h)) right _ first.1 first.2
  | @cut sites lo mid hi closed lhs rhs il ir =>
    have go : ClosedPhysicalRoot.execute p rows (.cut lhs rhs) lift m =
        ClosedPhysicalRoot.execute p rows rhs lift (ClosedPhysicalRoot.execute p rows lhs lift m) := by
      cases sites <;> rfl
    simp only [go]
    have first := il under lift m prior keys
    exact ir under lift _ first.1 first.2

def Calibrated (s : Model V) (g : Graph V ℝ≥0 Id) (src : V) (point : T → V) (j : GraphForest.Root A T) :=
  ∀ b, RoleBaselines.Valid s g src point b → ∀ a, j.sites.Owns a → s.baseline (j.ports.template a).address ≤ j.initialKey b a

omit [DecidableEq T] [DecidableEq A] in
theorem calibrated_archive (s : Model V) (p : Ports A T) (sites : Sites A) (w : ℝ) (positive : 0<w)
    (force : Book A T → A → ℝ) (paid : ∀ b, RoleBaselines.Valid s g src point b →
      ∀ a, sites.Owns a → s.baseline (p.template a).address≤force b a) :
    Calibrated s g src point (ArchiveRoot.construct p sites w positive force) := by
  intro b valid a own
  rw [ArchiveRoot.actual_key p sites w positive force b a own]
  exact ArchiveRoot.lower s p force b a (paid b valid a own) valid.2

/-- Every real J, E, H or hard callback in the final physical graph
archive respects its role's baseline, including nonmoving same-root
decreases, earlier proxy sends, cold later roots and terminal equalities. -/
theorem forest (s : Model V) (rows : GraphRows g point) (metric : ∀ v, IsDistance g src v (s.distance v))
    (typed : ∀ b ∈ rows.batches, ∀ r ∈ b.rows, s.Typed r) (seeds : List Nat)
    (jobs : List (GraphForest.Root A T))
    (registered : ∀ j ∈ jobs, Registered j.ports rows) (initial : ∀ j ∈ jobs, Calibrated s g src point j)
    (source : T) (atSource : point source=src) :
    BookOK s g src point (GraphForest.run rows seeds jobs (GraphForest.initial source)) := by
  have all (rs : List (GraphForest.Root A T)) (includes : ∀ j ∈ rs, j ∈ jobs)
      (b : Book A T) (prior : BookOK s g src point b) :
      BookOK s g src point (GraphForest.run rows seeds rs b) := by
    induction rs generalizing b with
    | nil => exact prior
    | cons j later ih =>
      by_cases on : GraphForest.rootEnabled seeds b j.ports.root
      · simp only [GraphForest.run,on,if_true]
        apply ih (fun k hk=>includes k (List.mem_cons_of_mem _ hk))
        have own := includes j (List.mem_cons_self ..)
        let m : Machine A (Book A T) := ⟨b,j.initialKey b,fun _=>j.opening b,fun _=>false⟩
        let plan := WindowExhaustion.grid j.sites j.width (j.cap b) j.positive
          (WindowExhaustion.scanAll j.sites) (j.capacity b) (j.opening b) (j.enough b)
        exact (scan s j.ports rows j.sites metric typed (registered j own) plan (fun _ h=>h) id m prior
          (initial j own b prior.1)).1
      · simpa [GraphForest.run,on] using ih (fun k hk=>includes k (List.mem_cons_of_mem _ hk)) b prior
  exact all jobs (fun _ h=>h) _ ⟨⟨PhysicalBusiness.initial_sound g src point source atSource,
    fun _ h=>by contradiction⟩,fun _ h=>by contradiction⟩

end UndirectedSSSP.NativePrices
