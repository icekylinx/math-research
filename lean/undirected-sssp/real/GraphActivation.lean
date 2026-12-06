import GraphForest

/-! Root activation and provenance in the closed, physical original-edge
execution. A final forward offer proves that its registered destination
actually ran, even if the offer is observed only in the final archive. -/
noncomputable section
namespace UndirectedSSSP.GraphActivation
open scoped NNReal
open GraphForest (Root)
open ClosedPhysicalRoot (Book Ports)
open PhysicalBusiness (GraphRows Body Sound)
open ProxyCalendar (Fire Offer)
open NativeCuts (Cut Clock)
local instance : Clock ℝ := ProxyCalendar.realClock
variable {T A V Id : Type*} [DecidableEq T] [DecidableEq A]
variable {g : OriginalOutput.Graph V ℝ≥0 Id} {point : T → V}

structure Extension (before after : Book A T) : Prop where
  next : before.next≤after.next
  event : ∀ e ∈ before.events, e ∈ after.events
  sample : ∀ s ∈ before.samples, s ∈ after.samples
  offer : ∀ o ∈ before.offers, o ∈ after.offers

omit [DecidableEq T] [DecidableEq A] in
theorem Extension.refl (b : Book A T) : Extension b b := ⟨le_rfl,fun _ h=>h,fun _ h=>h,fun _ h=>h⟩

omit [DecidableEq T] [DecidableEq A] in
theorem Extension.trans {b c d : Book A T} (x : Extension b c) (y : Extension c d) : Extension b d :=
  ⟨x.next.trans y.next,fun e h=>y.event e (x.event e h),fun s h=>y.sample s (x.sample s h),
    fun o h=>y.offer o (x.offer o h)⟩

def RootOrigin (id : Nat) (before after : Book A T) := Extension before after ∧
  ∀ o ∈ after.offers, o ∈ before.offers ∨ o.sourceRoot=id

omit [DecidableEq A] in
theorem commit (p : Ports A T) (rows : GraphRows g point) (cuts : A → Cut ℝ) (a : A) (z : ℝ)
    (old b : Book A T) (fromStart : RootOrigin p.root old b) :
    RootOrigin p.root old (ClosedPhysicalRoot.work p rows cuts a z b).1 := by
  let c := ClosedPhysicalRoot.event p a z b.next
  let snap := rows.passive (ClosedPhysicalRoot.gate p cuts) c b.physical
  let offers := (rows.deliver c (fun y => cuts (p.destination y)) snap).2.map (ScalarExecution.Proposal.written c)
  have ext : Extension b (ClosedPhysicalRoot.work p rows cuts a z b).1 :=
    ⟨Nat.le_succ _,fun e h=>List.mem_cons_of_mem _ h,fun s h=>List.mem_cons_of_mem _ h,
      fun o h=>List.mem_append_right _ h⟩
  refine ⟨fromStart.1.trans ext,?_⟩
  intro o h
  change o ∈ offers++b.offers at h
  rcases List.mem_append.mp h with now | past
  · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp now
    exact .inr rfl
  · exact fromStart.2 o past

theorem root (j : Root A T) (rows : GraphRows g point) (b : Book A T) :
    RootOrigin j.ports.root b (j.run rows b) := by
  exact GraphForest.pass j.ports rows
    (fun cuts a z book h => commit j.ports rows cuts a z b book h) _ id _
      ⟨.refl _,fun _ h=>.inl h⟩

theorem forest (rows : GraphRows g point) (seeds : List Nat) (jobs : List (Root A T)) (b : Book A T) :
    let out := GraphForest.run rows seeds jobs b
    Extension b out ∧ ∀ o ∈ out.offers, o ∈ b.offers ∨ ∃ j ∈ jobs, o.sourceRoot=j.ports.root := by
  induction jobs generalizing b with
  | nil => exact ⟨.refl _,fun _ h=>.inl h⟩
  | cons first later ih =>
    by_cases active : GraphForest.rootEnabled seeds b first.ports.root
    · simp only [GraphForest.run,active,if_true]
      have now := root first rows b
      have tail := ih (first.run rows b)
      refine ⟨now.1.trans tail.1,?_⟩
      intro o ho
      rcases tail.2 o ho with old | ⟨j,hj,source⟩
      · rcases now.2 o old with original | own
        · exact .inl original
        · exact .inr ⟨first,List.mem_cons_self ..,own⟩
      · exact .inr ⟨j,List.mem_cons_of_mem _ hj,source⟩
    · simp only [GraphForest.run,active,if_false]
      have tail := ih b
      refine ⟨tail.1,?_⟩
      intro o ho
      rcases tail.2 o ho with old | ⟨j,hj,source⟩
      · exact .inl old
      · exact .inr ⟨j,List.mem_cons_of_mem _ hj,source⟩

omit [DecidableEq T] [DecidableEq A] in
theorem enabled_iff (seeds : List Nat) (b : Book A T) (id : Nat) :
    GraphForest.rootEnabled seeds b id=true ↔ id ∈ seeds ∨ ∃ o ∈ b.offers, o.targetRoot=id ∧ o.sourceRoot<id := by
  simp [GraphForest.rootEnabled]

/-- Every registered leaf gets its own recorded callback when its root
was seeded or has a genuine earlier-root offer. A final offer issued by
a future root cannot supply the activation premise. -/
theorem activated (rows : GraphRows g point) (seeds : List Nat) (jobs : List (Root A T))
    (ordered : jobs.Pairwise (fun a b=>a.ports.root<b.ports.root)) (b : Book A T) (src : V)
    (valid : Sound g src point b.physical) (honors : GraphForest.Honors rows b)
    (j : Root A T) (inside : j ∈ jobs) (a : A) (registered : j.sites.Owns a)
    (entered : GraphForest.rootEnabled seeds (GraphForest.run rows seeds jobs b) j.ports.root=true) :
    ∃ f, (a,f) ∈ (GraphForest.run rows seeds jobs b).events ∧ f.root=j.ports.root ∧
      f.address=(j.ports.template a).address := by
  induction jobs generalizing b with
  | nil => simp at inside
  | cons head later ih =>
    by_cases active : GraphForest.rootEnabled seeds b head.ports.root
    · simp only [GraphForest.run,active,if_true] at entered ⊢
      have committed := head.correct rows b src valid honors
      rcases List.mem_cons.mp inside with rfl | remains
      · obtain ⟨f,hf,rootId,atSite⟩ := committed.2.2 a registered
        exact ⟨f,(forest rows seeds later (j.run rows b)).1.event _ hf,rootId,atSite⟩
      · exact ih ordered.tail _ committed.1 committed.2.1 remains entered
    · simp only [GraphForest.run,active,if_false] at entered ⊢
      rcases List.mem_cons.mp inside with rfl | remains
      · have wasActive : GraphForest.rootEnabled seeds b j.ports.root=true := by
          rcases (enabled_iff ..).mp entered with seed | ⟨o,ho,dest,early⟩
          · exact (enabled_iff ..).mpr (.inl seed)
          · rcases (forest rows seeds later b).2 o ho with old | ⟨k,hk,source⟩
            · exact (enabled_iff ..).mpr (.inr ⟨o,old,dest,early⟩)
            · have high := (List.pairwise_cons.mp ordered).1 k hk
              omega
        exact False.elim (active wasActive)
      · exact ih ordered.tail _ valid honors remains entered

theorem actual_callback (rows : GraphRows g point) (seeds : List Nat) (jobs : List (Root A T))
    (ordered : jobs.Pairwise (fun a b=>a.ports.root<b.ports.root)) (src : V) (source : T)
    (atSource : point source=src) (j : Root A T) (inside : j ∈ jobs) (a : A) (registered : j.sites.Owns a)
    (entered : j.ports.root ∈ seeds ∨ ∃ o ∈ (GraphForest.run rows seeds jobs (GraphForest.initial source)).offers,
      o.targetRoot=j.ports.root ∧ o.sourceRoot<j.ports.root) :
    ∃ f, (a,f) ∈ (GraphForest.run rows seeds jobs (GraphForest.initial source)).events ∧
      f.root=j.ports.root ∧ f.address=(j.ports.template a).address :=
  activated rows seeds jobs ordered _ src (PhysicalBusiness.initial_sound g src point source atSource)
    (fun _ h => by contradiction) j inside a registered ((enabled_iff ..).mpr entered)

/-- Every fresh event is the named static template instantiated at its
physical key and serial, with its own post-passive bank sample. -/
def From (p : Ports A T) (e : A × Fire) (book : Book A T) :=
  e.2=ClosedPhysicalRoot.event p e.1 e.2.key e.2.serial ∧ ∃ snap, (e.2,snap) ∈ book.samples

omit [DecidableEq T] [DecidableEq A] in
theorem From.keeps {p : Ports A T} {e : A × Fire} {b c : Book A T} (detail : From p e b) (ext : Extension b c) :
    From p e c := by
  obtain ⟨eq,snap,h⟩ := detail
  exact ⟨eq,snap,ext.sample _ h⟩

theorem root_events (j : Root A T) (rows : GraphRows g point) (b : Book A T) :
    ∀ e ∈ (j.run rows b).events, e ∈ b.events ∨ From j.ports e (j.run rows b) := by
  let P := fun book : Book A T => ∀ e ∈ book.events, e ∈ b.events ∨ From j.ports e book
  apply GraphForest.pass j.ports rows (P:=P) _ _ id _ (fun _ h=>.inl h)
  intro cuts a key old ok e h
  let c := ClosedPhysicalRoot.event j.ports a key old.next
  let snap := rows.passive (ClosedPhysicalRoot.gate j.ports cuts) c old.physical
  change e ∈ (a,c)::old.events at h
  rcases List.mem_cons.mp h with rfl | past
  · exact .inr ⟨rfl,snap,List.mem_cons_self ..⟩
  · rcases ok e past with initial | detail
    · exact .inl initial
    · exact .inr (detail.keeps (commit j.ports rows cuts a key old old
        ⟨.refl _,fun _ h=>.inl h⟩).1)

theorem all_events (rows : GraphRows g point) (seeds : List Nat) (jobs : List (Root A T)) (b : Book A T) :
    let out := GraphForest.run rows seeds jobs b
    ∀ e ∈ out.events, e ∈ b.events ∨ ∃ j ∈ jobs, From j.ports e out := by
  induction jobs generalizing b with
  | nil => exact fun _ h=>.inl h
  | cons head later ih =>
    by_cases active : GraphForest.rootEnabled seeds b head.ports.root
    · simp only [GraphForest.run,active,if_true]
      intro e he
      rcases ih (head.run rows b) e he with first | ⟨j,hj,detail⟩
      · rcases root_events head rows b e first with old | detail
        · exact .inl old
        · exact .inr ⟨head,List.mem_cons_self ..,detail.keeps (forest rows seeds later _).1⟩
      · exact .inr ⟨j,List.mem_cons_of_mem _ hj,detail⟩
    · simp only [GraphForest.run,active,if_false]
      intro e he
      rcases ih b e he with old | ⟨j,hj,detail⟩
      · exact .inl old
      · exact .inr ⟨j,List.mem_cons_of_mem _ hj,detail⟩

omit [DecidableEq T] [DecidableEq A] in
theorem unique (jobs : List (Root A T)) (sorted : jobs.Pairwise (fun a b=>a.ports.root<b.ports.root))
    {j k : Root A T} (hj : j ∈ jobs) (hk : k ∈ jobs) (id : j.ports.root=k.ports.root) : j=k := by
  induction jobs with
  | nil => simp at hj
  | cons first tail ih =>
    rcases List.mem_cons.mp hj with rfl | laterJ
    · rcases List.mem_cons.mp hk with rfl | laterK
      · rfl
      · have h := (List.pairwise_cons.mp sorted).1 k laterK
        omega
    · rcases List.mem_cons.mp hk with rfl | laterK
      · have h := (List.pairwise_cons.mp sorted).1 j laterJ
        omega
      · exact ih sorted.tail laterJ laterK

theorem actual_sample (rows : GraphRows g point) (seeds : List Nat) (jobs : List (Root A T))
    (ordered : jobs.Pairwise (fun a b=>a.ports.root<b.ports.root)) (src : V) (source : T)
    (atSource : point source=src) (j : Root A T) (inside : j ∈ jobs) (a : A) (registered : j.sites.Owns a)
    (entered : j.ports.root ∈ seeds ∨ ∃ o ∈ (GraphForest.run rows seeds jobs (GraphForest.initial source)).offers,
      o.targetRoot=j.ports.root ∧ o.sourceRoot<j.ports.root) :
    let out := GraphForest.run rows seeds jobs (GraphForest.initial source)
    ∃ f, (a,f) ∈ out.events ∧ From j.ports (a,f) out := by
  obtain ⟨f,hf,rootId,_⟩ := actual_callback rows seeds jobs ordered src source atSource j inside a registered entered
  rcases all_events rows seeds jobs (GraphForest.initial source) (a,f) hf with empty | ⟨k,hk,detail⟩
  · contradiction
  · have eq : f.root=k.ports.root := congrArg Fire.root detail.1
    have same := unique jobs ordered inside hk (rootId.symm.trans eq)
    exact ⟨f,hf,same ▸ detail⟩

omit [DecidableEq T] [DecidableEq A] in
theorem enabled_keeps {b c : Book A T} (ext : Extension b c) (seeds : List Nat) (id : Nat)
    (active : GraphForest.rootEnabled seeds b id=true) : GraphForest.rootEnabled seeds c id=true := by
  apply (enabled_iff ..).mpr
  rcases (enabled_iff ..).mp active with seed | ⟨o,h,d,f⟩
  · exact .inl seed
  · exact .inr ⟨o,ext.offer _ h,d,f⟩

/-- Every recorded event belongs to a truly open root. Thus a physical
writer within a root supplies an activation certificate for every other
registered address there, without a numerical comparison of root keys. -/
theorem event_enabled (rows : GraphRows g point) (seeds : List Nat) (jobs : List (Root A T)) (source : T) :
    let out := GraphForest.run rows seeds jobs (GraphForest.initial source)
    ∀ e ∈ out.events, GraphForest.rootEnabled seeds out e.2.root=true := by
  let P (b : Book A T) := ∀ e ∈ b.events, GraphForest.rootEnabled seeds b e.2.root=true
  have all (js : List (Root A T)) (b : Book A T) (past : P b) : P (GraphForest.run rows seeds js b) := by
    induction js generalizing b with
    | nil => exact past
    | cons j later ih =>
      by_cases on : GraphForest.rootEnabled seeds b j.ports.root
      · simp only [GraphForest.run,on,if_true]
        apply ih
        intro e he
        have ext := (root j rows b).1
        rcases root_events j rows b e he with old | detail
        · exact enabled_keeps ext seeds e.2.root (past e old)
        · have id : e.2.root=j.ports.root := congrArg Fire.root detail.1
          rw [id]
          exact enabled_keeps ext seeds _ on
      · simpa [GraphForest.run,on] using ih b past
  exact all jobs _ (fun _ h=>by contradiction)

end UndirectedSSSP.GraphActivation
