import ScalarExecution

/-! Multiple native roots from real, forward scalar offers. Each active
root executes its own grid and cut geometry, while the business state and
monotone physical event serials pass to the next root. -/
noncomputable section
namespace UndirectedSSSP.ForestExecution
open ProxyCalendar (Fire Offer Ledger)
open NativeCuts (Cut Clock)
open NativeSchedule (Reading lowerCut)
open ScalarExecution (State Table Chain Invariant Transition)
local instance : Clock ℝ := ProxyCalendar.realClock

structure Block where
  id : Nat
  events : List Fire
  cut : Fire → Fire → Cut ℝ
  same : ∀ c ∈ events, c.root=id
  ordered : ∀ c ∈ events, ∀ h ∈ events, ∀ y ∈ events, c.serial ≤ h.serial →
    (cut y c).Included (cut y h)

structure Job (B : Type*) where
  id : Nat
  tree : MarkTree.Tree ℝ
  table : Table B tree
  uniform : table.Uniform id
  lo : ℝ
  hi : Cut ℝ
  valid : (lowerCut lo).Included hi

def Job.eval {B : Type*} (j : Job B) (n : Nat) (s : State B) : State B × Block := by
  let p := NativeSchedule.compile j.table.layout j.lo j.hi j.valid
  let result := NativeSchedule.run p n s
  exact ⟨result.1,⟨j.id,result.2.map Reading.event,ScalarExecution.addressCut result.2 (lowerCut j.lo),
    ScalarExecution.same_root j.table j.id j.uniform j.lo j.hi j.valid n s,
    fun c hc h hh y hy seq => ScalarExecution.address_order p n s c h y hc hh hy seq⟩⟩

theorem Job.transactions {B : Type*} (j : Job B) (n : Nat) (s : State B) :
    Chain Transition n s (j.eval n s).2.events (j.eval n s).1 :=
  ScalarExecution.executed Transition _
    (ScalarExecution.compiled Transition j.table.layout j.table.certified j.lo j.hi j.valid) n s

def enabled {B : Type*} (seeds : List Nat) (s : State B) (id : Nat) : Bool :=
  seeds.contains id || s.offers.any fun o => decide (o.targetRoot=id ∧ o.sourceRoot<id)

theorem enabled_iff {B : Type*} (seeds : List Nat) (s : State B) (id : Nat) :
    enabled seeds s id=true ↔ id ∈ seeds ∨ ∃ o ∈ s.offers, o.targetRoot=id ∧ o.sourceRoot<id := by
  simp [enabled]

def sweep {B : Type*} (seeds : List Nat) : List (Job B) → Nat → State B → State B × List Block
  | [], _, s => (s,[])
  | j::later, n, s =>
    if enabled seeds s j.id then
      let first := j.eval n s
      let next := sweep seeds later (n+first.2.events.length) first.1
      (next.1,first.2::next.2)
    else sweep seeds later n s

def events (blocks : List Block) : List Fire := blocks.flatMap Block.events

theorem transactions {B : Type*} (seeds : List Nat) (jobs : List (Job B)) (n : Nat) (s : State B) :
    Chain Transition n s (events (sweep seeds jobs n s).2) (sweep seeds jobs n s).1 := by
  induction jobs generalizing n s with
  | nil => exact .nil _ _
  | cons j tail ih =>
    by_cases openNow : enabled seeds s j.id
    · let first := j.eval n s
      have future := ih (n+first.2.events.length) first.1
      simpa [sweep,openNow,events,first] using Chain.append (j.transactions n s) future
    · simpa [sweep,openNow] using ih n s

theorem actual_blocks {B : Type*} (seeds : List Nat) (jobs : List (Job B)) (n : Nat) (s : State B) :
    ∀ b ∈ (sweep seeds jobs n s).2, ∃ j ∈ jobs, b.id=j.id := by
  induction jobs generalizing n s with
  | nil => simp [sweep]
  | cons j jobs ih =>
    intro b hb
    by_cases openNow : enabled seeds s j.id
    · rcases List.mem_cons.mp (show b ∈ (j.eval n s).2 ::
          (sweep seeds jobs (n+(j.eval n s).2.events.length) (j.eval n s).1).2 by
          simpa [sweep,openNow] using hb) with rfl | later
      · exact ⟨j,List.mem_cons_self ..,rfl⟩
      · obtain ⟨k,km,same⟩ := ih _ _ _ later
        exact ⟨k,List.mem_cons_of_mem _ km,same⟩
    · obtain ⟨k,km,same⟩ := ih n s b (by simpa [sweep,openNow] using hb)
      exact ⟨k,List.mem_cons_of_mem _ km,same⟩

theorem ordered_blocks {B : Type*} (seeds : List Nat) (jobs : List (Job B))
    (sorted : jobs.Pairwise (fun a b => a.id<b.id)) (n : Nat) (s : State B) :
    (sweep seeds jobs n s).2.Pairwise (fun a b => a.id<b.id) := by
  induction jobs generalizing n s with
  | nil => exact .nil
  | cons j jobs ih =>
    by_cases openNow : enabled seeds s j.id
    · simp only [sweep,openNow,if_true,List.pairwise_cons]
      refine ⟨?_,ih sorted.tail _ _⟩
      intro b hb
      obtain ⟨k,km,eq⟩ := actual_blocks seeds jobs _ _ _ hb
      rw [eq]
      exact (List.pairwise_cons.mp sorted).1 k km
    · simpa [sweep,openNow] using ih sorted.tail n s

theorem chainSerial {B : Type*} {s t : State B} {xs : List Fire} {n : Nat}
    (trace : Chain Transition n s xs t) : NativeSchedule.Serial n xs := by
  induction trace with
  | nil => exact .empty _
  | @cons n s m t f rest stamp step later ih =>
    have b : NativeSchedule.Serial (n+[f].length) rest := by simpa using ih
    exact NativeSchedule.Serial.append (.one _ _ stamp) b

theorem ordered_roots (blocks : List Block) (sorted : blocks.Pairwise (fun a b => a.id<b.id)) :
    (events blocks).Pairwise (fun a b => a.root ≤ b.root) := by
  induction blocks with
  | nil => exact .nil
  | cons b blocks ih =>
    apply List.pairwise_append.mpr
    refine ⟨List.pairwise_of_forall_mem_list (fun x hx y hy => by rw [b.same x hx,b.same y hy]),
      ih sorted.tail,?_⟩
    intro x hx y hy
    obtain ⟨future,hf,yMember⟩ := List.mem_flatMap.mp hy
    rw [b.same x hx,future.same y yMember]
    exact ((List.pairwise_cons.mp sorted).1 future hf).le

theorem unique_block (blocks : List Block) (sorted : blocks.Pairwise (fun a b => a.id<b.id))
    {a b : Block} (ha : a ∈ blocks) (hb : b ∈ blocks) (equal : a.id=b.id) : a=b := by
  induction blocks with
  | nil => simp at ha
  | cons first tail ih =>
    rcases List.mem_cons.mp ha with rfl | aLater
    · rcases List.mem_cons.mp hb with rfl | bLater
      · rfl
      · have lt := (List.pairwise_cons.mp sorted).1 _ bLater
        omega
    · rcases List.mem_cons.mp hb with rfl | bLater
      · have lt := (List.pairwise_cons.mp sorted).1 _ aLater
        omega
      · exact ih sorted.tail aLater bLater

def blockAt (blocks : List Block) (id : Nat) := blocks.find? (fun b => b.id == id)

theorem selectedBlock (blocks : List Block) (sorted : blocks.Pairwise (fun a b => a.id<b.id))
    {b : Block} (present : b ∈ blocks) : blockAt blocks b.id = some b := by
  induction blocks with
  | nil => simp at present
  | cons first tail ih =>
    rcases List.mem_cons.mp present with rfl | later
    · simp [blockAt]
    · have neq := ne_of_lt ((List.pairwise_cons.mp sorted).1 b later)
      simpa [blockAt,neq] using ih sorted.tail later

def cutoff (blocks : List Block) (y c : Fire) : Cut ℝ :=
  ((blockAt blocks y.root).map (fun b => b.cut y c)).getD (lowerCut 0)

theorem cut_order (blocks : List Block) (sorted : blocks.Pairwise (fun a b => a.id<b.id))
    {c h y : Fire} (hc : c ∈ events blocks) (hh : h ∈ events blocks) (hy : y ∈ events blocks)
    (seq : c.serial≤h.serial) (cr : c.root=y.root) (hr : h.root=y.root) :
    (cutoff blocks y c).Included (cutoff blocks y h) := by
  obtain ⟨bc,bcMem,inC⟩ := List.mem_flatMap.mp hc
  obtain ⟨bh,bhMem,inH⟩ := List.mem_flatMap.mp hh
  obtain ⟨byRoot,byMem,inY⟩ := List.mem_flatMap.mp hy
  have ec : bc.id=byRoot.id := (bc.same c inC).symm.trans (cr.trans (byRoot.same y inY))
  have eh : bh.id=byRoot.id := (bh.same h inH).symm.trans (hr.trans (byRoot.same y inY))
  have sameC := unique_block blocks sorted bcMem byMem ec
  have sameH := unique_block blocks sorted bhMem byMem eh
  subst bc
  subst bh
  simpa [cutoff,byRoot.same y inY,selectedBlock blocks sorted byMem] using byRoot.ordered c inC h inH y inY seq

/-- A true root ledger is a construction from the ordered original root
tables, seed roots and initialized state. The construction supplies every
native cut, numeric firing and cross-root serial law demanded by the
high-proxy theorem. -/
def ledger {B : Type*} (seeds : List Nat) (jobs : List (Job B))
    (sorted : jobs.Pairwise (fun a b => a.id<b.id)) (n : Nat) (s : State B) (initial : Invariant n s) :
    Ledger := by
  let result := sweep seeds jobs n s
  let all := events result.2
  have trace := transactions seeds jobs n s
  have post := trace.close initial
  have serial := (chainSerial trace).sorted
  have blocks := ordered_blocks seeds jobs sorted n s
  have rootOrder := ordered_roots result.2 blocks
  refine ⟨all,serial,result.1.offers,ScalarExecution.remembered result.1,cutoff result.2,
    fun y hy => ScalarExecution.remembered_actual post.1 y (post.2.2 y hy),?_,?_⟩
  · intro c hc y hy rootLess
    by_contra! reverse
    have opposite := ProxyCalendar.time_relation all serial rootOrder
      (fun _ => le_refl _) hy hc reverse
    omega
  · intro c hc h hh y hy before _ cr hr
    exact cut_order result.2 blocks hc hh hy before cr hr

theorem sources {B : Type*} (seeds : List Nat) (jobs : List (Job B)) (n : Nat) (s : State B) :
    ∀ o ∈ (sweep seeds jobs n s).1.offers, o ∈ s.offers ∨ ∃ j ∈ jobs, o.sourceRoot=j.id := by
  intro o ho
  rcases (transactions seeds jobs n s).provenance.2 o ho with old | ⟨f,member,src⟩
  · exact .inl old
  · obtain ⟨b,hb,inside⟩ := List.mem_flatMap.mp member
    obtain ⟨j,hj,id⟩ := actual_blocks seeds jobs n s b hb
    exact .inr ⟨j,hj,src.trans ((b.same f inside).trans id)⟩

/-- If a registered destination root has a genuine finite offer from
an earlier root, that destination is actually opened. Later business
cannot retroactively activate a skipped root. -/
theorem activated {B : Type*} (seeds : List Nat) (jobs : List (Job B))
    (sorted : jobs.Pairwise (fun a b => a.id<b.id)) (n : Nat) (s : State B) (j : Job B)
    (member : j ∈ jobs)
    (finite : enabled seeds (sweep seeds jobs n s).1 j.id=true) :
    ∃ b ∈ (sweep seeds jobs n s).2, b.id=j.id := by
  induction jobs generalizing n s with
  | nil => simp at member
  | cons a jobs ih =>
    by_cases now : enabled seeds s a.id
    · let first := a.eval n s
      let tail := sweep seeds jobs (n+first.2.events.length) first.1
      have f : enabled seeds tail.1 j.id=true := by simpa [sweep,now,tail,first] using finite
      rcases List.mem_cons.mp member with rfl | later
      · exact ⟨first.2,by simp [sweep,now,first],rfl⟩
      · obtain ⟨b,hb,id⟩ := ih sorted.tail _ _ later f
        exact ⟨b,by simpa [sweep,now] using List.mem_cons_of_mem first.2 hb,id⟩
    · have f : enabled seeds (sweep seeds jobs n s).1 j.id=true := by simpa [sweep,now] using finite
      rcases List.mem_cons.mp member with rfl | later
      · have contradiction : enabled seeds s j.id=true := by
          rcases (enabled_iff ..).mp f with seed | ⟨offer,recorded,dest,forward⟩
          · exact (enabled_iff ..).mpr (.inl seed)
          · rcases sources seeds jobs n s offer recorded with old | ⟨bad,inTail,origin⟩
            · exact (enabled_iff ..).mpr (.inr ⟨offer,old,dest,forward⟩)
            · have later := (List.pairwise_cons.mp sorted).1 bad inTail
              omega
        exact False.elim (now contradiction)
      · simpa [sweep,now] using ih sorted.tail n s later f

end UndirectedSSSP.ForestExecution
