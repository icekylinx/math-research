import NativeFrameFold

/-! The matched-child part of Section 9 runs inside the actual leaf callbacks.
Each row supplies the real parent cutoff. First-batch members are classified at
the current fine LCA using their donor prices, and continuing members are attached
to their next precomputed light exit. Empty repeated sweeps cost one probe. -/

noncomputable section
namespace UndirectedSSSP.NativeMatchedCallbacks

open HandledHeap (Site)
open NativeBodyDonors (World Event)
open NativeMatchRows (Match)
open NativeFrameRun (Snapshot Located)
open NativeCutTable (Face)
open NativeClockLCA (size)
open NativeCutPatches (Index Visit)

local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock

structure Static (g : MarkTree.Tree ℝ) (n : Nat) where
  compare : DecidableLE ℝ
  oracle : NativeClockLCA.Index g
  addresses : Array Nat
  rows : Array (List Match)
  site : Vector Nat n

def prepare (compare : DecidableLE ℝ) (idx : Index g) (target : Site n → MarkTree.Site g) : Static g n :=
  ⟨compare,NativeClockLCA.prepare g,NativeReceiptDispatch.directory idx,NativeMatchRows.directory idx,
    Vector.ofFn (fun x => NativePassiveDeltas.ordinal (target x))⟩

def ticketPath (c : Static g n) (x : Site n) : List Match :=
  ((c.addresses[c.site.get x]?).bind (fun i => c.rows[i]?)).getD []

theorem ticketPath_exact (compare : DecidableLE ℝ) (idx : Index g) (target : Site n → MarkTree.Site g) (x : Site n) :
    ticketPath (prepare compare idx target) x=NativeMatchRows.route idx (target x) 0 0 := by
  have slot : (prepare compare idx target).site.get x=NativePassiveDeltas.ordinal (target x) := Vector.getElem_ofFn x.isLt
  unfold ticketPath
  rw [slot]
  change (((NativeReceiptDispatch.directory idx)[_]? ).bind (fun i => (NativeMatchRows.directory idx)[i]?)).getD []=_
  rw [NativeReceiptDispatch.directory_exact]
  simp [NativeMatchRows.directory_exact]

structure State (n m : Nat) where
  body : World n m ℝ
  future : Vector (List Match) n
  work : Nat
  restore : Nat
  released : Nat
  actions : Nat
  probes : Nat

def start (idx : Index g) (target : Site n → MarkTree.Site g) (c : Static g n) (m : Nat) : State n m :=
  ⟨NativeBodyDonors.initial idx target 0 m ℝ,Vector.ofFn (ticketPath c),0,0,0,0,0⟩

def applyEvent (s : State n m) (e : Event n m ℝ) : State n m :=
  let next := NativeBodyDonors.step s.body e
  ⟨next.world,s.future,s.work+next.work,s.restore+next.restore,s.released+next.released,s.actions+1,s.probes⟩

/-- Finite root registrations and actual child transfers share this entry point.
The finite row cursor advances once per successful owner admission. A central
endpoint has no next light exit and belongs to the separate central handler. -/
def attach (s : State n m) (x : Site n) (value : ℝ) : State n m :=
  match s.future.get x with
  | [] => s
  | next::tail =>
    if valid : next.slot<m then
      let slot : Site m := ⟨next.slot,valid⟩
      if NativeDonorBank.allowed s.body.donors s.body.routes slot x then
        {(applyEvent s (.enter slot x value)) with future := NativeDonorBank.set s.future x tail}
      else s
    else s

def seed (s : State n m) (prices : Site n → Option ℝ) : State n m :=
  (List.finRange n).foldl (fun a x => (prices x).elim a (fun v => attach a x v)) s

def fine (c : Static g n) (snap : Snapshot) (bin : NativeDonorBank.Bin n ℝ) (x : Site n) : Bool :=
  (bin.donor.key.get x).any (NativeReceiptDispatch.test c.compare c.oracle c.addresses snap (c.site.get x))

theorem fine_exact (compare : DecidableLE ℝ) (idx : Index g) (target : Site n → MarkTree.Site g)
    {snap : Snapshot} {v : Visit g} {old : Array Face} (actual : Located 0 old snap v)
    (bin : NativeDonorBank.Bin n ℝ) (x : Site n) {z : ℝ} (price : bin.donor.key.get x=some z) :
    fine (prepare compare idx target) snap bin x=true ↔ (v.reading.cut (target x)).Admits z := by
  have slot : (prepare compare idx target).site.get x=NativePassiveDeltas.ordinal (target x) := Vector.getElem_ofFn x.isLt
  unfold fine
  rw [price,Option.any_some,slot]
  exact NativeReceiptDispatch.test_exact compare idx actual (target x) z

def relay (donor : NativeDonorBank.Bin n ℝ) (s : State n m) (x : Site n) : State n m :=
  if (s.body.routes.get x).ready then s else
    (donor.donor.key.get x).elim s (fun price => attach s x price)

/-- Share the one physical drain between routing and the cohort ledger. -/
def applyBatch (s : State n m) (i : Site m) (done_ : HeapDonorOccurrence.Run n ℝ)
    (region : NativeOwnerLedger.Interval) (ready : Site n → Bool) : State n m :=
  let bin := s.body.donors.bins.get i
  let h := NativeOwnerLedger.fromDonor done_ bin.parent s.body.counts.size region ready
  let world : World n m ℝ := ⟨NativeOwnerLedger.deliver s.body.routes h,NativeDonorBank.commit s.body.donors i done_,
    NativeOwnerCounts.advance s.body.counts s.body.routes h⟩
  let receipt := done_.released
  let restore := if receipt.isEmpty then 0 else (NativeOwnerCounts.lookup s.body.counts bin.parent).log2+1
  ⟨world,s.future,s.work+(done_.work+8*receipt.length+1),s.restore+restore,s.released+receipt.length,s.actions+1,s.probes⟩

theorem applyBatch_eq (s : State n m) (i : Site m) (z : ℝ) (closed : Bool) (region : NativeOwnerLedger.Interval)
    (ready : Site n → Bool) :
    let b := NativeDonorBank.batch s.body.donors s.body.counts (NativeBodyDonors.request i z closed [] region ready)
    applyBatch s i b.result region ready=applyEvent s (.occurrence i z closed [] region ready) := rfl

/-- The local donor slot and its physical ancestor frame may differ in a
compressed body tree. Both indices are compiled before the first callback. -/
def sweepAt (c : Static g n) (snap : Snapshot) (s : State n m) (group : Match) (physicalSlot : Nat) : State n m :=
  let counted := {s with probes := s.probes+1}
  if fits : group.slot<m then
    let slot : Site m := ⟨group.slot,fits⟩
    match snap.data[physicalSlot]? with
    | none => counted
    | some frame =>
      let b := s.body.donors.bins.get slot
      let ready := fine c snap b
      let req := NativeBodyDonors.request slot frame.earlier.endpoint frame.earlier.closed [] group.interval ready
      let actual := (NativeDonorBank.batch s.body.donors s.body.counts req).result
      let next := applyBatch counted slot actual group.interval ready
      actual.released.foldl (relay b) next
  else counted

def sweep (c : Static g n) (snap : Snapshot) (s : State n m) (group : Match) : State n m :=
  sweepAt c snap s group group.slot

def callback (c : Static g n) (s : State n m) (snap : Snapshot) : State n m :=
  (NativeMatchRows.read c.rows snap).foldl (sweep c snap) s

def evaluate (c : Static g n) {lo : ℝ} {hi : NativeCuts.Cut ℝ}
    (plan : NativeSchedule.Plan σ g lo hi) (idx : Index g) (data : Array Face) (serial : Nat) (business : σ)
    (initial : State n m) : NativeFrameFold.Result σ (State n m) :=
  NativeFrameFold.run (callback c) plan idx 0 data serial business initial

theorem attach_probes (s : State n m) (x : Site n) (price : ℝ) : (attach s x price).probes=s.probes := by
  unfold attach
  split
  · rfl
  · split
    · dsimp only; split <;> rfl
    · rfl

theorem seed_probes (s : State n m) (prices : Site n → Option ℝ) : (seed s prices).probes=s.probes := by
  have each (xs : List (Site n)) (a : State n m) :
      (xs.foldl (fun b x => (prices x).elim b (fun v => attach b x v)) a).probes=a.probes := by
    induction xs generalizing a with
    | nil => rfl
    | cons x rest ih =>
      rw [List.foldl_cons,ih]
      cases h : prices x with
      | none => rfl
      | some price => exact attach_probes ..
  exact each _ _

private theorem relay_probes (donor : NativeDonorBank.Bin n ℝ) (s : State n m) (x : Site n) : (relay donor s x).probes=s.probes := by
  unfold relay
  split
  · rfl
  · cases key : donor.donor.key.get x with
    | none => rfl
    | some price =>
      exact attach_probes ..

private theorem fold_probes (donor : NativeDonorBank.Bin n ℝ) (s : State n m) (receipts : List (Site n)) :
    (receipts.foldl (relay donor) s).probes=s.probes := by
  induction receipts generalizing s with
  | nil => rfl
  | cons x xs ih => exact (ih _).trans (relay_probes ..)

theorem sweepAt_probes (c : Static g n) (snap : Snapshot) (s : State n m) (group : Match) (physicalSlot : Nat) :
    (sweepAt c snap s group physicalSlot).probes=s.probes+1 := by
  unfold sweepAt
  split
  · split
    · rfl
    · exact fold_probes ..
  · rfl

theorem callback_probes (c : Static g n) (s : State n m) (snap : Snapshot) :
    (callback c s snap).probes=s.probes+(NativeMatchRows.read c.rows snap).length := by
  have each (groups : List Match) (current : State n m) :
      (groups.foldl (sweep c snap) current).probes=current.probes+groups.length := by
    induction groups generalizing current with
    | nil => simp
    | cons a rest ih => rw [List.foldl_cons,ih,sweep,sweepAt_probes,List.length_cons]; omega
  exact each _ _

private theorem log_probes (compare : DecidableLE ℝ) (idx : Index g) (target : Site n → MarkTree.Site g)
    (s : State n m) (snaps : List Snapshot) (visits : List (Visit g)) (old : Array Face)
    (issued : List.Forall₂ (NativeFrameRun.Emits id 0 old) snaps visits) :
    (snaps.foldl (callback (prepare compare idx target)) s).probes ≤
      s.probes+visits.length*(NativePassiveDeltas.leaves g).log2 := by
  induction issued generalizing s with
  | nil => simp
  | @cons snap visit tail rest match_ issued ih =>
    obtain ⟨captured,same,actual⟩ := match_
    change snap=captured at same
    subst snap
    have c := (NativeMatchRows.read_exact idx actual).2
    have later :=  ih (callback (prepare compare idx target) s captured)
    rw [callback_probes] at later
    change (NativeMatchRows.read (prepare compare idx target).rows captured).length≤_ at c
    simp only [List.foldl_cons,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

/-- Native execution generates its own group-probe count from the actual
callbacks. Scalar business state, callback count and active frame writes agree
with the underlying layout. -/
theorem probes {g : MarkTree.Tree ℝ} (compare : DecidableLE ℝ) (idx : Index g)
    (target : Site n → MarkTree.Site g) {lo : ℝ} {hi : NativeCuts.Cut ℝ} (plan : NativeSchedule.Plan σ g lo hi)
    (data : Array Face) (sizeOK : size g≤data.size) (serial : Nat) (business : σ) (s : State n m) :
    let done_ := evaluate (prepare compare idx target) plan idx data serial business s
    let native := NativeCutPatches.run plan idx serial business
    done_.state=native.1 ∧ done_.count=native.2.length ∧
      done_.acc.probes≤s.probes+native.2.length*(NativePassiveDeltas.leaves g).log2 := by
  rw [evaluate,NativeFrameFold.exact]
  obtain ⟨state,count,_,actual⟩ := NativeFrameRun.correct id plan idx 0 data serial business (by simpa using sizeOK)
  exact ⟨state,count,log_probes compare idx target s _ _ data actual⟩

end UndirectedSSSP.NativeMatchedCallbacks
