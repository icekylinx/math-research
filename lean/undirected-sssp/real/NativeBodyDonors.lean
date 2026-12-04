import NativeBankAdmissions

/-! A complete body-level runner for donor registrations, actual threshold
occurrences, deferred handle cleanup and routing. All inputs use physical group
and ticket handles. Capacities, occurrence serials, resident uniqueness, source
cohorts, and all heap potentials are derived from the maintained state. -/

noncomputable section
namespace UndirectedSSSP.NativeBodyDonors

open HandledHeap (Site)
open NativeOwnerLedger (Route Hook Interval execute ledger)
open NativeDonorBank (Bank Request)
open NativeBankAdmissions (entrances stored mass)
open NativeCohortGrowth (hist)

variable {n m : Nat} {W : Type*} [LinearOrder W]

structure World (n m : Nat) (W : Type*) where
  routes : Vector Route n
  donors : Bank n m W
  counts : Array Nat

def initial {g : MarkTree.Tree ℝ} (idx : NativeCutPatches.Index g) (addresses : Site n → MarkTree.Site g)
    (lo : Nat) (m : Nat) (W : Type*) : World n m W :=
  ⟨NativeOwnerLedger.seed idx addresses 0 lo,NativeDonorBank.empty n m W,#[n]⟩

structure Good (s : World n m W) : Prop where
  bank : NativeDonorBank.Good s.donors s.routes
  names : NativeOwnerCoherence.Coherent s.routes Finset.univ s.counts.size
  counts : NativeOwnerCounts.Accurate s.counts s.routes Finset.univ s.counts.size

theorem initial_good {g : MarkTree.Tree ℝ} (idx : NativeCutPatches.Index g) (addresses : Site n → MarkTree.Site g)
    (lo : Nat) : Good (initial idx addresses lo m W) :=
  ⟨NativeDonorBank.empty_good _,NativeOwnerCoherence.initial idx addresses 0 lo _,by
    simpa [initial] using NativeOwnerCounts.initial idx addresses lo (Finset.univ : Finset (Site n))⟩

inductive Event (n m : Nat) (W : Type*) where
  | enter (group : Site m) (ticket : Site n) (price : W)
  | occurrence (group : Site m) (bound : W) (closed : Bool) (stream : List (Site n × W))
      (region : Interval) (ready : Site n → Bool)

def request (i : Site m) (z : W) (closed : Bool) (updates : List (Site n × W)) (region : Interval)
    (ready : Site n → Bool) : Request n m W :=
  ⟨i,(if closed then fun v => decide (v≤z) else fun v => decide (v<z)),updates,region,ready⟩

private theorem downward (i : Site m) (z : W) (closed : Bool) (updates : List (Site n × W)) (region : Interval)
    (ready : Site n → Bool) : HeapThresholdReport.Downward (request i z closed updates region ready).admit := by
  cases closed
  · exact HeapThresholdDrain.open_cut z
  · exact HeapThresholdDrain.closed_cut z

structure Output (n m : Nat) (W : Type*) where
  world : World n m W
  hooks : List (Hook n)
  work : Nat
  raw : Nat
  released : Nat
  entered : Nat
  restore : Nat

/-- The additional per-receipt work includes walking the output, clearing its
old position, routing it, and accumulating the child count. -/
def step (s : World n m W) : Event n m W → Output n m W
  | .enter i x v =>
    ⟨{s with donors := NativeDonorBank.attach s.donors s.routes i x v},[],1,0,0,entrances s.donors s.routes i x,0⟩
  | .occurrence i z closed stream region ready =>
    let req := request i z closed stream region ready
    let b := NativeDonorBank.batch s.donors s.counts req
    let physical := b.result
    let h := NativeOwnerLedger.fromDonor physical b.parent s.counts.size region ready
    let routes := NativeOwnerLedger.deliver s.routes h
    let counts := NativeOwnerCounts.advance s.counts s.routes h
    let bank := NativeDonorBank.commit s.donors i physical
    ⟨⟨routes,bank,counts⟩,[h],physical.work+8*physical.released.length+1,stream.length,physical.released.length,0,b.restore⟩

def combine (a b : Output n m W) : Output n m W :=
  ⟨b.world,a.hooks++b.hooks,a.work+b.work,a.raw+b.raw,a.released+b.released,a.entered+b.entered,a.restore+b.restore⟩

def run (s : World n m W) : List (Event n m W) → Output n m W
  | [] => ⟨s,[],0,0,0,0,0⟩
  | e::events =>
    let now := step s e
    combine now (run now.world events)

def treeCharge (s : World n m W) := ledger Finset.univ (hist s.routes)

structure Checked (s : World n m W) (o : Output n m W) (steps : Nat) : Prop where
  valid : Good o.world
  route : o.world.routes=execute s.routes o.hooks
  stock : (stored o.world.donors).card + o.released = (stored s.donors).card + o.entered
  depth : mass o.world.routes = mass s.routes + o.released
  measured : o.work + NativeDonorBank.potential o.world.donors + 771*o.restore + 1294*treeCharge s ≤
    NativeDonorBank.potential s.donors + 15*steps + 57*o.raw + 8*o.released + 1294*treeCharge o.world

theorem step_checked (s : World n m W) (good : Good s) (e : Event n m W) : Checked s (step s e) 1 := by
  cases e with
  | enter i x v =>
    obtain ⟨ok,paid⟩ := NativeDonorBank.attach_valid good.bank i x v
    refine ⟨⟨ok,good.names,good.counts⟩,rfl,?_,by simp [step],?_⟩
    · simpa [step] using NativeBankAdmissions.attach_stock s.donors s.routes i x v
    · simp only [step,Nat.mul_zero,Nat.add_zero,Nat.mul_one,treeCharge]
      omega
  | occurrence i z closed updates region ready =>
    let req := request i z closed updates region ready
    let b := NativeDonorBank.batch s.donors s.counts req
    let h := b.issue s.counts.size
    let bank := NativeDonorBank.commit s.donors i b.result
    let counts := NativeOwnerCounts.advance s.counts s.routes h
    let routes := NativeOwnerLedger.deliver s.routes h
    have down := downward i z closed updates region ready
    have fit := NativeDonorBank.batch_fits good.bank good.counts req down
    obtain ⟨distinct,coherent,paid⟩ := NativeDonorCharges.batch_paid fit good.names
    have distinct' : h.handles.Nodup := distinct
    have phys := HeapDonorOccurrence.run_account fit.valid fit.cert fit.downward b.count fit.count.le b.marks fit.free b.stream
    have recipient (x : Site n) (mem : x∈h.handles) := fit.owned x (phys.2.1 (List.mem_toFinset.mpr mem))
    have cache := NativeOwnerCounts.update h good.counts good.names distinct' recipient
    obtain ⟨valid,unchanged⟩ := NativeDonorBank.commit_valid good.bank s.counts req s.counts.size down
    have size : counts.size=s.counts.size+1 := by simp [counts,NativeOwnerCounts.advance]
    have formal : Good (⟨routes,bank,counts⟩ : World n m W) :=
      ⟨valid,by change NativeOwnerCoherence.Coherent routes Finset.univ counts.size; rwa [size],
        by change NativeOwnerCounts.Accurate counts routes Finset.univ counts.size; rwa [size]⟩
    refine ⟨formal,rfl,?_,?_,?_⟩
    · change (stored bank).card+b.result.released.length=(stored s.donors).card+0
      rw [Nat.add_zero]
      exact NativeBankAdmissions.commit_stock good.bank s.counts req down
    · exact NativeBankAdmissions.deliver_mass s.routes h distinct' fun x present => (recipient x present).2
    · change b.result.work + 2*HeapDeleteCost.workPotential b.result.final.donor.forest + 771*b.restore +
        1294*treeCharge s ≤ 2*HeapDeleteCost.workPotential b.donor.forest + 1 + 57*updates.length +
          1294*ledger Finset.univ (hist routes) at paid
      change NativeDonorBank.potential bank + 2*HeapDeleteCost.workPotential b.donor.forest =
        NativeDonorBank.potential s.donors + 2*HeapDeleteCost.workPotential b.result.final.donor.forest at unchanged
      change b.result.work+8*b.result.released.length+1+NativeDonorBank.potential bank+771*b.restore+
        1294*treeCharge s ≤ NativeDonorBank.potential s.donors+15*1+57*updates.length+8*b.result.released.length+
          1294*ledger Finset.univ (hist routes)
      omega

theorem run_checked (s : World n m W) (good : Good s) (events : List (Event n m W)) :
    Checked s (run s events) events.length := by
  induction events generalizing s with
  | nil => exact ⟨good,rfl,by simp [run],by simp [run],by simp [run]⟩
  | cons e tail ih =>
    let a := step s e
    let b := run a.world tail
    have now := step_checked s good e
    have later := ih a.world now.valid
    refine ⟨later.valid,?_,?_,?_,?_⟩
    · change b.world.routes=execute s.routes (a.hooks++b.hooks)
      rw [NativeOwnerLedger.execute,List.foldl_append]
      exact later.route.trans (by rw [show a.world.routes=execute s.routes a.hooks from now.route]; rfl)
    · have left := now.stock
      have right := later.stock
      change (stored a.world.donors).card+a.released=(stored s.donors).card+a.entered at left
      change (stored b.world.donors).card+b.released=(stored a.world.donors).card+b.entered at right
      change (stored b.world.donors).card+(a.released+b.released)=(stored s.donors).card+(a.entered+b.entered)
      omega
    · have left := now.depth
      have right := later.depth
      change mass a.world.routes=mass s.routes+a.released at left
      change mass b.world.routes=mass a.world.routes+b.released at right
      change mass b.world.routes=mass s.routes+(a.released+b.released)
      omega
    · have left := now.measured
      have right := later.measured
      change a.work+NativeDonorBank.potential a.world.donors+771*a.restore+1294*treeCharge s ≤
        NativeDonorBank.potential s.donors+15*1+57*a.raw+8*a.released+1294*treeCharge a.world at left
      change b.work+NativeDonorBank.potential b.world.donors+771*b.restore+1294*treeCharge a.world ≤
        NativeDonorBank.potential a.world.donors+15*tail.length+57*b.raw+8*b.released+1294*treeCharge b.world at right
      change a.work+b.work+NativeDonorBank.potential b.world.donors+771*(a.restore+b.restore)+1294*treeCharge s ≤
        NativeDonorBank.potential s.donors+15*(tail.length+1)+57*(a.raw+b.raw)+8*(a.released+b.released)+1294*treeCharge b.world
      omega

/-- No bank, amount, ownership, batch-disjointness, or capacity witness is an
input. Donor work and every positive restore have the paper's per-body entropy
and light-depth bound. Actual ticket entrances are bounded by the native light
paths, even for schedules that repeatedly attempt duplicate registrations. -/
theorem body {g : MarkTree.Tree ℝ} (idx : NativeCutPatches.Index g) (address : Site n → MarkTree.Site g)
    (lo : Nat) (events : List (Event n m W)) :
    let s := initial idx address lo m W
    let out := run s events
    let levels := (NativePassiveDeltas.leaves g).log2+1
    out.released ≤ n*levels ∧ out.entered ≤ n+n*levels ∧
    out.work+771*out.restore ≤ 15*events.length+57*out.raw+8*(n*levels)+1294*(n*(n.log2+4*levels)) := by
  let s := initial idx address lo m W
  let out := run s events
  have all := run_checked s (initial_good idx address lo) events
  have bound := NativeOwnerLedger.routed_budget idx address 0 lo out.hooks (Finset.univ : Finset (Site n))
  have traversals := NativeBankAdmissions.mass_bounded idx address lo out.hooks
  have final : out.world.routes = execute (NativeOwnerLedger.seed idx address 0 lo) out.hooks := all.route
  rw [←final] at bound traversals
  have seed (x : Site n) : s.routes.get x=⟨NativeWarmPaths.lightChildren idx (address x) lo,[],0,false⟩ :=
    Vector.getElem_ofFn x.isLt
  have emptyMass : mass s.routes=0 := by simp [mass,seed]
  have emptyStock : (stored s.donors).card=0 := by simp [s,initial,stored,NativeDonorBank.empty,Vector.get]
  have noCredit : HandledHeap.potential (HandledHeap.empty n)=0 := by
    apply Finset.sum_eq_zero
    intro x _
    change (if (HandledHeap.empty n).live.get x then (_:Nat) else 0) = 0
    simp [HandledHeap.empty,Vector.get]
  have emptyPotential : NativeDonorBank.potential s.donors=0 := by
    simp [s,initial,NativeDonorBank.potential,NativeDonorBank.empty,HeapDeleteCost.workPotential,HandledHeap.blank,
      noCredit,Vector.get]
  have occupied : (stored out.world.donors).card ≤ n := by simpa using Finset.card_le_univ (stored out.world.donors)
  have stocks := all.stock
  have length := all.depth
  have cost := all.measured
  change (stored out.world.donors).card+out.released=(stored s.donors).card+out.entered at stocks
  change mass out.world.routes=mass s.routes+out.released at length
  change out.work+NativeDonorBank.potential out.world.donors+771*out.restore+1294*treeCharge s ≤
    NativeDonorBank.potential s.donors+15*events.length+57*out.raw+8*out.released+1294*treeCharge out.world at cost
  simp only [Finset.card_univ,Fintype.card_fin] at bound
  change treeCharge out.world≤n*(n.log2+4*((NativePassiveDeltas.leaves g).log2+1)) at bound
  let levels := (NativePassiveDeltas.leaves g).log2+1
  change out.released≤n*levels ∧ out.entered≤n+n*levels ∧
    out.work+771*out.restore≤15*events.length+57*out.raw+8*(n*levels)+1294*(n*(n.log2+4*levels))
  dsimp only [levels]
  omega

end UndirectedSSSP.NativeBodyDonors
