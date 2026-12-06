import NativeSoftBodyMasterDrain
import NativeSoftBodyMasterCredits

/-! Execute sparse changes, captured header installations and physical
master probes on one persistent heavy path. Each operation receives
the state left by the preceding operation. -/
noncomputable section
namespace UndirectedSSSP.NativeSoftBodyFusedRun
open NativeSoftBodyFusedLedger (Bill Receipt Sound)
open NativeSoftBodyFusedDonor (State)
open NativeSoftBodyFusedRoster (Directory prepare)
open NativeSoftBodyFusedOccurrence (At)
open NativeWarmPaths (Spine)
open NativeColdGeometry (View)
open NativeClockBlueprint (size)
open NativeWarmCharges (unit)
open MarkTree (Site)
variable {g : MarkTree.Tree ℝ} (v : NativeVirtualTree.View g) (p : Spine v.tree)
variable (tickets : Vector (Site v.tree) n) (base : Nat) (src : NativeSoftBodyActiveFrames.Source g) (physical : View A none g)

inductive Event (n : Nat) (p : Spine v.tree) (physical : View A none g)
  | offer (x : Fin n) (key : ℝ)
  | install (i : Fin p.width) (page : NativeSoftBodyWarmProgram.Page (size g))
  | probe (one : At v p physical)

structure Output (n m : Nat) where
  state : State n m
  bill : Bill
  unplaced : List (Fin n × ℝ)
  hooks : List (NativeOwnerLedger.Hook n)

variable (compare : DecidableLE ℝ)
def step (directory : Directory n p.width) (frameOwners : Array Nat) (s : State n p.width) : Event v n p physical → Output n p.width
  | .offer x k =>
    let out := NativeSoftBodyFusedRoster.submit directory s x k
    ⟨out.state,{work:=out.work,offers:=1},out.unplaced.toList,[]⟩
  | .install i headers =>
    let out := NativeSoftBodyFusedIntake.install frameOwners headers directory.rows s i
    ⟨out.state,{work:=out.work,openings:=1,installs:=out.installs},[],[]⟩
  | .probe a =>
    let out := NativeSoftBodyMasterDrain.drain v p src physical compare frameOwners directory a s
    ⟨out.state,out.bill,[],out.hooks⟩

def run (directory : Directory n p.width) (frameOwners : Array Nat) (s : State n p.width) : List (Event v n p physical) → Output n p.width
  | [] => ⟨s,{},[],[]⟩
  | e::events =>
    let first := step v p src physical compare directory frameOwners s e
    let next := run directory frameOwners first.state events
    ⟨next.state,first.bill.add next.bill,first.unplaced++next.unplaced,first.hooks++next.hooks⟩

theorem one (s : State n p.width) (ok : Sound (prepare v p tickets base).rows s)
    (e : Event v n p physical) :
    let d := prepare v p tickets base
    let out := step v p src physical compare d (NativeCappedFrameOwners.build physical (NativeCutPatches.index g)) s e
    Sound d.rows out.state ∧ Receipt s out.state out.bill := by
  cases e with
  | offer x k => exact NativeSoftBodyFusedLedger.offer _ s ok x k
  | install i headers => exact NativeSoftBodyFusedLedger.opening _ headers _ s ok i
  | probe a =>
    have priced := NativeSoftBodyMasterDrain.finished v p src physical compare tickets base a s ok
    exact ⟨priced.1,priced.2.1⟩

theorem all (s : State n p.width) (ok : Sound (prepare v p tickets base).rows s)
    (events : List (Event v n p physical)) :
    let d := prepare v p tickets base
    let out := run v p src physical compare d (NativeCappedFrameOwners.build physical (NativeCutPatches.index g)) s events
    Sound d.rows out.state ∧ Receipt s out.state out.bill := by
  induction events generalizing s with
  | nil => exact ⟨ok,NativeSoftBodyFusedLedger.idle s⟩
  | cons e es ih =>
    obtain ⟨mid,one⟩ := one v p tickets base src physical compare s ok e
    obtain ⟨last,rest⟩ := ih _ mid
    exact ⟨last,NativeSoftBodyFusedLedger.compose one rest⟩

def probes : Event v n p physical → Nat
  | .probe _ => 1
  | _ => 0

def observations (events : List (Event v n p physical)) := (events.map (probes v p physical)).sum

private theorem single (s : State n p.width) (ok : Sound (prepare v p tickets base).rows s)
    (e : Event v n p physical) :
    let d := prepare v p tickets base
    let owners := NativeCappedFrameOwners.build physical (NativeCutPatches.index g)
    let out := step v p src physical compare d owners s e
    out.bill.probes+NativeWarmCharges.balance out.state.master≤
      NativeWarmCharges.balance s.master+probes v p physical e+3*out.bill.installs := by
  cases e with
  | offer x k =>
    simpa only [step,probes,Nat.zero_add,Nat.add_zero,Nat.mul_zero] using NativeSoftBodyMasterCredits.submitted (prepare v p tickets base) s x k
  | install i header =>
    simpa only [step,probes,Nat.zero_add,Nat.add_zero] using NativeSoftBodyMasterCredits.installed
      (NativeCappedFrameOwners.build physical (NativeCutPatches.index g)) header (prepare v p tickets base).rows s i
  | probe a =>
    have reads := (NativeSoftBodyMasterDrain.finished v p src physical compare tickets base a s ok).2.2.1
    apply Nat.le_trans reads
    exact Nat.le_add_right _ _

theorem observed (s : State n p.width) (ok : Sound (prepare v p tickets base).rows s)
    (events : List (Event v n p physical)) :
    let d := prepare v p tickets base
    let owners := NativeCappedFrameOwners.build physical (NativeCutPatches.index g)
    let out := run v p src physical compare d owners s events
    out.bill.probes+NativeWarmCharges.balance out.state.master≤NativeWarmCharges.balance s.master+
      observations v p physical events+3*out.bill.installs := by
  induction events generalizing s with
  | nil => simp [run,observations]
  | cons e es ih =>
    let d := prepare v p tickets base
    let dir := NativeCappedFrameOwners.build physical (NativeCutPatches.index g)
    let first := step v p src physical compare d dir s e
    let tail := run v p src physical compare d dir first.state es
    have a := single v p tickets base src physical compare s ok e
    have b := ih first.state (one v p tickets base src physical compare s ok e).1
    change first.bill.probes+NativeWarmCharges.balance first.state.master≤NativeWarmCharges.balance s.master+probes v p physical e+
      3*first.bill.installs at a
    change tail.bill.probes+NativeWarmCharges.balance tail.state.master≤NativeWarmCharges.balance first.state.master+
      observations v p physical es+3*tail.bill.installs at b
    change first.bill.probes+tail.bill.probes+NativeWarmCharges.balance tail.state.master≤NativeWarmCharges.balance s.master+
      (probes v p physical e+observations v p physical es)+3*(first.bill.installs+tail.bill.installs)
    omega

def body (events : List (Event v n p physical)) :=
  let d := prepare v p tickets base
  let initial := NativeSoftBodyFusedIntake.initial v.tree tickets.get base p.width
  run v p src physical compare d (NativeCappedFrameOwners.build physical (NativeCutPatches.index g)) initial events

theorem charged (events : List (Event v n p physical)) :
    let result := body v p tickets base src physical compare events
    let costs := result.bill
    let levels := (NativePassiveDeltas.leaves v.tree).log2+1
    costs.released≤n*levels ∧
    costs.work+771*costs.restored≤138*costs.offers+32*costs.openings+47*costs.probes+
      unit p.width*(3*costs.installs)+8*(n*levels)+1294*(n*(n.log2+4*levels)) := by
  let d := prepare v p tickets base
  let initial := NativeSoftBodyFusedIntake.initial v.tree tickets.get base p.width
  have seed := NativeSoftBodyFusedIntake.started v.tree tickets.get base p.width
  have ready : Sound d.rows initial := ⟨seed.1,seed.2,NativeSoftBodyFusedLayout.empty _⟩
  apply NativeSoftBodyFusedLedger.closed v.tree tickets.get base p.width
  exact (all v p tickets base src physical compare initial ready events).2

theorem total (events : List (Event v n p physical)) :
    let result := body v p tickets base src physical compare events
    let costs := result.bill
    let levels := (NativePassiveDeltas.leaves v.tree).log2+1
    costs.probes≤observations v p physical events+3*costs.installs ∧
    costs.work+771*costs.restored≤138*costs.offers+32*costs.openings+47*(observations v p physical events+3*costs.installs)+
      unit p.width*(3*costs.installs)+8*(n*levels)+1294*(n*(n.log2+4*levels)) := by
  let d := prepare v p tickets base
  let initial := NativeSoftBodyFusedIntake.initial v.tree tickets.get base p.width
  have seed := NativeSoftBodyFusedIntake.started v.tree tickets.get base p.width
  have ready : Sound d.rows initial := ⟨seed.1,seed.2,NativeSoftBodyFusedLayout.empty _⟩
  have polls := observed v p tickets base src physical compare initial ready events
  have empty_ : NativeWarmCharges.balance initial.master=0 := by
    simp [initial,NativeSoftBodyFusedIntake.initial,NativeWarmCharges.empty,NativeWarmCharges.balance,NativeWarmCharges.reserve,Vector.get]
  let result := body v p tickets base src physical compare events
  change result.bill.probes+NativeWarmCharges.balance result.state.master≤NativeWarmCharges.balance initial.master+
    observations v p physical events+3*result.bill.installs at polls
  rw [empty_,Nat.zero_add] at polls
  have paid := (charged v p tickets base src physical compare events).2
  change result.bill.work+771*result.bill.restored≤138*result.bill.offers+32*result.bill.openings+47*result.bill.probes+
    unit p.width*(3*result.bill.installs)+8*_+1294*_ at paid
  refine ⟨?_,?_⟩
  · change result.bill.probes≤observations v p physical events+3*result.bill.installs
    omega
  change result.bill.work+771*result.bill.restored≤138*result.bill.offers+32*result.bill.openings+
    47*(observations v p physical events+3*result.bill.installs)+unit p.width*(3*result.bill.installs)+8*_+1294*_
  omega

end UndirectedSSSP.NativeSoftBodyFusedRun
