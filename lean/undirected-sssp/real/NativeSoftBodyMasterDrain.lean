import NativeSoftBodyFusedOccurrence
import NativeSoftBodyWarmPoll

/-! At one physical observation, repeatedly remove real winning donors
and repair tentative losers. Every continuation consumes one of the
master credits that was already present. -/
noncomputable section
namespace UndirectedSSSP.NativeSoftBodyMasterDrain
open NativeSoftBodyFusedOccurrence (At)
open NativeSoftBodyFusedRoster (Directory prepare)
open NativeSoftBodyFusedLedger (Sound Receipt Bill)
open NativeSoftBodyFusedDonor (State)
open NativeWarmHook (Decision)
open NativeWarmCharges (balance reserve)
open NativeWarmPaths (Spine)
open NativeColdGeometry (View)
open NativeCutPatches (index)
open MarkTree (Site)
variable {g : MarkTree.Tree ℝ} (v : NativeVirtualTree.View g) (p : Spine v.tree)
variable (src : NativeSoftBodyActiveFrames.Source g) (physical : View A none g) (compare : DecidableLE ℝ)

def poll (owners : Array Nat) (d : Directory n p.width) (a : At v p physical) (s : State n p.width) :=
  NativeSoftBodyFusedMaster.inspect src.index owners (NativeSoftBodyFusedTraversal.terminal a.slot a.window.hi).frames
    a.address.ordinal a.event.key a.address.hook s.master d.groups

def enabled (s : NativeWarmCharges.Store m) : Decision m → Bool
  | .stop => false
  | .release _ _ => true
  | .update act => NativeSoftBodyWarmPoll.enabled s act

structure Output (n m : Nat) where
  state : State n m
  bill : Bill
  hooks : List (NativeOwnerLedger.Hook n)
  answer : Option (Decision m)
  continued : Nat

def loop (owners : Array Nat) (d : Directory n p.width) (a : At v p physical) : Nat → State n p.width → Output n p.width
  | 0,s => ⟨s,{},[],none,0⟩
  | fuel+1,s =>
    let decision := poll v p src physical owners d a s
    if enabled s.master decision then
      let one := NativeSoftBodyFusedDonor.apply compare src.index owners (NativeSoftBodyFusedTraversal.terminal a.slot a.window.hi).frames
        a.address.ordinal d.donor s decision
      let tail := loop owners d a fuel one.state
      ⟨tail.state,(NativeSoftBodyFusedOccurrence.bill one).add tail.bill,one.hooks++tail.hooks,tail.answer,tail.continued+1⟩
    else ⟨s,{work:=1,probes:=1},[],some decision,0⟩

private theorem drop (owners : Array Nat) (d : Directory n p.width) (a : At v p physical) (s : State n p.width)
    (good : Sound d.rows s) (proceed : enabled s.master (poll v p src physical owners d a s)=true) :
    let out := NativeSoftBodyFusedOccurrence.inspect v p src physical compare owners d a s
    balance out.state.master+1≤balance s.master := by
  let decision := poll v p src physical owners d a s
  change enabled s.master decision=true at proceed
  change balance (NativeSoftBodyFusedDonor.apply compare src.index owners (NativeSoftBodyFusedTraversal.terminal a.slot a.window.hi).frames
    a.address.ordinal d.donor s decision).state.master+1≤_
  cases action : decision with
  | stop => simp [action,enabled] at proceed
  | update act =>
    rw [action] at proceed
    exact (NativeSoftBodyWarmPoll.decreases s.master good.good.master act proceed).1
  | release i cut =>
    obtain ⟨e,live,_⟩ := NativeSoftBodyFusedMaster.release_min _ _ _ _ _ _ _ _ _ _ action
    have credit := NativeWarmCharges.balance_change s.master ⟨i,.detach⟩ p.width
    change balance (NativeWarmCharges.step p.width s.master ⟨i,.detach⟩).state+1≤balance s.master
    simp only [live,NativeWarmCharges.choose,reserve,Nat.add_zero] at credit
    omega

private theorem stop (s : State n m) : Receipt s s {work:=1,probes:=1} :=
  ⟨⟨[],rfl⟩,by simp,by simp [Bill.allow];omega⟩

def Cleared (owners : Array Nat) (d : Directory n p.width) (a : At v p physical) (out : Output n p.width) :=
  ∀decision,out.answer=some decision →
    decision=poll v p src physical owners d a out.state ∧ enabled out.state.master decision=false

theorem account (tickets : Vector (Site v.tree) n) (base : Nat) (a : At v p physical)
    (fuel : Nat) (s : State n p.width) (good : Sound (prepare v p tickets base).rows s) :
    let d := prepare v p tickets base
    let owners := NativeCappedFrameOwners.build physical (index g)
    let out := loop v p src physical compare owners d a fuel s
    Sound d.rows out.state ∧ Receipt s out.state out.bill ∧
      out.continued+balance out.state.master≤balance s.master ∧ out.bill.probes≤out.continued+1 ∧
      (balance s.master<fuel → out.answer.isSome=true) ∧ Cleared v p src physical owners d a out := by
  let d := prepare v p tickets base
  let owners := NativeCappedFrameOwners.build physical (index g)
  induction fuel generalizing s with
  | zero => exact ⟨good,NativeSoftBodyFusedLedger.idle s,by simp [loop],by simp [loop],by omega,fun _ h => by contradiction⟩
  | succ fuel ih =>
    let decision := poll v p src physical owners d a s
    by_cases yes : enabled s.master decision=true
    · let one := NativeSoftBodyFusedOccurrence.inspect v p src physical compare owners d a s
      obtain ⟨next,charged⟩ := NativeSoftBodyFusedOccurrence.checked v p tickets base src physical compare a s good
      have loss := drop v p src physical compare owners d a s good yes
      let tail := loop v p src physical compare owners d a fuel one.state
      obtain ⟨final_,paid,decrease,probes,ended,last⟩ := ih one.state next
      simp only [loop,show enabled s.master (poll v p src physical (NativeCappedFrameOwners.build physical (index g)) (prepare v p tickets base) a s)=true from yes,ite_true]
      refine ⟨final_,NativeSoftBodyFusedLedger.compose charged paid,?_,?_,?_,last⟩
      · change tail.continued+1+balance tail.state.master≤balance s.master
        change tail.continued+balance tail.state.master≤balance one.state.master at decrease
        change balance one.state.master+1≤balance s.master at loss
        omega
      · change 1+tail.bill.probes≤tail.continued+1+1
        change tail.bill.probes≤tail.continued+1 at probes
        omega
      · intro fits
        apply ended
        change balance one.state.master+1≤balance s.master at loss
        omega
    · simp only [loop,show ¬enabled s.master (poll v p src physical (NativeCappedFrameOwners.build physical (index g)) (prepare v p tickets base) a s)=true from yes]
      refine ⟨good,stop s,by simp,le_rfl,fun _ => rfl,?_⟩
      intro x selected
      obtain rfl := Option.some.inj selected
      exact ⟨rfl,Bool.eq_false_iff.mpr yes⟩

def drain (owners : Array Nat) (d : Directory n p.width) (a : At v p physical) (s : State n p.width) :=
  loop v p src physical compare owners d a (3*p.width+1) s

theorem finished (tickets : Vector (Site v.tree) n) (base : Nat) (a : At v p physical) (s : State n p.width)
    (good : Sound (prepare v p tickets base).rows s) :
    let d := prepare v p tickets base
    let owners := NativeCappedFrameOwners.build physical (index g)
    let out := drain v p src physical compare owners d a s
    Sound d.rows out.state ∧ Receipt s out.state out.bill ∧
      out.bill.probes+balance out.state.master≤balance s.master+1 ∧
      ∃decision,out.answer=some decision ∧ decision=poll v p src physical owners d a out.state ∧ enabled out.state.master decision=false := by
  obtain ⟨ok,paid,debits,reads,done_,last⟩ := account v p src physical compare tickets base a (3*p.width+1) s good
  have ends := done_ (Nat.lt_succ_of_le (NativeSoftBodyWarmPoll.capacity s.master))
  obtain ⟨decision,answered⟩ := Option.isSome_iff_exists.mp ends
  refine ⟨ok,paid,?_,decision,answered,last _ answered⟩
  unfold drain
  omega

end UndirectedSSSP.NativeSoftBodyMasterDrain
