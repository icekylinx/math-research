import NativeSoftBodyGrowingAt
import NativeSoftBodyMasterDrain

/-! Drain one actual warm master at a retained leaf. Initializing a nonmatching
group puts its index on the list to be closed in this callback. A matching
child remains suspended across observations. The next iteration sees the
single master produced by the previous one. -/

noncomputable section
namespace UndirectedSSSP.NativeSoftBodyGrowingPoll
open NativeSoftBodyGrowingAt (Bank decision perform)
open NativeSoftBodyFusedOccurrence (At)
open NativeSoftBodyFusedRoster (Directory prepare target)
open NativeSoftBodyFusedLayout (Layout)
open NativeWarmCharges (balance)
open NativeDonorBank (set read_set)
open NativeWarmHook (Decision)
open MarkTree (Site)
variable {g : MarkTree.Tree ℝ} (v : NativeVirtualTree.View g) (p : NativeWarmPaths.Spine v.tree)
variable (physical : NativeColdGeometry.View A none g) (body : Fin n→Option (Fin b)) (compare : DecidableLE ℝ)

structure Ready (d : Directory n m) (s : Bank n m b) : Prop where
  master : NativeSoftBodyCountedMaster.Ready s.master
  layout : Layout d.rows s.master.store
  detached : ∀i a,s.active.get i=some a → s.master.store.slots.get i=none

theorem initial (tree : MarkTree.Tree ℝ) (ticket : Fin n→Site tree) (base m : Nat)
    (carry : NativeSoftBodyFrontierTransaction.Carry n b) (d : Directory n m) :
    Ready d (NativeSoftBodyGrowingAt.start tree ticket base m carry) :=
  ⟨NativeSoftBodyCountedMaster.initial _,NativeSoftBodyFusedLayout.empty d.rows,by
    intro i a seen;simp [NativeSoftBodyGrowingAt.start,Vector.get] at seen⟩

def temporary (a : At v p physical) : Decision p.width → List (Fin p.width)
  | .release i _ => if a.address.exit=some i then [] else [i]
  | _ => []

structure Outcome (n m b : Nat) where
  bank : Bank n m b
  closeNow : List (Fin m)
  probes : Nat
  applied : Nat
  stopped : Bool

def loop (src : NativeSoftBodyEulerQueries.Index) (owners : Array Nat) (d : Directory n p.width) (a : At v p physical) :
    Nat → Bank n p.width b → Outcome n p.width b
  | 0,s => ⟨s,[],0,0,false⟩
  | fuel+1,s =>
    let choice := decision src owners a d s.master
    if NativeSoftBodyMasterDrain.enabled s.master.store choice then
      let now := perform body compare src owners d a s choice
      let rest := loop src owners d a fuel now
      ⟨rest.bank,temporary v p physical a choice++rest.closeNow,1+rest.probes,1+rest.applied,rest.stopped⟩
    else ⟨{s with work:=s.work+1},[],1,0,true⟩

def drain (src : NativeSoftBodyEulerQueries.Index) (owners : Array Nat) (d : Directory n p.width)
    (a : At v p physical) (s : Bank n p.width b) :=
  loop v p physical body compare src owners d a (3*p.width+1) s

private theorem legal (src : NativeSoftBodyActiveFrames.Source g) (tickets : Vector (Site v.tree) n) (base : Nat)
    (a : At v p physical) (s : Bank n p.width b) (ok : Ready (prepare v p tickets base) s)
    (act : NativeWarmCharges.Action p.width)
    (ans : decision src.index (NativeCappedFrameOwners.build physical (NativeCutPatches.index g)) a
      (prepare v p tickets base) s.master=.update act) :
    NativeWarmCharges.Admissible (s.master.store.slots.get act.group) act.op := by
  let targets := Vector.ofFn (target p)
  have shape (j : Fin p.width) (e : NativeWarmResidency.Entry) (seen : s.master.store.slots.get j=some e) :
      e.left=NativeWarmHook.side (targets.get j).group ∧ e.width=NativeWarmHook.pitch (targets.get j).group := by
    have old := ok.layout j e seen
    have row : (prepare v p tickets base).rows.get j=NativeSoftBodyFusedIntake.row v p (targets.get j) := Vector.getElem_map ..
    change NativeSoftBodyFusedLayout.Matches ((prepare v p tickets base).rows.get j) e at old
    rwa [row] at old
  apply NativeSoftBodyFusedHook.correction v src p physical a.slot a.fit a.space a.within a.ask a.event a.picked
    a.localSite a.belongs targets s.master.store ok.master.good shape act
  simpa only [decision,NativeSoftBodyGrowingAt.frame,a.address.located,a.address.positioned,prepare,targets] using ans

private theorem update_none (s : NativeSoftBodyCountedMaster.Counted m) (act : NativeWarmCharges.Action m)
    (i : Fin m) (absent : s.store.slots.get i=none)
    (kind : ∃time cut,act.op=.reject time cut) :
    (NativeSoftBodyCountedMaster.step s act).state.store.slots.get i=none := by
  obtain ⟨time,cut,reject⟩ := kind
  change (set s.store.slots act.group (NativeWarmCharges.choose (s.store.slots.get act.group) act.op).1).get i=none
  rw [read_set]
  by_cases eq : i=act.group
  · rw [if_pos eq,←eq,absent,reject];rfl
  · exact (ite_eq_right eq).trans absent

private theorem detach_none (s : NativeSoftBodyCountedMaster.Counted m) (i j : Fin m)
    (known : j=i ∨ s.store.slots.get j=none) :
    (NativeSoftBodyCountedMaster.step s ⟨i,.detach⟩).state.store.slots.get j=none := by
  change (set s.store.slots i (NativeWarmCharges.choose (s.store.slots.get i) .detach).1).get j=none
  rw [read_set]
  by_cases same : j=i
  · rw [if_pos same];cases s.store.slots.get i <;> rfl
  · exact (ite_eq_right same).trans (known.resolve_left same)

theorem decreased (src : NativeSoftBodyActiveFrames.Source g) (tickets : Vector (Site v.tree) n) (base : Nat)
    (a : At v p physical) (s : Bank n p.width b) (ok : Ready (prepare v p tickets base) s)
    (choice : Decision p.width)
    (ans : decision src.index (NativeCappedFrameOwners.build physical (NativeCutPatches.index g)) a
      (prepare v p tickets base) s.master=choice) (enabled : NativeSoftBodyMasterDrain.enabled s.master.store choice=true) :
    let d := prepare v p tickets base
    let next := perform body compare src.index (NativeCappedFrameOwners.build physical (NativeCutPatches.index g)) d a s choice
    Ready d next ∧ balance next.master.store+1≤balance s.master.store := by
  let d := prepare v p tickets base
  cases choice with
  | stop => contradiction
  | update act =>
    have correct := legal v p physical src tickets base a s ok act ans
    have kind := NativeSoftBodyFusedMaster.update_shape _ _ _ _ _ _ _ _ act ans
    have after_ := (NativeSoftBodyCountedMaster.paid s.master ok.master act correct s.master.live le_rfl).1
    have shape := NativeSoftBodyFusedLayout.change d.rows s.master.store ok.layout act (by
      obtain ⟨time,cut,eq⟩ := kind
      intro e h;rw [eq] at h;contradiction)
    have drop := (NativeSoftBodyWarmPoll.decreases s.master.store ok.master.good act enabled).1
    exact ⟨⟨after_,shape,fun i a stored => update_none s.master act i (ok.detached i a stored) kind⟩,drop⟩
  | release i cut =>
    obtain ⟨e,resident,passes⟩ := NativeSoftBodyFusedMaster.release_min _ _ _ _ _ _ _ _ i cut ans
    have inactive : s.active.get i=none := by
      cases saved : s.active.get i with
      | none => rfl
      | some old => have absent := ok.detached i old saved;rw [resident] at absent;contradiction
    let act : NativeWarmCharges.Action p.width := ⟨i,.detach⟩
    have admissible : NativeWarmCharges.Admissible (s.master.store.slots.get i) act.op := by
      cases s.master.store.slots.get i <;> trivial
    have valid := (NativeSoftBodyCountedMaster.paid s.master ok.master act admissible s.master.live le_rfl).1
    have shape := NativeSoftBodyFusedLayout.change d.rows s.master.store ok.layout act (by intro e bad;cases bad)
    have credit := NativeWarmCharges.balance_change s.master.store act s.master.live
    change balance (NativeSoftBodyCountedMaster.step s.master act).state.store +
      NativeWarmCharges.reserve (s.master.store.slots.get i) =
      balance s.master.store + NativeWarmCharges.reserve (NativeWarmCharges.choose (s.master.store.slots.get i) .detach).1 at credit
    rw [resident] at credit
    simp only [NativeWarmCharges.reserve,NativeWarmCharges.choose,Nat.add_zero] at credit
    simp only [perform,inactive]
    refine ⟨⟨valid,shape,?_⟩,?_⟩
    · intro j ticket found
      apply detach_none
      by_cases same : j=i
      · exact .inl same
      · exact .inr (ok.detached j ticket (by simpa only [read_set,ite_eq_right same] using found))
    · change balance (NativeSoftBodyCountedMaster.step s.master act).state.store+1≤balance s.master.store
      omega

theorem bounded (src : NativeSoftBodyActiveFrames.Source g) (tickets : Vector (Site v.tree) n) (base : Nat)
    (a : At v p physical) (fuel : Nat) (s : Bank n p.width b) (ok : Ready (prepare v p tickets base) s) :
    let d := prepare v p tickets base
    let owners := NativeCappedFrameOwners.build physical (NativeCutPatches.index g)
    let out := loop v p physical body compare src.index owners d a fuel s
    Ready d out.bank ∧ out.applied+balance out.bank.master.store≤balance s.master.store ∧
      out.probes≤out.applied+1 ∧ out.closeNow.length≤out.applied ∧
      (balance s.master.store<fuel → out.stopped=true) := by
  let d := prepare v p tickets base
  let owners := NativeCappedFrameOwners.build physical (NativeCutPatches.index g)
  induction fuel generalizing s with
  | zero => exact ⟨ok,by simp [loop],by simp [loop],le_rfl,by omega⟩
  | succ fuel ih =>
    let choice := decision src.index owners a d s.master
    by_cases enabled : NativeSoftBodyMasterDrain.enabled s.master.store choice=true
    · let first := perform body compare src.index owners d a s choice
      have now := decreased v p physical body compare src tickets base a s ok choice rfl enabled
      obtain ⟨good,spent,checked,queued,done_⟩ := ih first now.1
      have loss : balance first.master.store+1≤balance s.master.store := now.2
      let tail := loop v p physical body compare src.index owners d a fuel first
      have short : (temporary v p physical a choice).length≤1 := by
        cases choice <;> simp only [temporary] <;> first | exact (by decide : 0≤1) |
          (split <;> first | exact (by decide : 0≤1) | exact (by decide : 1≤1))
      change tail.applied+balance tail.bank.master.store≤balance first.master.store at spent
      change tail.probes≤tail.applied+1 at checked
      change tail.closeNow.length≤tail.applied at queued
      change (balance first.master.store<fuel → tail.stopped=true) at done_
      simp only [loop,show NativeSoftBodyMasterDrain.enabled s.master.store
        (decision src.index (NativeCappedFrameOwners.build physical (NativeCutPatches.index g)) a (prepare v p tickets base) s.master)=true from enabled,ite_true]
      refine ⟨good,?_,?_,?_,?_⟩
      · change 1+tail.applied+balance tail.bank.master.store≤balance s.master.store;omega
      · change 1+tail.probes≤1+tail.applied+1;omega
      · change (temporary v p physical a choice++tail.closeNow).length≤1+tail.applied
        rw [List.length_append];omega
      · intro room;apply done_;omega
    · simp only [loop,show ¬NativeSoftBodyMasterDrain.enabled s.master.store
        (decision src.index (NativeCappedFrameOwners.build physical (NativeCutPatches.index g)) a (prepare v p tickets base) s.master)=true from enabled,Bool.false_eq_true,ite_false]
      exact ⟨⟨ok.master,ok.layout,ok.detached⟩,by simp,le_rfl,le_rfl,fun _ => trivial⟩

theorem finished (src : NativeSoftBodyActiveFrames.Source g) (tickets : Vector (Site v.tree) n) (base : Nat)
    (a : At v p physical) (s : Bank n p.width b) (ok : Ready (prepare v p tickets base) s) :
    let out := drain v p physical body compare src.index (NativeCappedFrameOwners.build physical (NativeCutPatches.index g))
      (prepare v p tickets base) a s
    out.stopped=true ∧ out.probes+balance out.bank.master.store≤1+balance s.master.store ∧
      out.closeNow.length≤out.applied := by
  obtain ⟨_,loss,tests,queue,stopped⟩ := bounded v p physical body compare src tickets base a (3*p.width+1) s ok
  dsimp only [drain]
  exact ⟨stopped (Nat.lt_succ_of_le (NativeSoftBodyWarmPoll.capacity _)),by omega,queue⟩

end UndirectedSSSP.NativeSoftBodyGrowingPoll
