import NativeCappedCallTrace
import NativeCappedFrontierScan

/-! Every recorded pivot call has the actual bank, price frontier and untouched rank interval at its point of entry. -/
noncomputable section
set_option maxHeartbeats 2300000
set_option quotPrecheck false
namespace UndirectedSSSP.NativeCappedCallGuard

open scoped NNReal
open NativeColdPhysical (State)
open NativeColdOffers (Handles)
open NativeClockMachine (Frame)
open NativeColdOrder (Acc Service hot length)
open NativeColdIntervals (Range Includes Within)
open NativeColdPivot (Directory Pivot)
open NativeGapRelease (Children)
open NativeClockGaps (Anchors)
open NativeCappedFenceSweep (Bank Needs Protect)
open NativeCappedPartitionStep (Idle)
open NativeCappedSpatial (MemoOK Untouched EqualAt Local)
open NativeCappedEffects (Band)
open NativeCappedResidency (Cold Returned)
open NativeCappedBandFrontier (Frontier)
open NativeSplitBlocks (Index)
open OriginalOutput (Graph)
local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock
variable {full : MarkTree.Tree ℝ}
variable {A T V I M : Type} [DecidableEq A] {G : Graph V ℝ≥0 I} {pts : Anchors A V} {zone : Range h}
variable (bands : NativeColdBands.Children zone m) (slots : Handles A h) (leaders : Array (Index h))
variable (gaps : Children G pts m) (d : Directory h m) (f : Frame w) (owns : Fin (m+1) → A → Prop)
variable (need : Needs h m M) (ok : MemoOK A M m) (serve : Service A T full h m M) (P : State A T full h → Prop)
local notation "step_" => NativeColdForce.step (T:=T) (g:=full) slots leaders gaps d f

variable (laws : NativeCappedFrontierScan.Laws bands slots leaders gaps d f owns need ok serve P)
include laws
private theorem context (fuel : Nat) (i j : Fin (m+1)) (ord : i.val≤j.val) (a : Acc A T full h m M) (mask : Index h → Prop)
    (cold : ∀v,Band i j v → Cold owns v a) (enough : length (bands.span i j ord)≤fuel) (bank : Bank slots a.state mask) (idle : Idle mask (bands.span i j ord)) :
    let r := bands.span i j ord
    let b := NativeCappedSweep.scan step_ d serve fuel r a
    (∀v,¬Band i j v → EqualAt owns v a b) ∧
     ∃next,Bank slots b.state next ∧ Protect r.first.val (r.last.val+1) mask next := by
  intro r b
  have facts := NativeCappedRangeState.scan bands slots leaders gaps d laws.indexed f owns ok laws.local_ serve laws.returned fuel i j ord a cold enough
  obtain ⟨after_,_,actual⟩ := NativeCappedFenceScan.scan slots leaders gaps d f serve need laws.fences fuel r a mask bank idle
  exact ⟨fun v away => NativeCappedSpatial.unchanged bands owns ok facts v away,after_,actual.bank,actual.protect⟩

variable (goal : NativeCappedCallTrace.Call A T M full h m → Prop)
variable (issued : ∀(p : Pivot A h m),f.slice.Contains p.key → ∀(s : State A T full h) mask,Bank slots s mask →
    Idle mask (d.bounds.get p.index) → Untouched owns p.index s.store.machine.finished → Frontier owns f p.index.val s → P s →
    goal ⟨p.index,serve.first p,s⟩)
include issued
theorem scan (fuel : Nat) (i j : Fin (m+1)) (ord : i.val≤j.val) (a : Acc A T full h m M) (mask : Index h → Prop)
    (cold : ∀v,Band i j v → Cold owns v a) (enough : length (bands.span i j ord)≤fuel) (bank : Bank slots a.state mask) (idle : Idle mask (bands.span i j ord))
    (now : Frontier owns f i.val a.state) (old : P a.state) :
    ∀e∈NativeCappedCallTrace.scan step_ d serve fuel (bands.span i j ord) a,goal e := by
  induction fuel generalizing i j a mask with
  | zero => unfold length at enough;omega
  | succ fuel ih =>
    let r := bands.span i j ord
    let out := step_ r a.opened a.state
    change length r≤fuel+1 at enough
    cases picked : out.pivot with
    | none =>
      simp only [NativeCappedCallTrace.scan,show (step_ (bands.span i j ord) a.opened a.state).pivot=none from picked,List.not_mem_nil,false_implies,implies_true]
    | some p =>
      let k := p.index
      let sub := d.bounds.get k
      let next := {a with state:=out.physical,opened:=out.opened,probes:=a.probes+1,starts:=a.starts+1}
      have atK : sub=bands.row k := laws.indexed k
      have within_ : Within r sub := NativeColdForce.position slots leaders gaps d f r a.opened a.state picked
      obtain ⟨ik,kj⟩ := (NativeCappedBands.members bands i j k ord).mp (atK ▸ within_)
      have short := NativeColdOrder.excludes r sub within_
      have forms := NativeCappedPartitionStep.formed slots leaders gaps d f r a.opened a.state bank.1 bank.2
      let split := NativeColdIntervals.after mask sub
      have ready : Bank slots next.state split := by
        have formed := forms.2;change NativeSplitInvariant.Correct 3 h out.physical.store.bank (NativeColdPivot.mask mask d out.pivot) at formed
        rw [picked] at formed;exact ⟨forms.1,formed⟩
      have spans := NativeCappedPartitionStep.pieces slots leaders gaps d f r a.opened a.state p picked idle
      have flag := NativeCappedMarks.actual slots gaps d f leaders r a.opened a.state
      have bits : NativeCappedMarks.Flags a.opened out := flag.2
      simp only [NativeCappedMarks.Flags,picked] at bits
      have future := NativeCappedBandFrontier.paid owns f slots leaders gaps d laws.inside r a.opened a.state i.val now
      have log := laws.charge r a.opened a.state old
      have still (q : Fin (m+1)) (inside : Band i j q) (ne : q≠k) : Cold owns q next := by
        refine ⟨?_,fun b there => (congrFun flag.1 b).trans ((cold q inside).2 b there)⟩
        change out.opened.get q=false;rw [bits.2,NativeCappedMarks.get,ite_eq_right ne];exact (cold q inside).1
      let left := if before : r.first.val<sub.first.val then NativeCappedSweep.scan step_ d serve fuel (NativeColdIntervals.left r sub before) next else next
      let triggers := if before : r.first.val<sub.first.val then NativeCappedCallTrace.scan step_ d serve fuel (NativeColdIntervals.left r sub before) next else []
      have leftDone : (∀e∈triggers,goal e) ∧ Frontier owns f k.val left.state ∧ P left.state ∧ (∀v,k.val≤v.val → EqualAt owns v next left) ∧
          ∃c1,Bank slots left.state c1 ∧ Protect r.first.val sub.first.val split c1 := by
        dsimp only [left,triggers];split
        · rename_i before
          obtain ⟨u,iu,prev,eq⟩ := NativeCappedBands.left bands i k j ik kj (atK ▸ before)
          have scopeEq : NativeColdIntervals.left r sub before=bands.span i u iu := by simpa only [sub,laws.indexed] using eq
          have price : length (bands.span i u iu)≤fuel := by have lim:=short.1 before;rw [scopeEq] at lim;omega
          have live : Idle split (bands.span i u iu) := scopeEq ▸ spans.2.1 before
          have clear (v) (belong : Band i u v) : Cold owns v next := by
            have last : v.val<k.val := by have le:=belong.2;omega
            exact still v ⟨belong.1,last.le.trans kj⟩ (fun e => last.ne (congrArg Fin.val e))
          have checked := ih i u iu next split clear price ready live future log
          have time := NativeCappedFrontierScan.scan bands slots leaders gaps d f owns need ok serve P laws fuel i u iu next split clear price ready live future log
          obtain ⟨away,cm,after_,keep⟩ := context bands slots leaders gaps d f owns need ok serve P laws fuel i u iu next split clear price ready live
          rw [scopeEq]
          refine ⟨checked,?_,time.2,fun v le => away v (fun b => by have lim:=b.2;omega),cm,after_,?_⟩
          · exact prev ▸ time.1
          · have ends : (bands.span i u iu).last.val+1=sub.first.val := by rw [←scopeEq];change sub.first.val-1+1=sub.first.val;omega
            rw [←ends];exact keep
        · rename_i no
          have same : i.val=k.val := le_antisymm ik (Nat.le_of_not_gt (fun lt => no (atK ▸ ((bands.residuals i k j ik kj).1.mpr lt))))
          exact ⟨fun _ h => (List.not_mem_nil h).elim,same ▸ future,log,fun _ _ => ⟨rfl,fun _ _ => rfl⟩,split,ready,fun _ _ h => h⟩
      obtain ⟨checkedLeft,clock1,hist1,unused,c1,bank1,keep1⟩ := leftDone
      have kfresh : Untouched owns k left.state.store.machine.finished := fun b own => ((unused k le_rfl).2 b own).trans ((congrFun flag.1 b).trans ((cold k ⟨ik,kj⟩).2 b own))
      have pivotIdle := keep1 sub (.inr le_rfl) spans.1
      have admitted := NativeCappedMarks.admitted slots gaps d f leaders r a.opened a.state picked
      have visit := laws.fresh p admitted left.state c1 bank1 pivotIdle kfresh clock1 hist1
      let mid := hot serve k (serve.first p) left
      obtain ⟨c2,bank2,keep2,_⟩ := laws.fences p left.state c1 bank1 pivotIdle
      have returned := laws.returned p admitted left.state kfresh
      have center := issued p admitted left.state c1 bank1 pivotIdle kfresh clock1 hist1
      simp only [NativeCappedCallTrace.scan,show (step_ (bands.span i j ord) a.opened a.state).pivot=some p from picked]
      intro e hit
      rcases List.mem_append.mp hit with earlier|later
      · exact checkedLeft e earlier
      rcases List.mem_cons.mp later with rfl|after_
      · exact center
      split at after_
      · rename_i edge
        obtain ⟨u,uj,succ,eq⟩ := NativeCappedBands.right bands i k j ik kj (atK ▸ edge)
        let rect := NativeColdIntervals.right r sub edge
        have scopeEq : rect=bands.span u j uj := by simpa only [rect,sub,laws.indexed] using eq
        have price : length (bands.span u j uj)≤fuel := by have lim:=short.2 edge;change length rect<_ at lim;rw [scopeEq] at lim;omega
        have valid := keep2 rect (.inr le_rfl) (keep1 rect (.inr (Nat.le_succ_of_le sub.ordered)) (spans.2.2 edge))
        have clear (v) (belong : Band u j v) : Cold owns v mid := by
          have late : k.val<v.val := by have le:=belong.1;omega
          have ne : v≠k := fun e => late.ne (congrArg Fin.val e.symm)
          have clear := still v ⟨ik.trans late.le,belong.2⟩ ne
          exact ⟨(unused v late.le).1.trans clear.1,fun b own => (returned.1 v ne b own).trans (((unused v late.le).2 b own).trans (clear.2 b own))⟩
        change e∈NativeCappedCallTrace.scan step_ d serve fuel rect mid at after_
        rw [scopeEq] at after_
        exact ih u j uj mid c2 clear price bank2 (scopeEq ▸ valid) (succ ▸ visit.1) visit.2 e after_
      · cases after_

end UndirectedSSSP.NativeCappedCallGuard
