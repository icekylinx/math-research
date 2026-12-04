import NativeCappedFenceSweep
import NativeCappedFenceFrame

/-! A selected pivot supplies its own persistent seed certificate before
the left residual runs. The actual delayed child service consumes that
certificate on the returned bank and carries its priced state onward. -/

noncomputable section
set_option maxHeartbeats 1600000
namespace UndirectedSSSP.NativeCappedLicensedScan

open scoped NNReal
open NativeColdPhysical (State)
open NativeColdOffers (Handles)
open NativeColdOrder (Item Acc Service)
open NativeColdIntervals (Range Within)
open NativeColdPivot (Directory Pivot)
open NativeClockMachine (Frame)
open NativeClockGaps (Anchors)
open NativeGapRelease (Children)
open NativeCappedPartitionStep (Idle)
open NativeCappedFenceSweep (Bank Needs Run Visit Result Outside Protect Good)
open NativeSplitBlocks (Index)
open OriginalOutput (Graph)
variable {A T V I M : Type} [DecidableEq A] {G : Graph V ℝ≥0 I} {pts : Anchors A V}
variable (slots : Handles A h) (leaders : Array (Index h)) (c : Children G pts m) (d : Directory h m) (f : Frame w)
variable (serve : Service A T g h m M) (need : Needs h m M)

local notation "step_" => NativeColdForce.step slots leaders c d f

omit [DecidableEq A] in
private theorem stayed {slots : Handles A h} {d : Directory h m} {need : Needs h m M} (r : Range h)
    (a t : Acc A T g h m M) {cuts : Index h → Prop} (bank : Bank slots t.state cuts)
    (same : t.reverse=.cold r::a.reverse) (valid : Idle cuts r) :
    Run slots d need r.first.val (r.last.val+1) cuts a t := by
  refine ⟨cuts,[.cold r],bank,fun _ _ e => e,?_,by simp,?_,?_⟩
  · exact same
  · intro p mem;obtain rfl := List.mem_singleton.mp mem;exact ⟨le_rfl,Nat.lt_succ_self _⟩
  · intro p mem;obtain rfl := List.mem_singleton.mp mem;exact (NativeCappedFenceSweep.cold ..).mpr valid

variable (zone : Range h) (P : State A T g h → Prop) (Seed : Pivot A h m → Prop)

structure Laws : Prop where
  charge : ∀r (within_ : Within zone r) tags state mask,Bank slots state mask → Idle mask r → P state →
    let out := NativeColdForce.step slots leaders c d f r tags state
    P out.physical ∧ ∀p,out.pivot=some p → Seed p
  fresh : ∀(p : Pivot A h m),Seed p → ∀(s : State A T g h) (cuts : Index h → Prop),Bank slots s cuts →
    Idle cuts (d.bounds.get p.index) → P s →
    Visit slots d need serve p.index (serve.first p) s cuts ∧ P (serve.visit p.index (serve.first p) s).1

variable (laws : Laws slots leaders c d f serve need zone P Seed)
include laws in
theorem scan (fuel : Nat) (r : Range h) (a : Acc A T g h m M) (cuts : Index h → Prop) (inside : Within zone r)
    (bank : Bank slots a.state cuts) (valid : Idle cuts r) (old : P a.state) :
    let b := NativeCappedSweep.scan step_ d serve fuel r a
    Run slots d need r.first.val (r.last.val+1) cuts a b ∧ P b.state := by
  induction fuel generalizing r a cuts with
  | zero => exact ⟨stayed r a _ bank rfl valid,old⟩
  | succ fuel ih =>
    let out := step_ r a.opened a.state
    have paid := NativeCappedPartitionStep.formed slots leaders c d f r a.opened a.state bank.1 bank.2
    have effect := laws.charge r inside a.opened a.state cuts bank valid old
    cases chosen : out.pivot with
    | none =>
      have good : Bank slots out.physical cuts := by
        have b := paid.2
        change NativeSplitInvariant.Correct 3 h out.physical.store.bank (NativeColdPivot.mask cuts d out.pivot) at b
        rw [chosen] at b;exact ⟨paid.1,b⟩
      simp only [NativeCappedSweep.scan,show (step_ r a.opened a.state).pivot=none from chosen]
      exact ⟨stayed r a _ good rfl valid,effect.1⟩
    | some p =>
      let child := d.bounds.get p.index
      let next := {a with state:=out.physical,opened:=out.opened,probes:=a.probes+1,starts:=a.starts+1}
      let split := NativeColdIntervals.after cuts child
      have arrived : Bank slots next.state split := by
        have b := paid.2
        change NativeSplitInvariant.Correct 3 h out.physical.store.bank (NativeColdPivot.mask cuts d out.pivot) at b
        rw [chosen] at b;exact ⟨paid.1,b⟩
      have fit : Within r child := NativeColdForce.position slots leaders c d f r a.opened a.state chosen
      have spans := NativeCappedPartitionStep.pieces slots leaders c d f r a.opened a.state p chosen valid
      let early := if lt : r.first.val<child.first.val then NativeCappedSweep.scan step_ d serve fuel (NativeColdIntervals.left r child lt) next else next
      have left_ : Run slots d need r.first.val child.first.val split next early ∧ P early.state := by
        dsimp only [early];split
        · rename_i lt
          let rect := NativeColdIntervals.left r child lt
          have eq : rect.last.val+1=child.first.val := by change child.first.val-1+1=child.first.val;omega
          have in_ : Within zone rect := ⟨inside.1,by change child.first.val-1≤zone.last.val;have le:=child.ordered.trans (fit.2.trans inside.2);omega⟩
          obtain ⟨seen,price⟩ := ih rect next split in_ arrived (spans.2.1 lt) effect.1
          exact ⟨eq ▸ seen,price⟩
        · exact ⟨NativeCappedFenceSweep.skip slots d need _ _ split next arrived,effect.1⟩
      obtain ⟨⟨c1,xs,left_⟩,one⟩ := left_
      have firstLive : Idle c1 child := left_.protect child (.inr le_rfl) spans.1
      let mid := NativeColdOrder.hot serve p.index (serve.first p) early
      obtain ⟨valid_,two⟩ := laws.fresh p (effect.2 p chosen) early.state c1 left_.bank firstLive one
      obtain ⟨c2,ys,middle⟩ := NativeCappedFenceSweep.hot slots d need serve p.index (serve.first p) early c1 valid_
      have first := NativeCappedFenceSweep.join slots d need fit.1 (child.ordered.trans (Nat.le_succ _)) left_ middle
      let late := if lt : child.last.val<r.last.val then NativeCappedSweep.scan step_ d serve fuel (NativeColdIntervals.right r child lt) mid else mid
      have right_ : Run slots d need (child.last.val+1) (r.last.val+1) c2 mid late ∧ P late.state := by
        dsimp only [late];split
        · rename_i lt
          let rect := NativeColdIntervals.right r child lt
          have part : Idle c2 rect := first.protect rect (.inr le_rfl) (spans.2.2 lt)
          have bound : Within zone rect := ⟨by change zone.first.val≤child.last.val+1;have le:=inside.1.trans (fit.1.trans child.ordered);omega,inside.2⟩
          exact ih rect mid c2 bound middle.bank part two
        · exact ⟨NativeCappedFenceSweep.skip slots d need _ _ c2 mid middle.bank,two⟩
      obtain ⟨⟨c3,zs,final_⟩,three⟩ := right_
      have all := NativeCappedFenceSweep.join slots d need (fit.1.trans (child.ordered.trans (Nat.le_succ _))) (Nat.add_le_add_right fit.2 1) first final_
      simp only [NativeCappedSweep.scan,show (step_ r a.opened a.state).pivot=some p from chosen]
      refine ⟨⟨c3,_,all.bank,?_,all.records,all.sorted,all.bounded,all.good⟩,three⟩
      intro other outside old
      apply all.protect other outside
      have saved := NativeCappedPartitionStep.elsewhere slots leaders c d f r a.opened a.state cuts other
        (outside.elim Or.inl (fun right => Or.inr right)) old
      change Idle (NativeColdPivot.mask cuts d out.pivot) other at saved
      rwa [chosen] at saved

end UndirectedSSSP.NativeCappedLicensedScan
