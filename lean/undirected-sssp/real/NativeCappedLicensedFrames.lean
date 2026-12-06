import NativeCappedLicensedScan
import NativeCappedFenceFrames

/-! The actual sorted roster advances price and seed evidence through
consecutive physical frames while retaining each surviving child's
recursive metric cache. -/

noncomputable section
set_option maxHeartbeats 1400000
namespace UndirectedSSSP.NativeCappedLicensedFrames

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
open NativeCappedFenceSweep (Bank Needs Run Visit Result Outside Protect Good Following Inside area)
open NativeSplitBlocks (Index)
open OriginalOutput (Graph)
variable {A T V I M : Type} [DecidableEq A] {G : Graph V ℝ≥0 I} {pts : Anchors A V}
variable (slots : Handles A h) (leaders : Array (Index h)) (c : Children G pts m) (d : Directory h m) (need : Needs h m M)

variable (zone : Range h) (P : State A T g h → Prop) (Seed : Pivot A h m → Prop)

structure Local (f : Frame w) (serve : Service A T g h m M) : Prop where
  scan : NativeCappedLicensedScan.Laws slots leaders c d f serve need zone P Seed
  warm : ∀i memo (s : State A T g h) (cuts : Index h → Prop),Bank slots s cuts → Good d need cuts (.hot i memo) → P s →
    Visit slots d need serve i memo s cuts ∧ P (serve.visit i memo s).1

theorem piece (f : Frame w) (serve : Service A T g h m M) (laws : Local slots leaders c d need zone P Seed f serve)
    (p : Item M h m) (acc : Acc A T g h m M) (cuts : Index h → Prop) (bank : Bank slots acc.state cuts)
    (within_ : Within zone (area d p)) (live : Good d need cuts p) (old : P acc.state) :
    let out := NativeCappedFenceFrame.applyItem slots leaders c d f serve acc p
    Run slots d need (area d p).first.val ((area d p).last.val+1) cuts acc out ∧ P out.state := by
  cases p with
  | cold r => exact NativeCappedLicensedScan.scan slots leaders c d f serve need zone P Seed laws.scan _ r acc cuts within_ bank ((NativeCappedFenceSweep.cold ..).mp live) old
  | hot i memo =>
    obtain ⟨visit,price⟩ := laws.warm i memo acc.state cuts bank live old
    exact ⟨NativeCappedFenceSweep.hot slots d need serve i memo acc cuts visit,price⟩

theorem sweep (f : Frame w) (serve : Service A T g h m M) (laws : Local slots leaders c d need zone P Seed f serve)
    (items : List (Item M h m)) (lo hi : Nat) (acc : Acc A T g h m M) (cuts : Index h → Prop)
    (bank : Bank slots acc.state cuts) (ordered : items.Pairwise (fun p q => Following (area d p) (area d q)))
    (bounded : ∀p∈items,Inside lo hi (area d p)) (prior : ∀p∈items,Good d need cuts p)
    (contained : ∀p∈items,Within zone (area d p)) (old : P acc.state) :
    let out := NativeCappedSweep.sweep (NativeColdForce.step slots leaders c d f) d serve items acc
    Run slots d need lo hi cuts acc out ∧ P out.state := by
  induction items generalizing lo acc cuts with
  | nil => exact ⟨NativeCappedFenceSweep.skip slots d need lo hi cuts acc bank,old⟩
  | cons p tail ih =>
    let first := NativeCappedFenceFrame.applyItem slots leaders c d f serve acc p
    obtain ⟨⟨c1,xs,done_⟩,price⟩ := piece slots leaders c d need zone P Seed f serve laws p acc cuts bank (contained p List.mem_cons_self) (prior p List.mem_cons_self) old
    let edge := (area d p).last.val+1
    have pos := bounded p List.mem_cons_self
    obtain ⟨before,sorted⟩ := List.pairwise_cons.mp ordered
    have bounds (q : Item M h m) (member : q∈tail) : Inside edge hi (area d q) :=
      ⟨before _ member,(bounded _ (List.mem_cons_of_mem _ member)).2⟩
    have stable (q : Item M h m) (member : q∈tail) : Good d need c1 q :=
      NativeCappedFenceSweep.carry d need q (.inr (before _ member)) done_.protect (prior _ (List.mem_cons_of_mem _ member))
    obtain ⟨⟨c2,ys,last⟩,final_⟩ := ih edge first c1 done_.bank sorted bounds stable (fun q mem => contained q (List.mem_cons_of_mem _ mem)) price
    have all := NativeCappedFenceSweep.join slots d need (pos.1.trans ((area d p).ordered.trans (Nat.le_succ _))) pos.2
      (NativeCappedFenceFrame.stretch slots d need pos.1 le_rfl done_) last
    have eq : NativeCappedSweep.sweep (NativeColdForce.step slots leaders c d f) d serve (p::tail) acc=
        NativeCappedSweep.sweep (NativeColdForce.step slots leaders c d f) d serve tail first := by cases p <;> rfl
    rw [eq];exact ⟨⟨c2,xs++ys,all⟩,final_⟩

open NativeColdProgram (Loop)
open NativeCappedFenceFrames (Ready)

theorem frames (services : (f : Frame w) → Service A T g h m M) (fs : List (Frame w))
    (laws : ∀f∈fs,Local slots leaders c d need zone P Seed f (services f)) (free : ∀s n,P s → P (NativeColdProgram.fee s n)) (s : Loop A T g h m M) (cuts : Index h → Prop)
    (bank : Bank slots s.physical cuts) (input : Ready d need zone s.items cuts) (old : P s.physical) :
    let out := NativeCappedProgram.frames slots leaders c d services fs s
    ∃next,Bank slots out.physical next ∧ Protect zone.first.val (zone.last.val+1) cuts next ∧ Ready d need zone out.items next ∧ P out.physical := by
  induction fs generalizing s cuts with
  | nil => exact ⟨cuts,bank,fun _ _ present => present,input,old⟩
  | cons f fs ih =>
    let seed : Acc A T g h m M := ⟨s.physical,s.opened,[],0,0,0,0⟩
    let op := NativeColdForce.step (T:=T) (g:=g) slots leaders c d f
    let actual := NativeCappedSweep.sweep op d (services f) s.items seed
    obtain ⟨⟨middle,rows,progress⟩,price⟩ := sweep slots leaders c d need zone P Seed f (services f)
      (laws f List.mem_cons_self) s.items zone.first.val (zone.last.val+1) seed cuts bank input.ordered input.inside input.good (fun p mem => ⟨(input.inside p mem).1,Nat.le_of_lt_succ (input.inside p mem).2⟩) old
    have equal : actual.reverse.reverse=rows := by
      have logs : actual.reverse=rows.reverse++[] := progress.records
      simp [logs]
    let next : Loop A T g h m M := ⟨NativeColdProgram.fee actual.state (1+s.items.length+actual.served+actual.reverse.reverse.length),
      actual.opened,actual.reverse.reverse⟩
    have ready : Ready d need zone next.items middle := by
      change Ready d need zone actual.reverse.reverse middle
      rw [equal];exact ⟨progress.sorted,progress.bounded,progress.good⟩
    obtain ⟨final_,ok,keep,finished,finalPrice⟩ := ih (fun v e => laws v (List.mem_cons_of_mem _ e)) next middle progress.bank ready (free _ _ price)
    exact ⟨final_,ok,fun r outside live => keep r outside (progress.protect r outside live),finished,finalPrice⟩

end UndirectedSSSP.NativeCappedLicensedFrames
