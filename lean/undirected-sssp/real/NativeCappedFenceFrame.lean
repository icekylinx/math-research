import NativeCappedFenceScan

/-! A full frame walks sorted cold ranges and saved child records,
with the live residual structure returned by each preceding operation.
The same proof threads the single mask through any number of clipped
native frames without reinitializing the blocked bank. -/

noncomputable section
set_option maxHeartbeats 1400000
namespace UndirectedSSSP.NativeCappedFenceFrame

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

omit [DecidableEq A] in
theorem stretch {lo a b hi : Nat} (lower : lo≤a) (higher : b≤hi) {before after_ : Index h → Prop}
    {s t : Acc A T g h m M} {items} (p : Result slots d need a b before after_ s t items) :
    Result slots d need lo hi before after_ s t items := by
  refine ⟨p.bank,?_,p.records,p.sorted,?_,p.good⟩
  · intro r out;exact p.protect r (out.elim (fun l => .inl (l.trans_le lower)) (fun u => .inr (higher.trans u)))
  · intro item hit;exact ⟨lower.trans (p.bounded item hit).1,(p.bounded item hit).2.trans_le higher⟩

structure Local (f : Frame w) (serve : Service A T g h m M) : Prop where
  fresh : ∀(p : Pivot A h m) (s : State A T g h) (cuts : Index h → Prop),Bank slots s cuts →
    Idle cuts (d.bounds.get p.index) → Visit slots d need serve p.index (serve.first p) s cuts
  warm : ∀i memo (s : State A T g h) (cuts : Index h → Prop),Bank slots s cuts →
    Good d need cuts (.hot i memo) → Visit slots d need serve i memo s cuts

def applyItem (f : Frame w) (serve : Service A T g h m M) (acc : Acc A T g h m M) : Item M h m → Acc A T g h m M
  | .cold r => NativeCappedSweep.scan (NativeColdForce.step slots leaders c d f) d serve (NativeColdOrder.length r) r acc
  | .hot i memo => NativeColdOrder.hot serve i memo acc

theorem piece (f : Frame w) (serve : Service A T g h m M) (laws : Local slots d need f serve)
    (p : Item M h m) (acc : Acc A T g h m M) (cuts : Index h → Prop) (bank : Bank slots acc.state cuts) (live : Good d need cuts p) :
    Run slots d need (area d p).first.val ((area d p).last.val+1) cuts acc
      (applyItem slots leaders c d f serve acc p) := by
  cases p with
  | cold r => exact NativeCappedFenceScan.scan slots leaders c d f serve need laws.fresh _ r acc cuts bank ((NativeCappedFenceSweep.cold ..).mp live)
  | hot i memo => exact NativeCappedFenceSweep.hot slots d need serve i memo acc cuts (laws.warm i memo acc.state cuts bank live)

theorem sweep (f : Frame w) (serve : Service A T g h m M) (laws : Local slots d need f serve)
    (items : List (Item M h m)) (lo hi : Nat) (acc : Acc A T g h m M) (cuts : Index h → Prop)
    (bank : Bank slots acc.state cuts) (ordered : items.Pairwise (fun p q => Following (area d p) (area d q)))
    (bounded : ∀p∈items,Inside lo hi (area d p)) (prior : ∀p∈items,Good d need cuts p) :
    Run slots d need lo hi cuts acc (NativeCappedSweep.sweep (NativeColdForce.step slots leaders c d f) d serve items acc) := by
  induction items generalizing lo acc cuts with
  | nil => exact NativeCappedFenceSweep.skip slots d need lo hi cuts acc bank
  | cons p tail ih =>
    let first := applyItem slots leaders c d f serve acc p
    obtain ⟨c1,xs,done_⟩ := piece slots leaders c d need f serve laws p acc cuts bank (prior p List.mem_cons_self)
    let edge := (area d p).last.val+1
    have pos := bounded p List.mem_cons_self
    obtain ⟨before,sorted⟩ := List.pairwise_cons.mp ordered
    have bounds (q : Item M h m) (member : q∈tail) : Inside edge hi (area d q) :=
      ⟨before _ member,(bounded _ (List.mem_cons_of_mem _ member)).2⟩
    have stable (q : Item M h m) (member : q∈tail) : Good d need c1 q :=
      NativeCappedFenceSweep.carry d need q (.inr (before _ member)) done_.protect (prior _ (List.mem_cons_of_mem _ member))
    obtain ⟨c2,ys,last⟩ := ih edge first c1 done_.bank sorted bounds stable
    have all := NativeCappedFenceSweep.join slots d need (pos.1.trans ((area d p).ordered.trans (Nat.le_succ _))) pos.2
      (stretch slots d need pos.1 le_rfl done_) last
    have eq : NativeCappedSweep.sweep (NativeColdForce.step slots leaders c d f) d serve (p::tail) acc=
        NativeCappedSweep.sweep (NativeColdForce.step slots leaders c d f) d serve tail first := by cases p <;> rfl
    exact eq ▸ ⟨c2,xs++ys,all⟩

end UndirectedSSSP.NativeCappedFenceFrame
