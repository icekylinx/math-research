import NativeObservedRecursiveProbes
import NativeCappedFramesDebit
import NativeCappedCreditBounds

/-! The all-depth bill consists of the retained descendant balance,
the group's own saved balance, and the failed probes counted by the
native call trace. A child call's contribution uses exactly the sigma
index in its stored memo. -/
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1600000
namespace UndirectedSSSP.NativeObservedProbeAccount
open scoped NNReal
open NativeColdProgram (Program Group Saved Window Loop)
open NativeColdPhysical (State)
open NativeColdOffers (Handles)
open NativeCappedShape (Shape embed)
open NativeCappedChildService (dispatch Memo)
open NativeClockMachine (Frame)
open NativeClockPhysical (Path)
open NativeClockGaps (Anchors)
open NativePhysicalCalendar (Addressing)
open NativeSplitBlocks (Index)
open NativeCappedCallTrace (Call)
open NativeCappedCallDebit (Paid pending)
open NativeCappedRecursiveCredit (active dormant budget balance)
open NativeObservedRecursiveProbes (failed)
open MarkTree (Site)
open OriginalOutput (Graph)
local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock
variable {h k : Nat} {full t : MarkTree.Tree ℝ}
variable {A T V I : Type} [DecidableEq A] [DecidableEq T] {G : Graph V ℝ≥0 I} {pts : Anchors A V} {point : T→V}
variable (slots : Handles A h) (leaders : Array (Index h)) (loc : Addressing A T full) (rows : MarkTree.Site full→PhysicalBusiness.GraphRows G point)
local notation "visitor" => NativeObservedWaitingExecution.visitor slots loc rows

def Settles (k : Nat) {t} (p : Program G pts h k t) (name : Site t → Option A) (shape : Shape slots leaders k p name)
    (w : Window) (path : Path full t) (mem : Saved k p) (s : State A T full h) : Prop :=
  let out := NativeCappedKernel.run slots leaders (visitor) k p w path mem s
  (failed slots leaders loc rows k p w path mem s:ℝ)+pending (balance slots leaders k p name shape) out.2 out.1≤
    balance slots leaders k p name shape mem s

variable (g : Group G pts h (Program G pts h k) t) (name : Site t → Option A) (shape : Shape slots leaders (k+1) (.inr g) name)
variable (w : Window) (path : Path full t) (mem : Saved (k+1) (.inr g)) (s : State A T full h)
def value (b : Memo g) (s : State A T full h) :=
  balance slots leaders k (g.child b.1) (name ∘ embed (g.route b.1)) (shape.2 b.1) b.2 s
def cost (f : Frame g.width) (e : Call A T (Memo g) full h g.count) :=
  (failed slots leaders loc rows k (g.child e.memo.1) ⟨_,.localCell f⟩ (NativeColdTerminal.descend f (g.route e.memo.1) path) e.memo.2 e.before:ℝ)
local notation "services" => dispatch slots leaders g (visitor) path
local notation "rates" => value slots leaders g name shape
local notation "charged" => cost slots leaders loc rows g path
local notation "prices" => (fun i => budget k (g.child i))
local notation "latest" => NativeCappedProgram.refresh g.range mem.cursor mem.first w.2.lo s
local notation "visit" => NativeClockMachine.enter g.width g.positive g.reserve w.2 mem.cursor (fun _ => some (latest).1)
local notation "start" => NativeObservedGroupWaiting.initial g w mem s
local notation "done_" => NativeCappedProgram.frames slots leaders g.gaps g.directory (services) (visit).frames (start)
local notation "observed" => NativeObservedGroupWaiting.observed slots leaders loc rows g w path mem s
local notation "cashout" => NativeCappedWaitingCursor.left shape.1.bands g.gaps g.width (visit).saved (observed).current
local notation "cashin" => NativeCappedWaitingLaunch.available slots leaders g name shape w mem s
local notation "descendants" => NativeCappedFramesDebit.children (prices) (rates)

theorem child (f : Frame g.width) (e : Call A T (Memo g) full h g.count)
    (ok : Settles slots leaders loc rows k (g.child e.memo.1) (name ∘ embed (g.route e.memo.1)) (shape.2 e.memo.1)
      ⟨_,.localCell f⟩ (NativeColdTerminal.descend f (g.route e.memo.1) path) e.memo.2 e.before) :
    Paid (rates) ((charged) f) ((services) f) e := by
  let out := NativeCappedKernel.run slots leaders (visitor) k (g.child e.memo.1) ⟨_,.localCell f⟩ (NativeColdTerminal.descend f (g.route e.memo.1) path) e.memo.2 e.before
  change _+pending (rates) (out.2.map (fun b => (⟨e.memo.1,b⟩ : Memo g))) out.1≤_
  change _+pending _ out.2 out.1≤_ at ok
  cases keep : out.2 <;> simpa only [cost,value,keep,pending,Option.map_none,Option.map_some,Option.getD_none,Option.getD_some] using ok

theorem node (saved : ∃entry,(visit).saved=some entry)
    (self : ((observed).counts.surviving:ℝ)*g.width+(cashout)≤(cashin))
    (kids : ∀e∈NativeObservedRecursiveProbes.children slots leaders loc rows g w path mem s,
      Paid (rates) ((charged) e.1) ((services) e.1) e.2) :
    Settles slots leaders loc rows (k+1) (.inr g) name shape w path mem s := by
  let seq := NativeObservedRecursiveProbes.children slots leaders loc rows g w path mem s
  have others := NativeCappedFramesDebit.frames slots leaders g.gaps g.directory (services) (prices) (rates) (charged)
    (fun b {_ _} below => NativeCappedRecursiveCredit.outside slots leaders k _ _ (shape.2 b.1) b.2 _ _ below)
    (fun f i b live => (NativeObservedWaitingExecution.drop slots leaders loc rows k (g.child b.1) ⟨_,.localCell f⟩ _ b.2 live).keys)
    (fun f p live => (NativeCappedRecursiveCredit.initial slots leaders k _ _ (shape.2 p.index) p.key live).le)
    (visit).frames (start) kids
  let own := ((observed).counts.surviving:ℝ)
  have local_ : own+(cashout)/g.width≤(cashin)/g.width := by
    have scaled := (div_le_div_iff_of_pos_right g.positive).mpr self
    simpa only [add_div,mul_div_cancel_right₀ _ g.positive.ne'] using scaled
  have measured : (failed slots leaders loc rows (k+1) (.inr g) w path mem s:ℝ)=own+(seq.map fun e => (charged) e.1 e.2).sum := by
    simp only [failed,Nat.cast_add,Nat.cast_list_sum,List.map_map]
    rfl
  have native : (observed).current=(done_) := NativeCappedProbeLedger.state ..
  let output := NativeCappedKernel.run slots leaders (visitor) (k+1) (.inr g) w path mem s
  let ret : NativeColdProgram.Local h g.count (Memo g) := ⟨(latest).1,(visit).saved,(done_).opened,(done_).items⟩
  have startValue : balance slots leaders (k+1) (.inr g) name shape mem s = (cashin)/g.width+(descendants) (start) := by
    simp only [balance,NativeCappedWaitingLaunch.available,NativeCappedFramesDebit.children]
    rw [add_assoc]
    congr 1
    congr 1
    apply le_antisymm <;> apply NativeCappedRecursiveCredit.active_mono
    · intro b;exact NativeCappedRecursiveCredit.outside slots leaders k _ _ (shape.2 b.1) b.2 _ _ (fun _ => le_rfl)
    · intro b;exact NativeCappedRecursiveCredit.outside slots leaders k _ _ (shape.2 b.1) b.2 _ _ (fun _ => le_rfl)
  have finish : pending (balance slots leaders (k+1) (.inr g) name shape) output.2 output.1≤(cashout)/g.width+(descendants) (done_) := by
    rw [native]
    obtain ⟨m,entered⟩ := saved
    change pending _ (if NativeColdProgram.retain (visit).saved then some ret else none) (done_).physical≤_
    rw [entered]
    split
    · change balance slots leaders (k+1) (.inr g) name shape ret (done_).physical≤_
      simp only [balance,ret,entered,NativeCappedFramesDebit.children]
      rw [add_assoc]
      exact le_rfl
    · change 0≤_
      apply add_nonneg
      · apply div_nonneg _ g.positive.le
        cases go : m.next with
        | none => simp [NativeCappedWaitingCursor.left,go]
        | some b =>
          simpa only [NativeCappedWaitingCursor.left,go] using
            NativeCappedWaitingCash.nonnegative shape.1.bands g.gaps g.width g.positive m.cap b (done_)
      · exact add_nonneg (NativeCappedCreditBounds.unused _ (fun i => NativeCappedCreditBounds.unopened slots leaders k _ _ (shape.2 i)) _)
          (NativeCappedCreditBounds.saved _ (fun (b : Memo g) => NativeCappedCreditBounds.live slots leaders k _ _ (shape.2 b.1) b.2 (done_).physical) _)
  change (failed slots leaders loc rows (k+1) (.inr g) w path mem s:ℝ)+_≤_
  rw [measured,startValue]
  change (seq.map fun e => (charged) e.1 e.2).sum+(descendants) (done_)≤(descendants) (start) at others
  change own+(seq.map fun e => (charged) e.1 e.2).sum+pending _ output.2 output.1≤_
  linarith

end UndirectedSSSP.NativeObservedProbeAccount
