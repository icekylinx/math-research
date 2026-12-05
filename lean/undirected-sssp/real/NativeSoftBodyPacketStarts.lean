import NativeCappedCallTrace
import NativeCappedMarks

/-! Count fresh activations of one fixed packet across all residual
splits and physical frames by its own opened bit. -/
noncomputable section
namespace UndirectedSSSP.NativeSoftBodyPacketStarts
open scoped NNReal
open NativeColdIntervals (Range)
open NativeColdOrder (Acc Item Service hot)
open NativeColdPivot (Directory)
open NativeCappedSweep (Step)
open NativeColdPhysical (State)
open NativeColdOffers (Handles)
open NativeClockMachine (Frame)
open NativeClockGaps (Anchors)
open NativeSplitBlocks (Index)
open OriginalOutput (Graph)
open NativeCappedCallTrace (Call)
open NativeColdProgram (Loop)
variable {A T M V I : Type} (step : Step A T g h m) (d : Directory h m) (serve : Service A T g h m M)

def used (v : Vector Bool (m+1)) (i : Fin (m+1)) : Nat := if v.get i then 1 else 0
def count (i : Fin (m+1)) (xs : List (Call A T M g h m)) := (xs.filter (fun a => a.index=i)).length

theorem sum_ (i : Fin (m+1)) (xs ys : List (Call A T M g h m)) :
    count i (xs++ys)=count i xs+count i ys := by simp [count]

variable (marks : ∀r bits s,NativeCappedMarks.Flags bits (step r bits s))
include marks in
theorem scan (i : Fin (m+1)) (fuel : Nat) (r : Range h) (a : Acc A T g h m M) :
    used a.opened i+count i (NativeCappedCallTrace.scan step d serve fuel r a)=
      used (NativeCappedSweep.scan step d serve fuel r a).opened i := by
  induction fuel generalizing r a with
  | zero => simp [NativeCappedCallTrace.scan,NativeCappedSweep.scan,count]
  | succ n ih =>
    let out := step r a.opened a.state
    have law := marks r a.opened a.state
    cases chosen : out.pivot with
    | none =>
      change NativeCappedMarks.Flags a.opened out at law
      simp only [NativeCappedMarks.Flags,chosen] at law
      simp [NativeCappedCallTrace.scan,NativeCappedSweep.scan,show (step r a.opened a.state).pivot=none from chosen,count]
      exact congrArg (fun x => used x i) law.symm
    | some p =>
      change NativeCappedMarks.Flags a.opened out at law
      simp only [NativeCappedMarks.Flags,chosen] at law
      let part := d.bounds.get p.index
      let opened := {a with state:=out.physical,opened:=out.opened,probes:=a.probes+1,starts:=a.starts+1}
      let l := if before : r.first.val<part.first.val then NativeCappedCallTrace.scan step d serve n (NativeColdIntervals.left r part before) opened else []
      let ls := if before : r.first.val<part.first.val then NativeCappedSweep.scan step d serve n (NativeColdIntervals.left r part before) opened else opened
      let mid := hot serve p.index (serve.first p) ls
      let k := if after_ : part.last.val<r.last.val then NativeCappedCallTrace.scan step d serve n (NativeColdIntervals.right r part after_) mid else []
      let final_ := if after_ : part.last.val<r.last.val then NativeCappedSweep.scan step d serve n (NativeColdIntervals.right r part after_) mid else mid
      have first : used opened.opened i+count i l=used ls.opened i := by
        dsimp only [l,ls]
        split
        · exact ih ..
        · simp [count]
      have last : used mid.opened i+count i k=used final_.opened i := by
        dsimp only [k,final_]
        split
        · exact ih ..
        · simp [count]
      have balance : used a.opened i+(if p.index=i then 1 else 0)=used opened.opened i := by
        change _=used out.opened i
        rw [law.2]
        dsimp only [used]
        rw [NativeCappedMarks.get]
        by_cases eq : i=p.index
        · subst i;simp [law.1]
        · simp [eq,Ne.symm eq]
      let head : Call A T M g h m := ⟨p.index,serve.first p,ls.state⟩
      simp only [NativeCappedCallTrace.scan,NativeCappedSweep.scan,show (step r a.opened a.state).pivot=some p from chosen]
      change used a.opened i+count i (l++head::k)=used final_.opened i
      rw [sum_]
      have nodes : count i (head::k)=(if p.index=i then 1 else 0)+count i k := by
        by_cases eq : p.index=i <;> simp [count,head,eq,Nat.add_comm]
      rw [nodes]
      change used ls.opened i+count i k=_ at last
      omega

def births (i : Fin (m+1)) : List (Item M h m)→Acc A T g h m M→Nat
  | [],_ => 0
  | .cold r::xs,a => count i (NativeCappedCallTrace.scan step d serve (NativeColdOrder.length r) r a)+
      births i xs (NativeCappedSweep.scan step d serve (NativeColdOrder.length r) r a)
  | .hot j data::xs,a => births i xs (hot serve j data a)

include marks in
theorem sweep (i : Fin (m+1)) (xs : List (Item M h m)) (a : Acc A T g h m M) :
    used a.opened i+births step d serve i xs a=used (NativeCappedSweep.sweep step d serve xs a).opened i := by
  induction xs generalizing a with
  | nil => simp [births,NativeCappedSweep.sweep]
  | cons x xs ih =>
    cases x with
    | hot j v => exact ih (hot serve j v a)
    | cold r =>
      rw [births,←Nat.add_assoc,scan step d serve marks]
      exact ih _

variable [DecidableEq A] {G : Graph V ℝ≥0 I} {pts : Anchors A V}
variable (slots : Handles A h) (leaders : Array (Index h)) (gaps : NativeGapRelease.Children G pts m)
variable (services : Frame w→Service A T g h m M)
def starts (i : Fin (m+1)) : List (Frame w)→Loop A T g h m M→Nat
  | [],_ => 0
  | f::fs,s =>
    births (NativeColdForce.step slots leaders gaps d f) d (services f) i s.items ⟨s.physical,s.opened,[],0,0,0,0⟩+
      starts i fs (NativeCappedProbeLedger.advance slots leaders gaps d services ⟨s,{}⟩ f).current

theorem counted (i : Fin (m+1)) (fs : List (Frame w)) (s : Loop A T g h m M) :
    used s.opened i+starts d slots leaders gaps services i fs s=
    used (NativeCappedProgram.frames slots leaders gaps d services fs s).opened i := by
  induction fs generalizing s with
  | nil => simp [starts,NativeCappedProgram.frames]
  | cons f fs ih =>
    let rule := NativeColdForce.step (T:=T) (g:=g) slots leaders gaps d f
    let a : Acc A T g h m M := ⟨s.physical,s.opened,[],0,0,0,0⟩
    have one := sweep rule d (services f) (fun r bits s => (NativeCappedMarks.actual slots gaps d f leaders r bits s).2) i s.items a
    rw [starts,←Nat.add_assoc,show used s.opened i+births rule d (services f) i s.items a=_ from one]
    exact ih (NativeCappedProbeLedger.advance slots leaders gaps d services ⟨s,{}⟩ f).current

theorem once (i : Fin (m+1)) (fs : List (Frame w)) (s : Loop A T g h m M) :
    starts d slots leaders gaps services i fs s≤1 := by
  have := counted d slots leaders gaps services i fs s
  unfold used at this
  split at this <;> split at this <;> omega

end UndirectedSSSP.NativeSoftBodyPacketStarts
