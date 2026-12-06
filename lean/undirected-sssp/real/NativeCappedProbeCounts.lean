import NativeCappedMarks

/-! Count unsuccessful probes in the actual capped child sweep. Each
failure writes exactly one surviving cold range and every such range
comes from a failed probe. Successful probes consume distinct bits,
including forced openings at the cap. -/

noncomputable section
namespace UndirectedSSSP.NativeCappedProbeCounts

open scoped NNReal
open NativeColdIntervals (Range Within)
open NativeColdOrder (Acc Item Service hot length)
open NativeCappedSweep (Step scan sweep)
open NativeColdPivot (Directory)
open NativeSplitService (free)
open NativeColdOffers (Handles)
open NativeSplitBlocks (Index)
open NativeClockMachine (Frame)
open NativeClockGaps (Anchors)
open OriginalOutput (Graph)

def cold : List (Item M h m) → Nat
  | [] => 0
  | .cold _::xs => cold xs+1
  | .hot _ _::xs => cold xs

private theorem hot_items (serve : Service A T g h m M) (i : Fin (m+1)) (memo : M) (s : Acc A T g h m M) :
    cold (hot serve i memo s).reverse=cold s.reverse := by
  simp only [hot];split <;> rfl

variable {A T M V I : Type} (step : Step A T g h m) (d : Directory h m) (serve : Service A T g h m M)

def Account (s t : Acc A T g h m M) : Prop :=
  t.probes+s.starts+cold s.reverse=s.probes+t.starts+cold t.reverse ∧
    t.starts+free t.opened=s.starts+free s.opened

private theorem same (s : Acc A T g h m M) : Account s s := ⟨rfl,rfl⟩

private theorem join {a b c : Acc A T g h m M} (ab : Account a b) (bc : Account b c) : Account a c := by
  obtain ⟨h,i⟩ := ab
  obtain ⟨k,j⟩ := bc
  exact ⟨by omega,j.trans i⟩

private theorem served (i : Fin (m+1)) (memo : M) (s : Acc A T g h m M) : Account s (hot serve i memo s) := by
  constructor
  · rw [hot_items];rfl
  · rfl

variable (fit : NativeCappedSweep.Positioned step d)
variable (marks : ∀r bits s,NativeCappedMarks.Flags bits (step r bits s))
include fit marks

theorem scanned (fuel : Nat) (r : Range h) (a : Acc A T g h m M) (enough : length r≤fuel) :
    Account a (scan step d serve fuel r a) := by
  induction fuel generalizing r a with
  | zero => unfold length at enough;omega
  | succ fuel ih =>
    let out := step r a.opened a.state
    have flag : NativeCappedMarks.Flags a.opened out := marks r a.opened a.state
    cases found : out.pivot with
    | none =>
      simp only [NativeCappedMarks.Flags,found] at flag
      simp only [scan,show (step r a.opened a.state).pivot=none from found]
      refine ⟨?_,?_⟩
      · change (a.probes+1)+a.starts+cold a.reverse=a.probes+a.starts+(cold a.reverse+1)
        omega
      · change a.starts+free out.opened=_
        rw [flag]
    | some p =>
      simp only [NativeCappedMarks.Flags,found] at flag
      have paid := NativeSplitService.vacant a.opened p.index flag.1
      change free (NativeGapRelease.mark a.opened p.index)+1=free a.opened at paid
      let part := d.bounds.get p.index
      let start := {a with state:=out.physical,opened:=out.opened,probes:=a.probes+1,starts:=a.starts+1}
      have first : Account a start := by
        constructor
        · change (a.probes+1)+(a.starts)+(cold a.reverse)=a.probes+(a.starts+1)+(cold a.reverse);omega
        · change (a.starts+1)+free out.opened=_
          rw [flag.2];omega
      have sub := NativeColdOrder.excludes r part (fit r a.opened a.state p found)
      let left := if before : r.first.val<part.first.val then scan step d serve fuel (NativeColdIntervals.left r part before) start else start
      have earlier : Account start left := by
        dsimp only [left];split
        · rename_i before;exact ih _ _ (by have := sub.1 before;omega)
        · exact same _
      let center := hot serve p.index (serve.first p) left
      have paidCenter : Account a center := join (join first earlier) (served serve _ _ _)
      simp only [scan,show (step r a.opened a.state).pivot=some p from found]
      split
      · rename_i after_
        exact join paidCenter (ih (NativeColdIntervals.right r part after_) center (by have := sub.2 after_;omega))
      · exact paidCenter

theorem swept (items : List (Item M h m)) (a : Acc A T g h m M) : Account a (sweep step d serve items a) := by
  induction items generalizing a with
  | nil => exact same a
  | cons item tail ih => cases item with
    | cold r => exact join (scanned step d serve fit marks (length r) r a le_rfl) (ih _)
    | hot i mem => exact join (served serve i mem a) (ih _)

omit fit marks in
theorem reverse (xs : List (Item M h m)) : cold xs.reverse=cold xs := by
  have append (a b : List (Item M h m)) : cold (a++b)=cold a+cold b := by
    induction a with
    | nil => simp [cold]
    | cons x xs ih => cases x <;> simp [cold,ih,Nat.add_right_comm]
  induction xs with
  | nil => rfl
  | cons x xs ih => cases x <;> simp [List.reverse_cons,append,cold,ih]

variable [DecidableEq A] {G : Graph V ℝ≥0 I} {pts : Anchors A V}
variable (slots : Handles A h) (leaders : Array (Index h)) (gaps : NativeGapRelease.Children G pts m) (f : Frame w)

omit fit marks in
theorem actual (items : List (Item M h m)) (bits : Vector Bool (m+1)) (s : NativeColdPhysical.State A T g h) :
    let out := NativeCappedSweep.frame (NativeColdForce.step slots leaders gaps d f) d serve items bits s
    out.1.probes=out.1.starts+cold out.2 ∧ out.1.starts+free out.1.opened=free bits := by
  let step_ := NativeColdForce.step (T:=T) (g:=g) slots leaders gaps d f
  let a : Acc A T g h m M := ⟨s,bits,[],0,0,0,0⟩
  have account := swept step_ d serve (NativeColdForce.position slots leaders gaps d f)
    (fun r tags live => (NativeCappedMarks.actual slots gaps d f leaders r tags live).2) items a
  let out := sweep step_ d serve items a
  change out.probes=out.starts+cold out.reverse.reverse ∧ out.starts+free out.opened=free bits
  rw [reverse]
  simpa only [Account,a,cold,Nat.add_zero,Nat.zero_add] using account

end UndirectedSSSP.NativeCappedProbeCounts
