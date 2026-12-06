import NativeSoftBodyStampedSweep

/-! State-dependent header validity on the actual child roster. Cold
pivots introduce a fresh memo. A returned hot memo remains at its own
slot until the next frame uses it, through every intervening sibling. -/
noncomputable section
namespace UndirectedSSSP.NativeSoftBodyStampedRoster
open NativeColdOrder (Item Acc Service hot)
open NativeCappedCallTrace (Call)
open NativeCappedSweep (Step)
open NativeColdPivot (Directory)
open NativeColdIntervals (Range)
open NativeColdProgram (Loop)
open NativeClockMachine (Frame)
open NativeClockGaps (Anchors)
open NativeSplitBlocks (Index)
open NativeColdOffers (Handles)
open OriginalOutput (Graph)
open scoped NNReal
variable {A T M : Type} {t : MarkTree.Tree ℝ}
variable (good : M → Prop) (serve : Service A T t h m M)

def Ready (xs : List (Item M h m)) := ∀i v,Item.hot i v∈xs → good v

def Returns (e : Call A T M t h m) := ∀v,(serve.visit e.index e.memo e.before).2=some v → good v

def Legal (xs : List (Call A T M t h m)) := ∀e∈xs,good e.memo → Returns good serve e

def Result (xs : List (Call A T M t h m)) (a : Acc A T t h m M) :=
  Ready good a.reverse ∧ ∀e∈xs,good e.memo

theorem cold (r : Range h) (xs : List (Item M h m)) (old : Ready good xs) : Ready good (.cold r::xs) :=
  fun i v h => old i v ((List.mem_cons.mp h).resolve_left (by intro eq;cases eq))

theorem hired (i : Fin (m+1)) (v : M) (a : Acc A T t h m M) (old : Ready good a.reverse)
    (kept : Returns good serve ⟨i,v,a.state⟩) : Ready good (hot serve i v a).reverse := by
  intro j u present
  cases saved : (serve.visit i v a.state).2 with
  | none => exact old j u (by simpa only [hot,saved] using present)
  | some x =>
    change Item.hot j u∈(match (serve.visit i v a.state).2 with | none => _ | some y => _ ) at present
    rw [saved] at present
    rcases List.mem_cons.mp present with eq|earlier
    · cases eq;exact kept u saved
    · exact old j u earlier

variable (step : Step A T t h m) (d : Directory h m)
variable (fresh : ∀p,good (serve.first p))
include fresh in
theorem scan (fuel : Nat) (r : Range h) (a : Acc A T t h m M) (valid : Ready good a.reverse)
    (legal : Legal good serve (NativeCappedCallTrace.scan step d serve fuel r a)) :
    Result good (NativeCappedCallTrace.scan step d serve fuel r a) (NativeCappedSweep.scan step d serve fuel r a) := by
  induction fuel generalizing r a with
  | zero => exact ⟨cold good r a.reverse valid,by simp [NativeCappedCallTrace.scan]⟩
  | succ fuel ih =>
    let out := step r a.opened a.state
    cases selected : out.pivot with
    | none =>
      simp only [NativeCappedCallTrace.scan,NativeCappedSweep.scan,show (step r a.opened a.state).pivot=none from selected]
      exact ⟨cold good r a.reverse valid,by simp⟩
    | some p =>
      let rect := d.bounds.get p.index
      let launch := {a with state:=out.physical,opened:=out.opened,probes:=a.probes+1,starts:=a.starts+1}
      let first := if prior : r.first.val<rect.first.val then NativeCappedCallTrace.scan step d serve fuel (NativeColdIntervals.left r rect prior) launch else []
      let left := if prior : r.first.val<rect.first.val then NativeCappedSweep.scan step d serve fuel (NativeColdIntervals.left r rect prior) launch else launch
      let one : Call A T M t h m := ⟨p.index,serve.first p,left.state⟩
      let mid := hot serve p.index (serve.first p) left
      let last := if later : rect.last.val<r.last.val then NativeCappedCallTrace.scan step d serve fuel (NativeColdIntervals.right r rect later) mid else []
      let right := if later : rect.last.val<r.last.val then NativeCappedSweep.scan step d serve fuel (NativeColdIntervals.right r rect later) mid else mid
      have calls : NativeCappedCallTrace.scan step d serve (fuel+1) r a=first++one::last := by
        simp only [NativeCappedCallTrace.scan,show (step r a.opened a.state).pivot=some p from selected];rfl
      rw [calls] at legal ⊢
      have early : Result good first left := by
        have allowed : Legal good serve first := fun e h => legal e (List.mem_append_left _ h)
        by_cases prior : r.first.val<rect.first.val <;> simp only [first,left,prior,dite_true,dite_false] at allowed ⊢
        · exact ih _ launch valid allowed
        · exact ⟨valid,by simp⟩
      have center := hired good serve p.index (serve.first p) left early.1 (legal one (List.mem_append_right _ List.mem_cons_self) (fresh p))
      have late : Result good last right := by
        have allowed : Legal good serve last := fun e h => legal e (List.mem_append_right _ (List.mem_cons_of_mem _ h))
        by_cases after_ : rect.last.val<r.last.val <;> simp only [last,right,after_,dite_true,dite_false] at allowed ⊢
        · exact ih _ mid center allowed
        · exact ⟨center,by simp⟩
      have finish : NativeCappedSweep.scan step d serve (fuel+1) r a=right := by
        simp only [NativeCappedSweep.scan,show (step r a.opened a.state).pivot=some p from selected];rfl
      rw [finish]
      refine ⟨late.1,fun e h => ?_⟩
      rcases List.mem_append.mp h with h|h
      · exact early.2 e h
      · rcases List.mem_cons.mp h with rfl|h
        · exact fresh p
        · exact late.2 e h

include fresh in
theorem sweep (xs : List (Item M h m)) (a : Acc A T t h m M) (used : Ready good xs) (valid : Ready good a.reverse)
    (legal : Legal good serve (NativeCappedCallTrace.sweep step d serve xs a)) :
    Result good (NativeCappedCallTrace.sweep step d serve xs a) (NativeCappedSweep.sweep step d serve xs a) := by
  induction xs generalizing a with
  | nil => exact ⟨valid,by simp [NativeCappedCallTrace.sweep]⟩
  | cons x xs ih =>
    have tail : Ready good xs := fun i v h => used i v (List.mem_cons_of_mem _ h)
    cases x with
    | cold r =>
      let starts := NativeCappedCallTrace.scan step d serve (NativeColdOrder.length r) r a
      let next := NativeCappedSweep.scan step d serve (NativeColdOrder.length r) r a
      have first := scan good serve step d fresh _ r a valid (fun e h => legal e (List.mem_append_left _ h))
      have rest := ih next tail first.1 (fun e h => legal e (List.mem_append_right starts h))
      refine ⟨rest.1,fun e h => (List.mem_append.mp h).elim (first.2 e) (rest.2 e)⟩
    | hot i v =>
      let one : Call A T M t h m := ⟨i,v,a.state⟩
      have licensed := used i v List.mem_cons_self
      have next := hired good serve i v a valid (legal one List.mem_cons_self licensed)
      have rest := ih (hot serve i v a) tail next (fun e h => legal e (List.mem_cons_of_mem _ h))
      refine ⟨rest.1,fun e h => ?_⟩
      rcases List.mem_cons.mp h with rfl|h
      · exact licensed
      · exact rest.2 e h

variable {V I : Type} [DecidableEq A] {G : Graph V ℝ≥0 I} {pts : Anchors A V}
variable (slots : Handles A h) (leaders : Array (Index h)) (gaps : NativeGapRelease.Children G pts m)
variable (services : Frame w → Service A T t h m M)

theorem frames (fresh : ∀f p,good ((services f).first p)) (fs : List (Frame w)) (s : Loop A T t h m M)
    (start : Ready good s.items)
    (licensed : ∀e∈NativeCappedCallTrace.frames d slots leaders gaps services fs s,
      good e.2.memo → Returns good (services e.1) e.2) :
    Ready good (NativeCappedProgram.frames slots leaders gaps d services fs s).items ∧
      ∀e∈NativeCappedCallTrace.frames d slots leaders gaps services fs s,good e.2.memo := by
  induction fs generalizing s with
  | nil => exact ⟨start,by simp [NativeCappedCallTrace.frames]⟩
  | cons f fs ih =>
    let step : Step A T t h m := NativeColdForce.step slots leaders gaps d f
    let hits := NativeCappedCallTrace.frame step d (services f) s.items s.opened s.physical
    let next := (NativeCappedProbeLedger.advance slots leaders gaps d services ⟨s,{}⟩ f).current
    have first := sweep good (services f) step d (fresh f) s.items ⟨s.physical,s.opened,[],0,0,0,0⟩ start
      (fun _ _ absent => by cases absent) (fun e h => licensed (f,e) (List.mem_append_left _ (List.mem_map_of_mem (f:=Prod.mk f) h)))
    have warm : Ready good next.items := fun i v h => first.1 i v (List.mem_reverse.mp h)
    have rest := ih next warm (fun e h => licensed e (List.mem_append_right (hits.map (Prod.mk f)) h))
    refine ⟨rest.1,fun e h => ?_⟩
    rcases List.mem_append.mp h with h|h
    · obtain ⟨x,used,rfl⟩ := List.mem_map.mp h
      exact first.2 x used
    · exact rest.2 e h

theorem frame_mem (fs : List (Frame w)) (s : Loop A T t h m M) (e)
    (hit : e∈NativeCappedCallTrace.frames d slots leaders gaps services fs s) : e.1∈fs := by
  induction fs generalizing s with
  | nil => cases hit
  | cons f fs ih =>
    rcases List.mem_append.mp hit with early|later
    · obtain ⟨x,_,rfl⟩ := List.mem_map.mp early;exact List.mem_cons_self
    · exact List.mem_cons_of_mem f (ih _ later)

end UndirectedSSSP.NativeSoftBodyStampedRoster
