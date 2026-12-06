import NativeSoftBodyRegisteredCalls

/-! The real hot/cold sweep accepts extra fields on its preserved child
memos. Erasure commutes with every physical probe and sibling handoff,
including the full paid state and the order of actual selected calls. -/
noncomputable section
namespace UndirectedSSSP.NativeSoftBodyStampedSweep
open NativeColdOrder (Item Acc Service hot)
open NativeClockMachine (Frame)
open NativeColdProgram (Loop fee)
open NativeColdPhysical (State)
open NativeCappedCallTrace (Call)
open NativeClockGaps (Anchors)
open NativeColdOffers (Handles)
open NativeColdPivot (Directory)
open NativeColdIntervals (Range)
open NativeCappedSweep (Step)
open NativeSplitBlocks (Index)
open OriginalOutput (Graph)
open scoped NNReal

variable {M N A T : Type} {t : MarkTree.Tree ℝ} (drop : M → N)

def item : Item M h m → Item N h m
  | .cold r => .cold r
  | .hot i v => .hot i (drop v)

def acc (a : Acc A T t h m M) : Acc A T t h m N :=
  ⟨a.state,a.opened,a.reverse.map (item drop),a.probes,a.starts,a.served,a.exhausted⟩

def loop (s : Loop A T t h m M) : Loop A T t h m N := ⟨s.physical,s.opened,s.items.map (item drop)⟩

def call (x : Call A T M t h m) : Call A T N t h m := ⟨x.index,drop x.memo,x.before⟩

variable (rich : Service A T t h m M) (plain : Service A T t h m N)
structure Projects : Prop where
  first : ∀p,drop (rich.first p)=plain.first p
  visit : ∀i v s, Prod.map id (Option.map drop) (rich.visit i v s)=plain.visit i (drop v) s

variable (compatible : Projects drop rich plain)
include compatible in
theorem handed (i : Fin (m+1)) (v : M) (a : Acc A T t h m M) :
    acc drop (hot rich i v a)=hot plain i (drop v) (acc drop a) := by
  simp only [hot,acc,←compatible.visit i v a.state,Prod.map_fst,Prod.map_snd,id_eq]
  cases (rich.visit i v a.state).2 <;> rfl

variable (step : Step A T t h m) (d : Directory h m)
include compatible in
theorem scanned (fuel : Nat) (r : Range h) (a : Acc A T t h m M) :
    acc drop (NativeCappedSweep.scan step d rich fuel r a)=NativeCappedSweep.scan step d plain fuel r (acc drop a) := by
  induction fuel generalizing r a with
  | zero => rfl
  | succ fuel ih =>
    let out := step r a.opened a.state
    cases selected : out.pivot with
    | none =>
      simp only [NativeCappedSweep.scan,show (acc drop a).opened=a.opened from rfl,
        show (acc drop a).state=a.state from rfl,show (step r a.opened a.state).pivot=none from selected];rfl
    | some p =>
      let rect := d.bounds.get p.index
      let launch := {a with state:=out.physical,opened:=out.opened,probes:=a.probes+1,starts:=a.starts+1}
      let left := if before : r.first.val<rect.first.val then NativeCappedSweep.scan step d rich fuel (NativeColdIntervals.left r rect before) launch else launch
      have before : acc drop left=(if prior : r.first.val<rect.first.val then NativeCappedSweep.scan step d plain fuel (NativeColdIntervals.left r rect prior) (acc drop launch) else acc drop launch) := by
        dsimp only [left];split
        · apply ih
        · rfl
      let middle := hot rich p.index (rich.first p) left
      have center := (handed drop rich plain compatible p.index (rich.first p) left).trans (congrArg₂ (hot plain p.index) (compatible.first p) before)
      simp only [NativeCappedSweep.scan,show (acc drop a).opened=a.opened from rfl,
        show (acc drop a).state=a.state from rfl,show (step r a.opened a.state).pivot=some p from selected]
      split
      · rename_i after_
        exact (ih (NativeColdIntervals.right r rect after_) middle).trans (congrArg (NativeCappedSweep.scan step d plain fuel _) center)
      · exact center

include compatible in
theorem swept (xs : List (Item M h m)) (a : Acc A T t h m M) :
    acc drop (NativeCappedSweep.sweep step d rich xs a)=NativeCappedSweep.sweep step d plain (xs.map (item drop)) (acc drop a) := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | cold r => exact (ih _).trans (congrArg (NativeCappedSweep.sweep step d plain _) (scanned drop rich plain compatible step d _ _ _))
    | hot i v => exact (ih _).trans (congrArg (NativeCappedSweep.sweep step d plain _) (handed drop rich plain compatible i v a))

include compatible in
theorem calling (fuel : Nat) (r : Range h) (a : Acc A T t h m M) :
    (NativeCappedCallTrace.scan step d rich fuel r a).map (call drop)=NativeCappedCallTrace.scan step d plain fuel r (acc drop a) := by
  induction fuel generalizing r a with
  | zero => rfl
  | succ fuel ih =>
    let out := step r a.opened a.state
    cases selected : out.pivot with
    | none =>
      simp only [NativeCappedCallTrace.scan,show (acc drop a).opened=a.opened from rfl,
        show (acc drop a).state=a.state from rfl,show (step r a.opened a.state).pivot=none from selected,List.map_nil]
    | some p =>
      let rect := d.bounds.get p.index
      let launch := {a with state:=out.physical,opened:=out.opened,probes:=a.probes+1,starts:=a.starts+1}
      let left := if before : r.first.val<rect.first.val then NativeCappedSweep.scan step d rich fuel (NativeColdIntervals.left r rect before) launch else launch
      let first := if before : r.first.val<rect.first.val then NativeCappedCallTrace.scan step d rich fuel (NativeColdIntervals.left r rect before) launch else []
      let pre := if before : r.first.val<rect.first.val then NativeCappedSweep.scan step d plain fuel (NativeColdIntervals.left r rect before) (acc drop launch) else acc drop launch
      let earlier := if before : r.first.val<rect.first.val then NativeCappedCallTrace.scan step d plain fuel (NativeColdIntervals.left r rect before) (acc drop launch) else []
      have head : first.map (call drop)=earlier := by dsimp only [first,earlier];split <;> first | apply ih | rfl
      have before : acc drop left=pre := by dsimp only [left,pre];split <;> first | apply scanned drop rich plain compatible | rfl
      let mid := hot rich p.index (rich.first p) left
      let center := hot plain p.index (plain.first p) pre
      have middle : acc drop mid=center := (handed drop rich plain compatible p.index (rich.first p) left).trans (congrArg₂ (hot plain p.index) (compatible.first p) before)
      have key : call drop ⟨p.index,rich.first p,left.state⟩=⟨p.index,plain.first p,pre.state⟩ :=
        congrArg₂ (Call.mk p.index) (compatible.first p) (congrArg Acc.state before)
      simp only [NativeCappedCallTrace.scan,show (acc drop a).opened=a.opened from rfl,
        show (acc drop a).state=a.state from rfl,show (step r a.opened a.state).pivot=some p from selected,List.map_append,List.map_cons]
      apply congrArg₂ List.append head
      apply congrArg₂ List.cons key
      split
      · rename_i after_
        exact (ih (NativeColdIntervals.right r rect after_) mid).trans (congrArg (NativeCappedCallTrace.scan step d plain fuel _) middle)
      · rfl

include compatible in
theorem selected (xs : List (Item M h m)) (a : Acc A T t h m M) :
    (NativeCappedCallTrace.sweep step d rich xs a).map (call drop)=NativeCappedCallTrace.sweep step d plain (xs.map (item drop)) (acc drop a) := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | cold r =>
      simp only [List.map_cons,item,NativeCappedCallTrace.sweep,List.map_append]
      exact congrArg₂ List.append (calling drop rich plain compatible step d _ r a)
        ((ih _).trans (congrArg (NativeCappedCallTrace.sweep step d plain _) (scanned drop rich plain compatible step d _ r a)))
    | hot i v =>
      simp only [List.map_cons,item,NativeCappedCallTrace.sweep]
      exact congrArg (List.cons (call drop ⟨i,v,a.state⟩)) ((ih _).trans
        (congrArg (NativeCappedCallTrace.sweep step d plain _) (handed drop rich plain compatible i v a)))

variable {V I : Type} [DecidableEq A] {G : Graph V ℝ≥0 I} {pts : Anchors A V}
variable (slots : Handles A h) (leaders : Array (Index h)) (gaps : NativeGapRelease.Children G pts m)
variable (services : Frame w → Service A T t h m M) (native : Frame w → Service A T t h m N)

theorem frames (project : ∀f,Projects drop (services f) (native f)) (fs : List (Frame w)) (s : Loop A T t h m M) :
    loop drop (NativeCappedProgram.frames slots leaders gaps d services fs s)=
      NativeCappedProgram.frames slots leaders gaps d native fs (loop drop s) := by
  induction fs generalizing s with
  | nil => rfl
  | cons f fs ih =>
    let step : Step A T t h m := NativeColdForce.step slots leaders gaps d f
    let local_ := NativeCappedSweep.frame step d (services f) s.items s.opened s.physical
    let sp := loop drop s
    let old := NativeCappedSweep.frame step d (native f) sp.items sp.opened sp.physical
    have same : acc drop local_.1=old.1 := swept drop _ _ (project f) step d s.items _
    have reverse := congrArg (fun a => (a : Acc A T t h m N).reverse) same
    have outputs : local_.2.map (item drop)=old.2 := by
      change local_.1.reverse.reverse.map _=old.1.reverse.reverse
      rw [List.map_reverse]
      exact congrArg List.reverse reverse
    let next : Loop A T t h m M := ⟨fee local_.1.state (1+s.items.length+local_.1.served+local_.2.length),local_.1.opened,local_.2⟩
    let prior : Loop A T t h m N := ⟨fee old.1.state (1+sp.items.length+old.1.served+old.2.length),old.1.opened,old.2⟩
    have fields : loop drop next=prior := by
      have left := congrArg Acc.state same
      have bits := congrArg Acc.opened same
      have served := congrArg Acc.served same
      have lengths : local_.2.length=old.2.length := (List.length_map ..).symm.trans (congrArg List.length outputs)
      change local_.1.state=old.1.state at left
      change local_.1.opened=old.1.opened at bits
      change local_.1.served=old.1.served at served
      simp only [loop,next,prior,sp,List.length_map,left,bits,served,lengths,outputs]
    exact (ih next).trans (congrArg (NativeCappedProgram.frames slots leaders gaps d native fs) fields)

theorem calls (project : ∀f,Projects drop (services f) (native f)) (fs : List (Frame w)) (s : Loop A T t h m M) :
    (NativeCappedCallTrace.frames d slots leaders gaps services fs s).map (Prod.map id (call drop))=
      NativeCappedCallTrace.frames d slots leaders gaps native fs (loop drop s) := by
  induction fs generalizing s with
  | nil => rfl
  | cons f fs ih =>
    let step : Step A T t h m := NativeColdForce.step slots leaders gaps d f
    let hits := NativeCappedCallTrace.frame step d (services f) s.items s.opened s.physical
    let prior := loop drop s
    let old := NativeCappedCallTrace.frame step d (native f) prior.items prior.opened prior.physical
    have head : hits.map (call drop)=old := selected drop _ _ (project f) step d s.items _
    let next := (NativeCappedProbeLedger.advance slots leaders gaps d services ⟨s,{}⟩ f).current
    let prev := (NativeCappedProbeLedger.advance slots leaders gaps d native ⟨prior,{}⟩ f).current
    have transfer : loop drop next=prev := frames drop d slots leaders gaps services native project [f] s
    simp only [NativeCappedCallTrace.frames,List.map_append,List.map_map]
    apply congrArg₂ List.append
    · change hits.map (fun x => (f,call drop x))=old.map (Prod.mk f)
      simpa only [List.map_map,Function.comp_def] using congrArg (List.map (Prod.mk f)) head
    · exact (ih next).trans (congrArg (NativeCappedCallTrace.frames d slots leaders gaps native fs) transfer)

end UndirectedSSSP.NativeSoftBodyStampedSweep
