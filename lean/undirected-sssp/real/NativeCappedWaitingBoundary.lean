import NativeCappedMemoryDeadlines
import NativeCappedMetricPivot

/-! An actual split installs the quoted future time on the boundary
representative of each adjacent surviving range. Later recursive
physical callbacks and administrative operations can only lower it. -/

noncomputable section
namespace UndirectedSSSP.NativeCappedWaitingBoundary

open scoped NNReal
open NativeColdPhysical (State physical)
open NativeColdOffers (Handles)
open NativeColdProgram (Program Terminal Saved Window Loop)
open NativeClockPhysical (Path)
open NativeColdIntervals (Range)
open NativeColdPivot (Directory Pivot)
open NativeClockMachine (Frame)
open NativeGapRelease (Children Send)
open NativeClockGaps (Anchors)
open NativeColdOrder (Service)
open NativePhysicalCalendar (Addressing)
open NativeSplitBlocks (Index)
open MarkTree (Site)
open OriginalOutput (Graph)
variable {A T V I M : Type} [DecidableEq A] {G : Graph V ℝ≥0 I} {pts : Anchors A V} {point : T → V}
variable (slots : Handles A h) (leaders : Array (Index h)) (c : Children G pts m) (d : Directory h m) (f : Frame w)

def Limit (p : Pivot A h m) (q : Send c p.index) := NativeClockGaps.quote f p.key (c.reserve.get p.index) q.gap.cost

theorem opened (tags : Vector Bool (m+1)) (s : State A T full h) (p : Pivot A h m)
    (q : Send c p.index) (sent : q∈NativeGapRelease.issued c tags p.index) :
    let next := (NativeColdPivot.openChild slots c d f tags s p).physical
    next.store.machine.key (c.anchor.get q.target)≤max (s.store.machine.reached (c.anchor.get q.target)) (Limit c f p q) := by
  let os := NativeColdPhysical.messages c f tags p.index p.key
  let part := NativeColdIntervals.isolate s.store (d.bounds.get p.index)
  have isolated (r : Range h) : (NativeColdIntervals.isolate s.store r).machine=s.store.machine := by
    cases after_ : NativeSplitBlocks.next r.last <;> simp [NativeColdIntervals.isolate,after_,NativeColdOffers.partition]
  have changed := (NativeCappedKeyDrops.applyOffers slots part os).trans (congrArg (os.foldl WindowExhaustion.update) (isolated _))
  let offer : WindowExhaustion.Offer A := ⟨c.anchor.get q.target,p.key+c.reserve.get p.index+q.gap.cost,f.nominal+w⟩
  have issued : offer∈os := List.mem_map.mpr ⟨q,sent,rfl⟩
  change (os.foldl (NativeColdOffers.deliver slots) part).machine.key offer.destination≤_
  rw [changed];exact (NativeCappedOfferBook.delivered s.store.machine os).2.2 offer issued

theorem installed (r : Range h) (tags : Vector Bool (m+1)) (s : State A T full h) (p : Pivot A h m)
    (picked : (NativeColdForce.step slots leaders c d f r tags s).pivot=some p) (q : Send c p.index)
    (sent : q∈NativeGapRelease.issued c tags p.index) (started : s.store.machine.reached (c.anchor.get q.target)≤f.nominal+w) :
    (NativeColdForce.step slots leaders c d f r tags s).physical.store.machine.key (c.anchor.get q.target)≤Limit c f p q := by
  let got := NativeSplitBank.query 3 h s.store.bank r.first r.last
  let tested := {s with store:={s.store with work:=s.store.work+got.work+8}}
  let first := NativeColdPivot.step slots c d f r tags s
  have lo : s.store.machine.reached (c.anchor.get q.target)≤Limit c f p q := started.trans (le_max_left ..)
  cases test : NativeColdPivot.pick slots d f r tags s got.state with
  | some chosen =>
    have normal : first.pivot=some chosen := (NativeColdOrder.selected ..).trans test
    have same : chosen=p := Option.some.inj (by
      rw [NativeColdForce.chosen,show (NativeColdPivot.step slots c d f r tags s).pivot=some chosen from normal] at picked;exact picked)
    subst chosen
    have changed : first=NativeColdPivot.openChild slots c d f tags tested p := by
      simp only [first,NativeColdPivot.step,show NativeColdPivot.pick slots d f r tags s (NativeSplitBank.query 3 h s.store.bank r.first r.last).state=some p from test];rfl
    simp only [NativeColdForce.step,show (NativeColdPivot.step slots c d f r tags s).pivot=some p from normal]
    change first.physical.store.machine.key _≤_
    rw [changed]
    exact (opened slots c d f tags tested p q sent).trans (max_le lo le_rfl)
  | none =>
    have normal : first.pivot=none := (NativeColdOrder.selected ..).trans test
    have changed : first=⟨tested,tags,none⟩ := by
      simp only [first,NativeColdPivot.step,show NativeColdPivot.pick slots d f r tags s (NativeSplitBank.query 3 h s.store.bank r.first r.last).state=none from test];rfl
    cases final_ : NativeColdForce.finalCell f with
    | false => rw [NativeColdForce.chosen] at picked;simp [show (NativeColdPivot.step slots c d f r tags s).pivot=none from normal,final_] at picked
    | true =>
      have forced : NativeColdForce.next slots leaders d f r tags s=some p := by
        rw [NativeColdForce.chosen] at picked
        simpa [show (NativeColdPivot.step slots c d f r tags s).pivot=none from normal,final_] using picked
      simp only [NativeColdForce.step,show (NativeColdPivot.step slots c d f r tags s).pivot=none from normal,final_,↓reduceIte,forced]
      change (NativeColdPivot.openChild slots c d f tags (NativeColdProgram.fee (NativeColdProgram.fee first.physical 1) 8) p).physical.store.machine.key _≤_
      rw [changed];exact (opened slots c d f tags _ p q sent).trans (max_le lo le_rfl)

open NativeCappedFrontierFloor (Above)
omit [DecidableEq A] in
theorem before {m : Nat} (c : Children G pts m) {i j : Fin (m+1)} (adj : j.val+1=i.val) (opened : Vector Bool (m+1))
    (current : opened.get i=false) (off : opened.get j=false) :
    ∃q∈NativeGapRelease.issued c opened i,q.target=j := by
  induction i using Fin.cases with
  | zero => simp at adj
  | succ v =>
    have same : j=v.castSucc := Fin.ext (by change j.val=v.val;change j.val+1=v.val+1 at adj;omega)
    subst j
    let q : Send c v.succ := ⟨v.castSucc,(c.between v).back⟩
    exact ⟨q,by simp [NativeGapRelease.issued,NativeGapRelease.available,NativeGapRelease.before,current,off,q],rfl⟩

omit [DecidableEq A] in
theorem after {m : Nat} (c : Children G pts m) {i j : Fin (m+1)} (adj : i.val+1=j.val) (opened : Vector Bool (m+1))
    (current : opened.get i=false) (off : opened.get j=false) :
    ∃q∈NativeGapRelease.issued c opened i,q.target=j := by
  induction i using Fin.lastCases with
  | last => have high:=j.isLt;change m+1=j.val at adj;omega
  | cast i =>
    have same : j=i.succ := Fin.ext adj.symm
    subst j
    let q : Send c i.castSucc := ⟨i.succ,c.between i⟩
    exact ⟨q,by simp [NativeGapRelease.issued,NativeGapRelease.available,NativeGapRelease.after,current,off,q],rfl⟩

variable [DecidableEq T] (loc : Addressing A T full) (rows : PhysicalBusiness.GraphRows G point)

theorem callback (x : Site full) (a : A) (p : NativeClockMachine.Parent k) (cuts : Site full → NativeCuts.Cut ℝ) (s : State A T full h) :
    (NativeColdObservation.visit slots loc rows x p cuts s).1.store.machine.key a≤s.store.machine.key a := by
  unfold NativeColdObservation.visit
  cases loc.handle x with
  | none => exact le_rfl
  | some b =>
    dsimp only;split
    · exact le_rfl
    · cases NativeColdObservation.selected p (s.store.machine.key b) with
      | none => exact le_rfl
      | some z =>
        let actual := ClosedPhysicalRoot.work loc.ports rows (NativePhysicalCalendar.cutsFor loc cuts) b z s.store.machine.body
        let middle := {s.store.machine with body:=actual.1,finished:=fun a => a==b || s.store.machine.finished a}
        have same := congrArg NativePhysicalCalendar.State.machine (NativeCappedKeyDrops.callback slots loc rows x b cuts (ClosedPhysicalRoot.event loc.ports b z s.store.machine.body.next) s)
        exact (congrArg (fun m => m.key a) same).le.trans ((NativeCappedOfferBook.delivered middle actual.2).2.1 a)

omit [DecidableEq T] in
private theorem frames (gap : Children G pts m) (d : Directory h m) (serve : (f : Frame w) → Service A T full h m M)
    (a : A) (u : ℝ) (law : ∀f,NativeColdPreserve.Visits (fun s => s.store.machine.key a≤u) (serve f)) (fs : List (Frame w)) (s : Loop A T full h m M)
    (old : s.physical.store.machine.key a≤u) : (NativeCappedProgram.frames slots leaders gap d serve fs s).physical.store.machine.key a≤u := by
  induction fs generalizing s with
  | nil => exact old
  | cons f fs ih => exact ih _ (NativeCappedSweep.preserved (NativeColdForce.step slots leaders gap d f) d (serve f)
      (fun s => s.store.machine.key a≤u) (fun r bits state prior => ((NativeCappedKeyDrops.step slots gap d f leaders r bits state).keys a).trans prior)
      (law f) s.items ⟨s.physical,s.opened,[],0,0,0,0⟩ old)

theorem run (k : Nat) {t} (p : Program G pts h k t) (win : Window) (path : Path full t) (mem : Saved k p) (s : State A T full h) (a : A) :
    (NativeCappedProgram.run slots leaders loc rows k p win path mem s).1.store.machine.key a≤s.store.machine.key a := by
  have term {t} (p : Terminal t) (win : Window) (path : Path full t) (s : State A T full h) :
      (NativeCappedProgram.terminal slots loc rows p win path s).1.store.machine.key a≤s.store.machine.key a := by
    cases p with
    | quiet => exact le_rfl
    | leaf => exact callback slots loc rows _ a _ _ _
  induction k generalizing t win s with
  | zero => exact term p win path s
  | succ k ih =>
    cases p with
    | inl p => exact term p win path s
    | inr g =>
      rw [NativeCappedProgram.run]
      exact frames slots leaders g.gaps g.directory _ a _ (fun f _ mem live prior => (ih _ _ _ mem.2 live).trans prior) _ _ le_rfl

end UndirectedSSSP.NativeCappedWaitingBoundary
