import NativeClockMachine
import NativePhysicalCalendar

/-! Execute persistent cell frames against the real physical book. State and
both child caches are threaded through every visit. Native plans occur only
in an erased witness, so proving the callback timing never replays a visit. -/

noncomputable section
namespace UndirectedSSSP.NativeClockPhysical

open scoped NNReal
open MarkTree (Site)
open NativeCuts (Cut Slice)
open NativeSchedule (Plan lowerCut)
open NativePhysicalCalendar (Addressing State decorate)
open NativeClockMachine (Parent Frame Memo Cache Shape)
open PhysicalBusiness (GraphRows)
open OriginalOutput (Graph)
local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock

structure Path (full g : MarkTree.Tree ℝ) where
  embed : Site g → Site full
  lift : (Site g → Cut ℝ) → Site full → Cut ℝ

def Path.left {full l r} {w : ℝ} (path : Path full (.join l w r)) (f : Frame w) : Path full l :=
  ⟨path.embed ∘ Site.left,fun cuts => path.lift (PhysicalBusiness.leftView f.slice cuts)⟩

def Path.right {full l r} {w : ℝ} (path : Path full (.join l w r)) (f : Frame w) : Path full r :=
  ⟨path.embed ∘ Site.right,fun cuts => path.lift (PhysicalBusiness.rightView f.slice cuts)⟩

structure Work where
  lookups : Nat := 0
  firstReads : Nat := 0
  alignment : Nat := 0
  probes : Nat := 0
  visits : Nat := 0
  leaves : Nat := 0
  deriving Inhabited

def Work.add (a b : Work) : Work :=
  ⟨a.lookups+b.lookups,a.firstReads+b.firstReads,a.alignment+b.alignment,
    a.probes+b.probes,a.visits+b.visits,a.leaves+b.leaves⟩

variable {A T V I : Type*} [DecidableEq A] [DecidableEq T]
variable {graph : Graph V ℝ≥0 I} {point : T → V} {full : MarkTree.Tree ℝ}
variable (loc : Addressing A T full) (rows : GraphRows graph point)

def Witness {g} (path : Path full g) (lo : ℝ) (hi : Cut ℝ) (a b : State A T full) : Prop :=
  ∃ p : Plan (State A T full) g lo hi,
    (NativeSchedule.run (decorate loc rows p path.embed path.lift) a.book.next a).1=b

structure Result {g} (path : Path full g) (lo : ℝ) (hi : Cut ℝ) (s : State A T full) (M : Type*) where
  state : State A T full
  memo : M
  work : Work
  executed : Witness loc rows path lo hi s state

variable {loc rows}

private theorem skip {g} (path : Path full g) {lo hi} (bounds : (lowerCut lo).Included hi) (s : State A T full) :
    Witness loc rows path lo hi s s := ⟨.skip bounds,rfl⟩

private theorem within {g} {path : Path full g} {lo hi i j} {a b : State A T full}
    (before : (lowerCut lo).Included (lowerCut i)) (body : Witness loc rows path i j a b)
    (after : j.Included hi) : Witness loc rows path lo hi a b := by
  obtain ⟨p,eq⟩ := body
  exact ⟨.within before p after,eq⟩

private theorem later {g} {path : Path full g} {lo i j hi} {a b c : State A T full}
    (one : Witness loc rows path lo i a b) (sep : i.Included (lowerCut j))
    (two : Witness loc rows path j hi b c) : Witness loc rows path lo hi a c := by
  obtain ⟨p,was⟩ := one
  obtain ⟨q,next⟩ := two
  let head := NativeSchedule.run (decorate loc rows p path.embed path.lift) a.book.next a
  have count := (NativePhysicalCalendar.decorate_run loc rows p path.embed path.lift a.book.next a rfl).1
  change head.1=b at was
  change head.1.book.next=a.book.next+head.2.length at count
  refine ⟨.next p sep q,?_⟩
  change (NativeSchedule.run (decorate loc rows q path.embed path.lift) (a.book.next+head.2.length) head.1).1=c
  rwa [←count,was]

private theorem children {l r w} (path : Path full (.join l w r)) (f : Frame w) {a b c : State A T full}
    (left : Witness loc rows (path.left f) f.slice.lower f.slice.rightCut a b)
    (right : Witness loc rows (path.right f) f.slice.lower f.slice.rightCut b c) :
    Witness loc rows path f.slice.lower f.slice.rightCut a c := by
  obtain ⟨p,was⟩ := left
  obtain ⟨q,next⟩ := right
  let head := NativeSchedule.run (decorate loc rows p (path.left f).embed (path.left f).lift) a.book.next a
  have count := (NativePhysicalCalendar.decorate_run loc rows p (path.left f).embed (path.left f).lift a.book.next a rfl).1
  change head.1=b at was
  change head.1.book.next=a.book.next+head.2.length at count
  refine ⟨.cell f.slice p q,?_⟩
  change (NativeSchedule.run (decorate loc rows q (path.right f).embed (path.right f).lift)
    (a.book.next+head.2.length) head.1).1=c
  rwa [←count,was]

/-- Execute an ordered list once. Every later local frame sees the book
and persistent child caches left by the preceding one. -/
def sweep {g : MarkTree.Tree ℝ} {w : ℝ} {M : Type*} (path : Path full g) {lo : ℝ} {hi : Cut ℝ}
    (bounds : (lowerCut lo).Included hi) (frames : List (Frame w))
    (good : ∀ f∈frames,lo≤f.slice.lower ∧ f.slice.rightCut.Included hi ∧ f.slice.rightCut.Admits f.slice.lower)
    (order : frames.Pairwise (fun f j => NativeCursorPlan.Before f.slice j.slice))
    (step : ∀ (f : Frame w), (lowerCut f.slice.lower).Included f.slice.rightCut →
      (s : State A T full) → M → Result loc rows path f.slice.lower f.slice.rightCut s M)
    (s : State A T full) (memo : M) : Result loc rows path lo hi s M :=
  match frames with
  | [] => ⟨s,memo,{},skip path bounds s⟩
  | [f] =>
    let ok := good f List.mem_cons_self
    let one := step f (NativeSchedule.openBelow ok.2.2) s memo
    ⟨one.state,one.memo,one.work,within (NativeSchedule.open_le ok.1) one.executed ok.2.1⟩
  | f::j::rest => by
    have head := good f List.mem_cons_self
    have tail := (List.pairwise_cons.mp order).2
    have next := good j (List.mem_cons_of_mem _ List.mem_cons_self)
    have localBounds := (NativeSchedule.openBelow next.2.2).inc_trans next.2.1
    have localGood (i) (h : i∈j::rest) : j.slice.lower≤i.slice.lower ∧ i.slice.rightCut.Included hi ∧
        i.slice.rightCut.Admits i.slice.lower := by
      refine ⟨?_,(good i (List.mem_cons_of_mem _ h)).2⟩
      rcases List.mem_cons.mp h with eq|more
      · rw [eq]
      · exact (lt_of_not_ge ((List.pairwise_cons.mp tail).1 i more (v:=j.slice.lower) next.2.2)).le
    let one := step f (NativeSchedule.openBelow head.2.2) s memo
    let more := sweep path localBounds (j::rest) localGood tail step one.state one.memo
    exact ⟨more.state,more.memo,one.work.add more.work,within (NativeSchedule.open_le head.1)
      (later one.executed ((List.pairwise_cons.mp order).1 j List.mem_cons_self) more.executed) (Cut.inc_refl _)⟩
termination_by frames.length

variable (loc rows)

/-- A price source also returns the number of registers its implementation
read. Cold reference queries below inspect the actual addressed handles. -/
abbrev Reader (A T : Type*) (full : MarkTree.Tree ℝ) :=
  (g : MarkTree.Tree ℝ) → (Site g → Site full) → State A T full → Option ℝ × Nat

def smaller : Option ℝ → Option ℝ → Option ℝ
  | none,b => b
  | a,none => a
  | some a,some b => some (min a b)

omit [DecidableEq A] [DecidableEq T] in
def reference : Reader A T full
  | .vertex m,embed,s =>
    match loc.handle (embed (.vertex m)) with
    | none => (none,1)
    | some a => (if s.machine.finished a then none else some (s.machine.key a),1)
  | .join l _ r,embed,s =>
    let left := reference l (embed ∘ Site.left) s
    let right := reference r (embed ∘ Site.right) s
    (smaller left.1 right.1,left.2+right.2+1)

/-- An active real offer at an addressed descendant of this tree. -/
def Offered {g : MarkTree.Tree ℝ} (embed : Site g → Site full) (s : State A T full) (z : ℝ) :=
  ∃ v a,loc.handle (embed v)=some a ∧ s.machine.finished a=false ∧ s.machine.key a=z

def Least (P : ℝ → Prop) : Option ℝ → Prop
  | none => ∀ z,¬P z
  | some x => P x ∧ ∀ z,P z → x≤z

private theorem merge_min {P Q : ℝ → Prop} {a b : Option ℝ} (l : Least P a) (r : Least Q b) :
    Least (fun x => P x ∨ Q x) (smaller a b) := by
  cases a with
  | none =>
    cases b with
    | none => exact fun z hit => hit.elim (l z) (r z)
    | some y => exact ⟨.inr r.1,fun z h => h.elim (fun bad => (l z bad).elim) (r.2 z)⟩
  | some x =>
    cases b with
    | none => exact ⟨.inl l.1,fun z h => h.elim (l.2 z) (fun bad => (r z bad).elim)⟩
    | some y =>
      constructor
      · change P (min x y) ∨ Q (min x y)
        by_cases le : x≤y
        · rw [min_eq_left le];exact .inl l.1
        · rw [min_eq_right (le_of_not_ge le)];exact .inr r.1
      · exact fun z hit => hit.elim (fun h => (min_le_left ..).trans (l.2 z h)) (fun h => (min_le_right ..).trans (r.2 z h))

omit [DecidableEq A] [DecidableEq T] in
theorem reference_min (g : MarkTree.Tree ℝ) (embed : Site g → Site full) (s : State A T full) :
    Least (Offered loc embed s) (reference loc g embed s).1 := by
  induction g with
  | vertex m =>
    cases found : loc.handle (embed (.vertex m)) with
    | none =>
      simp only [reference,found,Least]
      rintro z ⟨v,a,h,_⟩
      cases v
      rw [found] at h
      contradiction
    | some a =>
      cases done : s.machine.finished a with
      | false =>
        simp only [reference,found,done,Bool.false_eq_true,↓reduceIte,Least]
        refine ⟨⟨.vertex m,a,found,done,rfl⟩,?_⟩
        rintro z ⟨v,b,h,_,rfl⟩
        cases v
        rw [found] at h
        rw [Option.some.inj h]
      | true =>
        simp only [reference,found,done,↓reduceIte,Least]
        rintro z ⟨v,b,h,live,_⟩
        cases v
        rw [found] at h
        rw [←Option.some.inj h,done] at live
        contradiction
  | join l w r il ir =>
    have relation : (fun x => Offered loc (embed ∘ Site.left) s x ∨ Offered loc (embed ∘ Site.right) s x)=
        Offered loc embed s := by
      funext x
      apply propext
      constructor
      · rintro (⟨v,a,h,alive,key⟩|⟨v,a,h,alive,key⟩)
        · exact ⟨.left v,a,h,alive,key⟩
        · exact ⟨.right v,a,h,alive,key⟩
      · rintro ⟨v,a,h,alive,key⟩
        cases v with
        | left v => exact .inl ⟨v,a,h,alive,key⟩
        | right v => exact .inr ⟨v,a,h,alive,key⟩
    rw [←relation]
    exact merge_min (il _) (ir _)

/-- The baseline representation explicitly counts every cold subtree access. -/
def treeReads : MarkTree.Tree ℝ → Nat
  | .vertex _ => 1
  | .join l _ r => treeReads l+treeReads r+1

omit [DecidableEq A] [DecidableEq T] in
theorem reference_reads (g : MarkTree.Tree ℝ) (embed : Site g → Site full) (s : State A T full) :
    (reference loc g embed s).2=treeReads g := by
  induction g with
  | vertex m => cases found : loc.handle (embed (.vertex m)) <;> simp [reference,found,treeReads]
  | join l w r il ir => simp only [reference,treeReads,il,ir]

/-- The split range is read only before the first opening. A shared merge
takes both children through exactly the incoming physical frame. -/
def execute (read : Reader A T full) : {k : Option ℝ} → {g : MarkTree.Tree ℝ} → (shape : Shape k g) →
    (p : Parent k) → (bounds : (lowerCut p.lo).Included p.hi) → (path : Path full g) →
    (s : State A T full) → Cache shape → Result loc rows path p.lo p.hi s (Cache shape)
  | _,_,.leaf m,_p,bounds,path,s,_ =>
    let template := Plan.leaf m bounds (⟨fun _ => none,fun _ x => x⟩ : NativeSchedule.Action (State A T full))
    let out := NativeSchedule.run (decorate loc rows template path.embed path.lift) s.book.next s
    ⟨out.1,(),{leaves:=1},⟨template,rfl⟩⟩
  | _,_,.quiet _,_p,bounds,path,s,_ => ⟨s,(),{},skip path bounds s⟩
  | _,_,.share w left right,.localCell f,bounds,path,s,saved =>
    let l := execute read left (.localCell f) bounds (path.left f) s saved.1
    let r := execute read right (.localCell f) bounds (path.right f) l.state saved.2
    ⟨r.state,(l.memo,r.memo),({visits:=1} : Work).add (l.work.add r.work),children path f l.executed r.executed⟩
  | _,_,.clock w pos span left right,p,bounds,path,s,saved =>
    let query := match saved.1 with
      | some _ => (none,0)
      | none => read _ path.embed s
    let v := NativeClockMachine.enter w pos span p saved.1 (fun _ => query.1)
    let good := NativeClockMachine.ordered w pos span p saved.1 (fun _ => query.1)
    let step (f : Frame w) (bounds : (lowerCut f.slice.lower).Included f.slice.rightCut)
        (s : State A T full) (memo : Cache left × Cache right) :=
      let l := execute read left (.localCell f) bounds (path.left f) s memo.1
      let r := execute read right (.localCell f) bounds (path.right f) l.state memo.2
      (⟨r.state,(l.memo,r.memo),({visits:=1} : Work).add (l.work.add r.work),children path f l.executed r.executed⟩ :
        Result loc rows path f.slice.lower f.slice.rightCut s (Cache left × Cache right))
    let run := sweep path bounds v.frames good.inside good.forward step s saved.2
    let work : Work := {lookups:=v.tested,firstReads:=query.2,alignment:=v.setup,probes:=v.probes}
    ⟨run.state,(v.saved,run.memo),work.add run.work,run.executed⟩

/-- Start from the true root addresses, no initialized child clocks and the
current physical book. The one-pass computed state has a legal native plan. -/
def root (read : Reader A T full) (shape : Shape none full) (lo : ℝ) (hi : Cut ℝ)
    (bounds : (lowerCut lo).Included hi) (s : State A T full) :=
  execute loc rows read shape (.root lo hi) bounds ⟨id,id⟩ s (NativeClockMachine.fresh shape)

theorem actual (read : Reader A T full) (shape : Shape none full) (lo : ℝ) (hi : Cut ℝ)
    (bounds : (lowerCut lo).Included hi) (s : State A T full) :
    Witness loc rows ⟨id,id⟩ lo hi s (root loc rows read shape lo hi bounds s).state :=
  (root loc rows read shape lo hi bounds s).executed

end UndirectedSSSP.NativeClockPhysical
