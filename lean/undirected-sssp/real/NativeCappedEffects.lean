import NativeCappedMarks

/-! Exact child-bit and leaf effects for the final ordered sweep.
Splitting changes only the chosen child's opened bit. Servicing a
child discharges its own real leaves. Disjoint pieces preserve both
the readiness of later children and earlier completed observations. -/

noncomputable section
namespace UndirectedSSSP.NativeCappedEffects

open scoped NNReal
open NativeColdIntervals (Range)
open NativeColdOffers (Handles)
open NativeColdPhysical (State)
open NativeColdPivot (Directory Pivot)
open NativeClockMachine (Frame)
open NativeClockGaps (Anchors)
open NativeGapRelease (Children)
open NativeColdOrder (Acc Service hot)
open NativeSplitBlocks (Index)
open OriginalOutput (Graph)
variable {A T M V I : Type} {G : Graph V ℝ≥0 I} {pts : Anchors A V}

def bit (q : Prop) (prior : Bool) : Bool := by classical exact if q then true else prior

theorem yes {q : Prop} (valid : q) (old : Bool) : bit q old=true := by simp [bit,valid]
theorem no {q : Prop} (invalid : ¬q) (old : Bool) : bit q old=old := by simp [bit,invalid]

variable (owns : Fin (m+1) → A → Prop)

structure Effect (open_ retire : Fin (m+1) → Prop) (a b : Acc A T g h m M) : Prop where
  marks : ∀i,b.opened.get i=bit (open_ i) (a.opened.get i)
  leaves : ∀i x,owns i x → b.state.store.machine.finished x=bit (retire i) (a.state.store.machine.finished x)
  records : b.reverse=a.reverse

def None_ (_ : Fin (m+1)) := False
def One (i j : Fin (m+1)) := j=i
def Band (i j x : Fin (m+1)) := i.val≤x.val ∧ x.val≤j.val

theorem empty (a : Acc A T g h m M) : Effect owns None_ None_ a a :=
  ⟨fun i => (no (id (α:=False)) (a.opened.get i)).symm,fun _ x _ => (no (id (α:=False)) (a.state.store.machine.finished x)).symm,rfl⟩

private theorem mergeBits {P Q U : Prop} (united : U ↔ P ∨ Q) (old : Bool) : bit Q (bit P old)=bit U old := by
  classical
  by_cases p : P <;> by_cases q : Q <;> simp [bit,united,p,q]

theorem join {p q l r out done_ : Fin (m+1) → Prop} {a b c : Acc A T g h m M}
    (first : Effect owns p q a b) (second : Effect owns l r b c)
    (mark : ∀i,out i ↔ p i ∨ l i) (retire : ∀i,done_ i ↔ q i ∨ r i) : Effect owns out done_ a c := by
  refine ⟨?_,?_,second.records.trans first.records⟩
  · intro i;rw [second.marks,first.marks,mergeBits (mark i)]
  · intro i x h;rw [second.leaves _ _ h,first.leaves _ _ h,mergeBits (retire i)]

def Ready (name : Fin (m+1) → A) (area : Fin (m+1) → Prop) (a : Acc A T g h m M) :=
  ∀i,area i → a.opened.get i=false ∧ a.state.store.machine.finished (name i)=false

theorem preserved (name : Fin (m+1) → A) (named : ∀i,owns i (name i)) {p q l r : Fin (m+1) → Prop}
    {a b : Acc A T g h m M} (change : Effect owns p q a b) (old : Ready name l a)
    (clean : ∀i,r i → l i ∧ ¬p i ∧ ¬q i) : Ready name r b := by
  intro i inside
  obtain ⟨has,unmarked,unsettled⟩ := clean i inside
  rw [change.marks,change.leaves i _ (named i),no unmarked,no unsettled]
  exact old i has

variable [DecidableEq A] (slots : Handles A h) (leaders : Array (Index h)) (c : Children G pts m) (d : Directory h m) (f : Frame w)

theorem splitting (r : Range h) (a : Acc A T g h m M) (p : Pivot A h m)
    (taken : (NativeColdForce.step slots leaders c d f r a.opened a.state).pivot=some p) :
    let out := NativeColdForce.step slots leaders c d f r a.opened a.state
    let right := {a with state:=out.physical,opened:=out.opened,probes:=a.probes+1,starts:=a.starts+1}
    Effect owns (One p.index) None_ a right := by
  obtain ⟨same,flags⟩ := NativeCappedMarks.actual slots c d f leaders r a.opened a.state
  simp only [NativeCappedMarks.Flags,taken] at flags
  refine ⟨?_,?_,rfl⟩
  · intro i
    change (NativeColdForce.step slots leaders c d f r a.opened a.state).opened.get i=_
    rw [flags.2,NativeCappedMarks.get];by_cases same : i=p.index <;> simp [bit,One,same]
  · intro i x hx;exact (congrFun same x).trans (no (id (α:=False)) _).symm

variable (service : Service A T g h m M)

def Finishes (p : Pivot A h m) (s : State A T g h) :=
  let answer := service.visit p.index (service.first p) s
  answer.2=none ∧ ∀i x,owns i x → answer.1.store.machine.finished x=bit (One p.index i) (s.store.machine.finished x)

omit [DecidableEq A] in
theorem served (p : Pivot A h m) (a : Acc A T g h m M) (end_ : Finishes owns service p a.state) :
    Effect owns None_ (One p.index) a (hot service p.index (service.first p) a) := by
  refine ⟨fun _ => (no (id (α:=False)) _).symm,end_.2,?_⟩
  simp [hot,end_.1]

end UndirectedSSSP.NativeCappedEffects
