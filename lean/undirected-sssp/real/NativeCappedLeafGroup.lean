import NativeCappedLeafEffects

/-! Exhaustion of an actual terminal roster. A group of any arity may
name its real leaves through arbitrary equal-width binary wrappers.
In an inclusive final frame the literal recursive services retire all
the children of a fresh range, leaving neither hot nor cold records. -/

noncomputable section
namespace UndirectedSSSP.NativeCappedLeafGroup

open scoped NNReal
open NativeColdProgram (Program Saved Window Group fresh fee)
open NativeColdOffers (Handles)
open NativeColdPhysical (State)
open NativeColdIntervals (Range)
open NativeClockPhysical (Path)
open NativeClockGaps (Anchors)
open NativeClockMachine (Frame)
open NativeColdPivot (Directory)
open NativeColdTerminal (Route)
open NativeColdOrder (Service Acc)
open NativeSplitBlocks (Index)
open NativePhysicalCalendar (Addressing)
open NativeCappedEffects (Effect Band Ready Finishes)
open OriginalOutput (Graph)
open PhysicalBusiness (GraphRows)
open MarkTree (Site)
variable {A T V I : Type} {G : Graph V ℝ≥0 I} {pts : Anchors A V} {point : T → V}
variable {zone : Range h} (bands : NativeColdBands.Children zone m) (slots : Handles A h) (leaders : Array (Index h))
variable (d : Directory h m) (places : NativeCappedBands.Located bands slots leaders d)

theorem distinct : Function.Injective places.names := by
  intro i j same
  apply bands.ordered.injective
  exact congrArg Fin.val ((slots.inverse _ _ (places.present i)).symm.trans
    ((congrArg slots.position same).trans (slots.inverse _ _ (places.present j))))

def leaf (G : Graph V ℝ≥0 I) (pts : Anchors A V) (h : Nat) (k : Nat) (b : Bool) : Program G pts h k (.vertex b) :=
  match k with
  | 0 => .leaf b
  | _+1 => .inl (.leaf b)

variable [DecidableEq A] [DecidableEq T] (loc : Addressing A T full) (rows : GraphRows G point)
variable (gaps : NativeGapRelease.Children G pts m) (flags : Fin (m+1) → Bool)
variable (routes : ∀i,Route w t (.vertex (flags i))) (path : Path full t)

def service (k : Nat) (f : Frame w) :
    Service A T full h m ((i : Fin (m+1)) × Saved k (leaf G pts h k (flags i))) :=
  ⟨fun p => ⟨p.index,fresh k (leaf G pts h k (flags p.index)) p.key⟩,
   fun _ mem s =>
     let i := mem.1
     let there_ := NativeColdTerminal.descend f (routes i) path
     let result := NativeCappedProgram.run slots leaders loc rows k (leaf G pts h k (flags i)) ⟨_,.localCell f⟩ there_ mem.2 s
     (result.1,result.2.map fun saved => ⟨i,saved⟩)⟩

def Owns (i : Fin (m+1)) (a : A) := places.names i=a

variable (f : Frame w) (named : ∀i,loc.handle ((NativeColdTerminal.descend f (routes i) path).embed (.vertex (flags i)))=some (places.names i))

include named
theorem completes (k : Nat) (end_ : NativeColdForce.finalCell f=true) (p : NativeColdPivot.Pivot A h m)
    (s : State A T full h) :
    Finishes (Owns bands slots leaders d places) (service (pts:=pts) slots leaders loc rows flags routes path k f) p s := by
  let below := NativeColdTerminal.descend f (routes p.index) path
  let x := below.embed (.vertex (flags p.index))
  let cuts := below.lift fun _ => (NativeClockMachine.Parent.localCell f).hi
  let visited := NativeColdObservation.visit slots loc rows x (.localCell f) cuts (fee s 1)
  have forced := NativeCappedLeafEffects.forced slots loc rows x (.localCell f)
    (by simp [NativeColdObservation.limit,end_]) cuts (fee s 1)
  change visited.2=none ∧ ∀b,visited.1.store.machine.finished b=((fee s 1).store.machine.finished b || loc.handle x==some b) at forced
  have named_ : loc.handle x=some (places.names p.index) := named p.index
  have done_ (i : Fin (m+1)) (b : A) (belongs : places.names i=b) :
      visited.1.store.machine.finished b=NativeCappedEffects.bit (NativeCappedEffects.One p.index i) (s.store.machine.finished b) := by
    rw [forced.2 b,named_]
    subst b
    by_cases same : i=p.index
    · subst i;simp [NativeCappedEffects.bit,NativeCappedEffects.One]
    · have diff := fun eq => same ((distinct bands slots leaders d places eq).symm)
      simp [NativeCappedEffects.bit,NativeCappedEffects.One,same,beq_false_of_ne (show places.names p.index≠places.names i from diff),fee]
  cases k with
  | zero =>
    refine ⟨?_,done_⟩
    change visited.2.map _=none
    rw [forced.1];rfl
  | succ k =>
    refine ⟨?_,done_⟩
    change visited.2.map _=none
    rw [forced.1];rfl

theorem cold (k : Nat) (end_ : NativeColdForce.finalCell f=true) (s : State A T full h)
    (pending : ∀i,s.store.machine.finished (places.names i)=false) :
    let serv := service (pts:=pts) slots leaders loc rows flags routes path k f
    let out := NativeCappedSweep.frame (NativeColdForce.step slots leaders gaps d f) d serv [.cold zone]
      (Vector.replicate (m+1) false) s
    out.2=[] ∧ ∀i,out.1.opened.get i=true ∧ out.1.state.store.machine.finished (places.names i)=true := by
  intro serv out
  let begin_ : Acc A T full h m ((i : Fin (m+1)) × Saved k (leaf G pts h k (flags i))) :=
    ⟨s,Vector.replicate (m+1) false,[],0,0,0,0⟩
  let first : Fin (m+1) := 0
  let last := Fin.last m
  have all (i : Fin (m+1)) : Band first last i := ⟨Nat.zero_le _,Nat.le_of_lt_succ i.isLt⟩
  have fit : first.val≤last.val := Nat.zero_le _
  have ready : Ready places.names (Band first last) begin_ := fun i _ => ⟨Vector.getElem_replicate i.isLt,pending i⟩
  have finished := NativeCappedClosure.scan bands slots leaders gaps d places f end_ (Owns bands slots leaders d places)
    (fun _ => rfl) serv (fun p _ live => completes bands slots leaders d places loc rows flags routes path f named k end_ p live)
    (NativeColdOrder.length zone) first last fit begin_ ready (by rw [NativeCappedBands.full])
  rw [show bands.span first last fit=zone from NativeCappedBands.full bands] at finished
  have noItems : out.1.reverse=[] := finished.records
  refine ⟨congrArg List.reverse noItems,?_⟩
  intro i
  exact ⟨(finished.marks i).trans (NativeCappedEffects.yes (all i) _),
    (finished.leaves i _ rfl).trans (NativeCappedEffects.yes (all i) _)⟩

end UndirectedSSSP.NativeCappedLeafGroup
