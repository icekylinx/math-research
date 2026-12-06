import NativeColdRanks
import NativeColdPreserve

/-! Exact eligibility of a cold pivot in its current parent frame.
The proxy query attains one real handle whenever the interval contains
a finite named price. Under the live range and physical frontier
conditions, any eligible handle therefore obliges the executor to open
a child in this frame, even when the winning handle is a different one. -/

noncomputable section
namespace UndirectedSSSP.NativeColdAdmission

open scoped NNReal
open NativeColdPivot (Directory Pivot)
open NativeColdOffers (Handles Synced raw)
open NativeColdIntervals (Range Includes Within)
open NativeSplitBlocks (Index)
open NativeSplitScopes (Span)
open NativeSplitBank (Winner query)
open NativeSplitRegisters (Price)
open NativeSplitInvariant (Correct)
open NativeColdPhysical (State)
open NativeClockMachine (Frame)
open NativeGapRelease (Children)
open NativeClockGaps (Anchors)
open OriginalOutput (Graph)
local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock

variable {A T V I : Type} {G : Graph V ℝ≥0 I} {points : Anchors A V}
variable (slots : Handles A h) (d : Directory h m) {w : ℝ} (f : Frame w) (r : Range h)
variable (opened : Vector Bool (m+1)) (s : State A T g h)

def Due := ∃ (x : Index h) (a : A),Includes r x ∧ slots.names.get x=some a ∧ f.slice.Contains (s.store.machine.key a)

structure Current : Prop where
  pending : ∀x a,Includes r x → slots.names.get x=some a →
    s.store.machine.finished a=false ∧ f.slice.lower≤s.store.machine.key a
  lookup : ∀x a,Includes r x → slots.names.get x=some a →
    ∃i,NativeColdPivot.child d x=some i ∧ opened.get i=false ∧ Within r (d.bounds.get i)

theorem attained {cuts : Index h → Prop} (saved : Synced slots s.store) (aligned : Correct 3 h s.store.bank cuts)
    (span : Span cuts r.first r.last) (x : Index h) (a : A) (inside : Includes r x) (named : slots.names.get x=some a) :
    let got := (query 3 h s.store.bank r.first r.last).state
    ∃b,Includes r got.1 ∧ slots.names.get got.1=some b ∧ got.2=(s.store.machine.key b:Price) ∧
      s.store.machine.key b≤s.store.machine.key a := by
  let got := (query 3 h s.store.bank r.first r.last).state
  obtain ⟨at_,value,lowest⟩ := NativeColdOffers.least saved aligned r.first r.last span
  have less : got.2≤(s.store.machine.key a:Price) := by simpa [named,raw] using lowest x inside
  change raw s.store.machine.key (slots.names.get got.1)=got.2 at value
  cases who : slots.names.get got.1 with
  | none =>
    rw [who] at value
    change (⊤:Price)=got.2 at value
    rw [←value] at less;simp at less
  | some b =>
    rw [who] at value
    change (s.store.machine.key b:Price)=got.2 at value
    refine ⟨b,at_,who,value.symm,?_⟩
    rwa [←value,WithTop.coe_le_coe] at less

theorem admits (live : Current slots d f r opened s) {cuts : Index h → Prop} (saved : Synced slots s.store)
    (aligned : Correct 3 h s.store.bank cuts) (span : Span cuts r.first r.last) (due : Due slots f r s) :
    let got := (query 3 h s.store.bank r.first r.last).state
    ∃p,NativeColdPivot.pick slots d f r opened s got=some p ∧ p.key=s.store.machine.key p.handle := by
  classical
  obtain ⟨x,a,inside,named,accepted⟩ := due
  let got := (query 3 h s.store.bank r.first r.last).state
  obtain ⟨b,where_,found,value,small⟩ := attained slots r s saved aligned span x a inside named
  obtain ⟨unfinished,future⟩ := live.pending got.1 b where_ found
  obtain ⟨i,cached,off,bounded⟩ := live.lookup got.1 b where_ found
  have yes : f.slice.Contains (s.store.machine.key b) := ⟨future,f.slice.rightCut.downward small accepted.2⟩
  let p : Pivot A h m := ⟨i,got.1,b,s.store.machine.key b⟩
  refine ⟨p,?_,rfl⟩
  have names : slots.names.get got.1=some b := found
  have key : (got.2:Option ℝ)=some (s.store.machine.key b) := value
  have admit : NativeColdPivot.eligible w f (s.store.machine.key b)=true := decide_eq_true yes
  have range : NativeColdPivot.inside r (d.bounds.get i)=true := decide_eq_true bounded
  change NativeColdPivot.pick slots d f r opened s got=some p
  simp [NativeColdPivot.pick,key,names,unfinished,admit,cached,off,range,p]

theorem exact [DecidableEq A] (c : Children G points m) (live : Current slots d f r opened s)
    {cuts : Index h → Prop} (saved : Synced slots s.store) (aligned : Correct 3 h s.store.bank cuts)
    (span : Span cuts r.first r.last) :
    (NativeColdPivot.step slots c d f r opened s).pivot.isSome ↔ Due slots f r s := by
  rw [NativeColdOrder.selected]
  constructor
  · intro took
    obtain ⟨p,found⟩ := Option.isSome_iff_exists.mp took
    let got := (query 3 h s.store.bank r.first r.last).state
    obtain ⟨leaf,named,key,inside,_⟩ := NativeColdPivot.found slots d f r opened s got found
    obtain ⟨inRange,price,_⟩ := NativeColdOffers.least saved aligned r.first r.last span
    have eq : raw s.store.machine.key (slots.names.get got.1)=got.2 := price
    rw [←leaf,named,key] at eq
    have value : s.store.machine.key p.handle=p.key := WithTop.coe_inj.mp eq
    exact ⟨p.leaf,p.handle,leaf ▸ inRange,named,value ▸ inside⟩
  · intro due
    obtain ⟨p,found,_⟩ := admits slots d f r opened s live saved aligned span due
    exact Option.isSome_iff_exists.mpr ⟨p,found⟩

end UndirectedSSSP.NativeColdAdmission
