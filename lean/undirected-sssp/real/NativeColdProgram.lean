import NativeColdTerminal
import NativeColdBands

/-! Executable recursive calendar on typed physical roots. The only
children serviced in a frame are the attained cold pivots and the hot
children preserved by the preceding frame. Each hot child stores its
own native grid cursor, opened bits and surviving range list. -/

noncomputable section
namespace UndirectedSSSP.NativeColdProgram

open scoped NNReal
open NativeClockGaps (Anchors)
open NativeGapRelease (Children)
open NativeColdPivot (Directory)
open NativeColdIntervals (Range)
open NativeColdOffers (Handles)
open NativeColdPhysical (State)
open NativeColdOrder (Item Service)
open NativeClockPhysical (Path)
open NativeClockMachine (Frame Memo Parent)
open NativeColdTerminal (Route)
open OriginalOutput (Graph)
open PhysicalBusiness (GraphRows)
open NativePhysicalCalendar (Addressing)
open MarkTree (Site)
local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock
abbrev ClockTree := MarkTree.Tree ℝ

inductive Terminal : ClockTree → Type
  | quiet (g : ClockTree) : Terminal g
  | leaf (b : Bool) : Terminal (.vertex b)

structure Group (G : Graph V ℝ≥0 I) (points : Anchors A V) (h : Nat) (next : ClockTree → Type)
    (t : ClockTree) where
  width : ℝ
  positive : 0<width
  reserve : ℝ
  count : Nat
  range : Range h
  gaps : Children G points count
  directory : Directory h count
  target : Fin (count+1) → ClockTree
  route : ∀i,Route width t (target i)
  child : ∀i,next (target i)

def Program (G : Graph V ℝ≥0 I) (points : Anchors A V) (h : Nat) : Nat → ClockTree → Type _
  | 0,t => Terminal t
  | k+1,t => Terminal t ⊕ Group G points h (Program G points h k) t

structure Local (h m : Nat) (M : Type*) where
  first : ℝ
  cursor : Option Memo
  opened : Vector Bool (m+1)
  items : List (Item M h m)

variable {A T V I : Type} {G : Graph V ℝ≥0 I} {points : Anchors A V}

def Saved : (k : Nat) → {t : ClockTree} → Program G points h k t → Type
  | 0,_,_ => Unit
  | _+1,_,.inl _ => Unit
  | k+1,_,.inr g => Local h g.count ((i : Fin (g.count+1)) × Saved k (g.child i))

def fresh : (k : Nat) → {t : ClockTree} → (p : Program G points h k t) → ℝ → Saved k p
  | 0,_,_,_ => ()
  | _+1,_,.inl _,_ => ()
  | _+1,_,.inr g,z => ⟨z,none,Vector.replicate (g.count+1) false,[.cold g.range]⟩

def fee (s : State A T full h) (work : Nat) : State A T full h :=
  {s with store:={s.store with work:=s.store.work+work}}

abbrev Window := (tag : Option ℝ) × Parent tag

variable [DecidableEq A] [DecidableEq T] {point : T → V}
variable (slots : Handles A h) (loc : Addressing A T full) (rows : GraphRows G point)

def terminal {t : ClockTree} (p : Terminal t) (win : Window) (path : Path full t) (s : State A T full h) :
    State A T full h × Option Unit :=
  match p with
  | .quiet _ => (s,none)
  | .leaf b =>
    NativeColdTerminal.visit slots loc rows (path.embed (.vertex b)) win.2.lo win.2.hi
      (path.lift fun _ => win.2.hi) (fee s 1)

structure Loop (A T : Type*) (full : ClockTree) (h m : Nat) (M : Type*) where
  physical : State A T full h
  opened : Vector Bool (m+1)
  items : List (Item M h m)

def frames (gaps : Children G points m) (directory : Directory h m) (service : (f : Frame w) → Service A T full h m M)
    (fs : List (Frame w)) (s : Loop A T full h m M) : Loop A T full h m M :=
  fs.foldl (fun a f =>
    let result := NativeColdOrder.frame slots gaps directory f (service f) a.items a.opened a.physical
    ⟨fee result.1.state (1+a.items.length+result.1.served+result.2.length),result.1.opened,result.2⟩) s

def retain (f : Option Memo) : Bool := match f with | none => true | some entry => entry.next.isSome

def run : (k : Nat) → {t : ClockTree} → (p : Program G points h k t) → Window → Path full t →
    Saved k p → State A T full h → State A T full h × Option (Saved k p)
  | 0,_,p,win,path,_,s => terminal slots loc rows p win path s
  | _+1,_,.inl p,win,path,_,s => terminal slots loc rows p win path s
  | k+1,_,.inr g,win,path,old,s =>
    let visit := NativeClockMachine.enter g.width g.positive g.reserve win.2 old.cursor (fun _ => some old.first)
    let dispatch : (f : Frame g.width) → Service A T full h g.count ((i : Fin (g.count+1)) × Saved k (g.child i)) := fun f =>
      ⟨fun selected => ⟨selected.index,fresh k (g.child selected.index) selected.key⟩,
       fun _ resident live =>
         let i := resident.1
         let below := NativeColdTerminal.descend f (g.route i) path
         let result := run k (g.child i) ⟨_,.localCell f⟩ below resident.2 live
         (result.1,result.2.map (fun mem => ⟨i,mem⟩))⟩
    let started := fee s (1+visit.tested+visit.setup+visit.probes)
    let last := frames slots g.gaps g.directory dispatch visit.frames ⟨started,old.opened,old.items⟩
    let after_ : Local h g.count _ := ⟨old.first,visit.saved,last.opened,last.items⟩
    (last.physical,if retain visit.saved then some after_ else none)

def begin (p : Program G points h k full) (lo : ℝ) (hi : NativeCuts.Cut ℝ) (s : State A T full h) :=
  run slots loc rows k p ⟨none,.root lo hi⟩ ⟨id,id⟩ (fresh k p lo) s

omit [DecidableEq A] in
theorem first_clock (g : Group G points h (Program G points h k) t) (z : ℝ) :
    let fresh_ := fresh (k+1) (.inr g) z
    fresh_.first=z ∧ fresh_.cursor=none ∧ fresh_.items=[.cold g.range] ∧
      ∀i,fresh_.opened.get i=false :=
  ⟨rfl,rfl,rfl,fun i => Vector.getElem_replicate i.isLt⟩

end UndirectedSSSP.NativeColdProgram
