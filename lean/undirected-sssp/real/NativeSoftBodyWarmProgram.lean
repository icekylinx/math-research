import NativeSoftBodyFusedTraversal
import NativeSoftBodyWarmOpenings

/-! A single warm-header page follows the selected child services of one
physical root. A new native cursor records its permanent header by the
compiler's packet ID. Its future resumes reuse the page. The warm leaf
receives the current page before it performs any heap operations. -/
noncomputable section
namespace UndirectedSSSP.NativeSoftBodyWarmProgram

open scoped NNReal
open NativeClockMachine (Parent Memo Visit)
open NativeCappedAuxSweep (Context Action Log log issued)
open NativeSoftBodyWarmOpenings (Header Cached)
open NativeColdPhysical (State)
open NativeColdGeometry (View)
open NativeColdBuild (Packet)
open NativeColdOffers (Handles)
open NativeColdProgram (Program Window Saved)
open NativeSoftBodyFusedTraversal (Cursor)
open NativeSoftBodyFusedProgram (Matches TerminalAt)
open NativeClockGaps (Anchors)
open NativeSplitBlocks (Index)
open OriginalOutput (Graph)
local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock

structure Page (n : Nat) where
  headers : Vector (Option Header) n
  calls : Nat
  cold : Nat
  writes : Nat

def blank (n : Nat) : Page n := ⟨Vector.replicate n none,0,0,0⟩

def write (id : Nat) (p : Parent tag) (prior : Option Memo) (v : Visit w) (bank : Page n) : Page n :=
  match prior with
  | some _ => {bank with calls:=bank.calls+1}
  | none =>
    let next := {bank with calls:=bank.calls+1,cold:=bank.cold+1}
    match v.saved with
    | none => next
    | some m =>
      if h : id<n then
        {next with headers:=bank.headers.set id (some (NativeSoftBodyWarmOpenings.header p m)) h,writes:=bank.writes+1}
      else next

def Good (p : Page n) := p.writes≤p.cold ∧ p.cold≤p.calls

theorem measured (id : Nat) (p : Parent tag) (prior : Option Memo) (v : Visit w) (s : Page n) :
    let out := write id p prior v s
    out.calls=s.calls+1 ∧ out.cold=s.cold+(if prior.isNone then 1 else 0) ∧
      out.writes≤s.writes+(if prior.isNone then 1 else 0) ∧ (Good s→Good out) := by
  cases prior <;> cases h : v.saved <;> by_cases bound : id<n <;> simp [write,h,bound,Good] <;> omega

theorem read_other (id : Nat) (p : Parent tag) (prior : Option Memo) (v : Visit w) (s : Page n)
    (j : Fin n) (distinct : id≠j.val) :
    (write id p prior v s).headers.get j=s.headers.get j := by
  cases prior with
  | some => rfl
  | none =>
    cases h : v.saved with
    | none => simp only [write,h]
    | some m =>
      by_cases bound : id<n
      · simp only [write,h,dite_eq_left bound]
        exact Vector.getElem_set_ne bound j.isLt distinct
      · simp only [write,h,dite_eq_right bound]

theorem entered {w span base : ℝ} (pos : 0<w) (p : Parent tag) (prior : Option Memo) (quote_ : Unit→Option ℝ)
    (s : Page n) (i : Fin n) (ready : Cached tag base w span pos prior (s.headers.get i))
    (reg : NativeCappedNormalizedCursor.Registered base p)
    (normal : ∀V,tag=some V→(∃j : Nat,V=(j:ℝ)*w) ∨ 2*span<V) :
    let visit := NativeClockMachine.enter w pos span p prior quote_
    let out := write i.val p prior visit s
    Cached tag base w span pos visit.saved (out.headers.get i) ∧ out.cold=s.cold+visit.tested := by
  intro v out
  have kept := NativeSoftBodyWarmOpenings.step pos p prior (s.headers.get i) quote_ ready reg normal
  constructor
  · cases prior with
    | none =>
      cases cell : s.headers.get i with
      | some h => rw [cell] at ready;exact False.elim ready
      | none =>
        have same : out.headers.get i=NativeSoftBodyWarmOpenings.remember (s.headers.get i) p v := by
          cases saved : v.saved with
          | none => simp [out,write,saved,cell,NativeSoftBodyWarmOpenings.remember]
          | some m =>
            simp only [out,write,saved,dite_eq_left i.isLt,cell,NativeSoftBodyWarmOpenings.remember,Option.orElse_none,Option.map_some]
            exact Vector.getElem_set_self i.isLt
        exact same ▸ kept
    | some m =>
      cases cell : s.headers.get i with
      | none => rw [cell] at ready;exact False.elim ready
      | some h =>
        have same : out.headers.get i=NativeSoftBodyWarmOpenings.remember (s.headers.get i) p v := by
          simp [out,write,cell,NativeSoftBodyWarmOpenings.remember]
        exact same ▸ kept
  · cases prior with
    | some m => rfl
    | none =>
      have bill : v.tested=1 := by
        cases q : quote_ () with
        | none => simp [v,NativeClockMachine.enter,q]
        | some z =>
          by_cases h : p.lo≤z ∧ p.hi.Admits z <;> simp [v,NativeClockMachine.enter,q,h,NativeClockMachine.advance]
      rw [bill]
      exact (measured i.val p none v s).2.1

structure Resident (U : Type) (n : Nat) where
  base : U
  page : Page n

def context (ctx : Context K U) (n : Nat) : Context K (Resident U n) :=
  ⟨ctx.allowed,fun k u => ctx.ready k u.base ∧ Good u.page⟩

def opening (ctx : Context (Log A T full) U) (n : Nat) :
    NativeSoftBodyFusedTraversal.Open (h:=h) (context ctx n) :=
  fun id p prior visit _s =>
    ⟨fun u => ((),⟨u.base,write id p prior visit u.page⟩),id_,fun u ok _ =>
      ⟨rfl,ok.1,(measured id p prior visit u.page).2.2.2 ok.2⟩⟩
where id_ {P : Prop} (h : P) : P := h

variable {A T V I U : Type} [DecidableEq A] {G : Graph V ℝ≥0 I} {pts : Anchors A V}
variable {ctx : Context (Log A T full) U}
variable (slots : Handles A h) (leaders : Array (Index h)) (business : NativeCappedKernel.Visitor A T full h)
variable (root : View A none full) (room : Nat) (table : Array (Option (Packet G pts)))

abbrev Select (ctx : Context (Log A T full) U) := ∀{b : Bool} {tag : Option ℝ} {v : View A tag (.vertex b)}
    (win : Window) {id parent} (c : Cursor root v id parent room) (_fit : TerminalAt (.leaf b) v id)
    (_space : id<room) (s : State A T full h) (_bank : Page room),
    Action ctx (log s) issued (NativeCappedKernel.terminal business (.leaf b) win c.pos.native s)

def observing (leaf : Select business root room ctx) :
    NativeSoftBodyFusedTraversal.Leaf (h:=h) business root room (context ctx room) := by
  intro b tag v win id parent c fit space s
  let selected := leaf win c fit space s
  exact ⟨fun live => let got := (selected live.page).eval live.base; (got.1,⟨got.2,live.page⟩),
    (selected (blank room)).prior,fun live start allowed =>
      let valid := (selected live.page).correct live.base start.1 allowed
      ⟨valid.1,valid.2,start.2⟩⟩

def run (leaf : Select business root room ctx) (k : Nat) {t} (program : Program G pts h k t)
    (win : Window) {tag} {view : View A tag t} {id parent} (c : Cursor root view id parent room)
    (checked : Matches table room k program view id parent) (cache : Saved k program) (s : State A T full h) :=
  NativeSoftBodyFusedTraversal.runWith slots leaders business root room table (observing business root room leaf)
    (opening ctx room) k program win c checked cache s

end UndirectedSSSP.NativeSoftBodyWarmProgram
