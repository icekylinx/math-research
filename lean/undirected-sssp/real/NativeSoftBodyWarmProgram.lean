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
        if (bank.headers.get ⟨id,h⟩).isNone then
          {next with headers:=bank.headers.set id (some (NativeSoftBodyWarmOpenings.header p m)) h,writes:=bank.writes+1}
        else next
      else next

def Good (p : Page n) := p.writes≤p.cold ∧ p.cold≤p.calls

theorem measured (id : Nat) (p : Parent tag) (prior : Option Memo) (v : Visit w) (s : Page n) :
    let out := write id p prior v s
    out.calls=s.calls+1 ∧ out.cold=s.cold+(if prior.isNone then 1 else 0) ∧
      out.writes≤s.writes+(if prior.isNone then 1 else 0) ∧ (Good s→Good out) := by
  cases prior <;> cases h : v.saved <;> by_cases bound : id<n <;> simp [write,h,bound,Good] <;> first | omega | split <;> simp_all; omega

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
        split
        · exact Vector.getElem_set_ne bound j.isLt distinct
        · rfl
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
            simp only [out,write,saved,dite_eq_left i.isLt,cell,Option.isNone_none,ite_true,NativeSoftBodyWarmOpenings.remember,Option.orElse_none,Option.map_some]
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

/-- A row is written at its first saved visit. A later cold visit to the
same numerical packet cannot overwrite the opening used by its proxies. -/
theorem permanent (id : Nat) (p : Parent tag) (prior : Option Memo) (v : Visit w) (s : Page n)
    (i : Fin n) (h : Header) (old : s.headers.get i=some h) :
    (write id p prior v s).headers.get i=some h := by
  by_cases at_ : id=i.val
  · subst id
    cases prior with
    | some => exact old
    | none =>
      cases saved : v.saved with
      | none => simpa only [write,saved] using old
      | some m => simp only [write,saved,dite_eq_left i.isLt,old,Option.isNone_some,Bool.false_eq_true,ite_false]
  · exact (read_other id p prior v s i at_).trans old

structure Call where
  id : Nat
  parentId : Nat
  span : ℝ
  tag : Option ℝ
  width : ℝ
  parent : Parent tag
  prior : Option Memo
  visit : Visit width
  generated : NativeSoftBodyFusedTraversal.Generated span parent prior visit

def Call.apply (c : Call) (s : Page n) := write c.id c.parent c.prior c.visit s

inductive History : List Call → Page n → Prop where
  | init : History [] (blank n)
  | record {xs s} : History xs s → (c : Call) → History (c::xs) (c.apply s)

def Logged (p : Page n) := ∃xs,History xs p

def Call.opens (c : Call) (i : Fin n) (h : Header) :=
  c.id=i.val ∧ c.prior=none ∧ ∃ (pos : 0<c.width) (z : ℝ),
    NativeSchedule.Contains c.parent.lo c.parent.hi z ∧
    h=NativeSoftBodyWarmOpenings.header c.parent (NativeCappedNormalizedCursor.first c.width pos z c.span c.parent)

private theorem born (c : Call) (s : Page n) (i : Fin n) (h : Header) (vacant : s.headers.get i=none)
    (seen : (c.apply s).headers.get i=some h) : c.opens i h := by
  obtain ⟨id,parentId,span,tag,w,p,prior,v,generated⟩ := c
  change (write id p prior v s).headers.get i=some h at seen
  have at_ : id=i.val := by
    by_contra away
    rw [read_other _ _ _ _ _ _ away,vacant] at seen
    contradiction
  subst id
  obtain ⟨pos,quote_,rfl⟩ := generated
  cases prior with
  | some => rw [show (write i.val p (some _) _ s).headers.get i=s.headers.get i from rfl,vacant] at seen; contradiction
  | none =>
    refine ⟨rfl,rfl,?_⟩
    cases price : quote_ () with
    | none => simp [NativeClockMachine.enter,price,write,vacant] at seen
    | some z =>
      by_cases accepted : p.lo≤z ∧ p.hi.Admits z
      · refine ⟨pos,z,accepted,?_⟩
        simp only [NativeClockMachine.enter,price,accepted,and_self,ite_true,NativeClockMachine.advance,write,
          dite_eq_left i.isLt,vacant,Option.isNone_none,ite_true] at seen
        rw [show (s.headers.set i.val _ i.isLt).get i=_ from Vector.getElem_set_self i.isLt] at seen
        exact (Option.some.inj seen).symm
      · simp [NativeClockMachine.enter,price,accepted,write,vacant] at seen

/-- Every header read at a selected leaf has its originating earlier
physical clock call in the page's own history. The floor, initial grid
origin and permanent cap are those of its accepted first offer. -/
theorem opening_in (s : Page n) {xs : List Call} (history : History xs s) (i : Fin n) (h : Header)
    (read : s.headers.get i=some h) : ∃c∈xs,c.opens i h := by
  induction history with
  | init => simp [blank,Vector.get] at read
  | @record xs s hist c ih =>
    cases old : s.headers.get i with
    | none => exact ⟨c,List.mem_cons_self,born c s i h old read⟩
    | some prior =>
      have still := permanent c.id c.parent c.prior c.visit s i prior old
      obtain rfl : prior=h := Option.some.inj (still.symm.trans read)
      obtain ⟨a,mem,launch⟩ := ih old
      exact ⟨a,List.mem_cons_of_mem _ mem,launch⟩

/-- A first save by a nested clock transfers the parent grid across its
actual lifetime. The unit and reserve in the normalization test come
from the physical program that made this call. -/
def Inherits (unit span : ℝ) (h : Header) : {tag : Option ℝ} → Parent tag → Prop
  | _,.root _ _ => True
  | _,@Parent.localCell width f => ∀origin,NativeAlignment.OnGrid origin width f.nominal →
    ((∃j : Nat,width=(j:ℝ)*unit) ∨ 2*span<width) →
    ∀x,NativeAlignment.OnGrid origin width x → h.first<x → x≤h.cap → NativeAlignment.OnGrid h.origin unit x

def Call.inherits (c : Call) (h : Header) := Inherits c.width c.span h c.parent

theorem grid_edge (c : Call) (i : Fin n) (h : Header) (launched : c.opens i h) : c.inherits h := by
  obtain ⟨id,parentId,span,tag,w,p,prior,v,generated⟩ := c
  obtain ⟨_,_,pos,z,accepted,rfl⟩ := launched
  cases p with
  | root => trivial
  | @localCell width f =>
    intro origin on normal x grid past alive
    exact NativeCappedClockRegular.child f origin w on pos z span accepted normal x grid past alive

theorem calls (s : Page n) {xs : List Call} (hist : History xs s) : s.calls=xs.length := by
  induction hist with
  | init => rfl
  | record _ c ih => exact (measured c.id c.parent c.prior c.visit _).1.trans (congrArg (·+1) ih)

structure Resident (U : Type) (n : Nat) where
  base : U
  page : Page n

def context (ctx : Context K U) (n : Nat) : Context K (Resident U n) :=
  ⟨ctx.allowed,fun k u => ctx.ready k u.base ∧ Good u.page ∧ Logged u.page⟩

def opening (ctx : Context (Log A T full) U) (n : Nat) :
    NativeSoftBodyFusedTraversal.Open (h:=h) (context ctx n) :=
  fun id parentId span p prior visit generated _s =>
    ⟨fun u => ((),⟨u.base,write id p prior visit u.page⟩),id_,fun u ok _ =>
      ⟨rfl,ok.1,(measured id p prior visit u.page).2.2.2 ok.2.1,
        let ⟨_,hist⟩ := ok.2.2; ⟨_,hist.record ⟨id,parentId,span,_,_,p,prior,visit,generated⟩⟩⟩⟩
where id_ {P : Prop} (h : P) : P := h

variable {A T V I U : Type} [DecidableEq A] {G : Graph V ℝ≥0 I} {pts : Anchors A V}
variable {ctx : Context (Log A T full) U}
variable (slots : Handles A h) (leaders : Array (Index h)) (business : NativeCappedKernel.Visitor A T full h)
variable (root : View A none full) (room : Nat) (table : Array (Option (Packet G pts)))

abbrev Select (ctx : Context (Log A T full) U) := ∀{b : Bool} {tag : Option ℝ} {v : View A tag (.vertex b)}
    (win : Window) {id parent} (c : Cursor root v id parent room) (_fit : TerminalAt (.leaf b) v id)
    (_space : id<room) (_occurs : NativeSoftBodyObservedPath.Packed c.pos win.2) (s : State A T full h) (_bank : Page room),
    Action ctx (log s) issued (NativeCappedKernel.terminal business (.leaf b) win c.pos.native s)

def observing (leaf : Select business root room ctx) :
    NativeSoftBodyFusedTraversal.Leaf (h:=h) business root room (context ctx room) := by
  intro b tag v win id parent c fit space within s
  let selected := leaf win c fit space within s
  exact ⟨fun live => let got := (selected live.page).eval live.base; (got.1,⟨got.2,live.page⟩),
    (selected (blank room)).prior,fun live start allowed =>
      let valid := (selected live.page).correct live.base start.1 allowed
      ⟨valid.1,valid.2,start.2⟩⟩

def run (leaf : Select business root room ctx) (k : Nat) {t} (program : Program G pts h k t)
    (win : Window) {tag} {view : View A tag t} {id parent} (c : Cursor root view id parent room)
    (checked : Matches table room k program view id parent) (within : NativeSoftBodyObservedPath.Packed c.pos win.2) (cache : Saved k program) (s : State A T full h) :=
  NativeSoftBodyFusedTraversal.runWith slots leaders business root room table (observing business root room leaf)
    (opening ctx room) k program win c checked within cache s

end UndirectedSSSP.NativeSoftBodyWarmProgram
