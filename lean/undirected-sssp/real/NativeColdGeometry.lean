import NativeColdTerminal
import NativeColdLeaves

/-! A single physical DFS caches the original preorder address and the
extreme real leaf ranks of each occupied cell. The caller supplies the
array of registered leaf names. Equal-width binary joins remember the
shared frame, and an entirely virtual subtree contributes no cell. -/

noncomputable section
namespace UndirectedSSSP.NativeColdGeometry

open OrderedCuts (rank)
open NativeClockMachine (Shape)
open NativeColdTerminal (Route)
abbrev Tree := MarkTree.Tree ℝ

structure Segment where
  first : Nat
  last : Nat

def merge : Option Segment → Option Segment → Option Segment
  | none,b => b
  | a,none => a
  | some a,some b => some ⟨a.first,b.last⟩

def Fits (read : Nat → Option A) (lo hi : Nat) : Option Segment → Prop
  | none => ∀j,lo≤j → j<hi → read j=none
  | some s => lo≤s.first ∧ s.first≤s.last ∧ s.last<hi ∧ (read s.first).isSome ∧ (read s.last).isSome ∧
      ∀j,lo≤j → j<hi → (read j).isSome → s.first≤j ∧ j≤s.last

theorem joined {read : Nat → Option A} {x y z : Nat} (xy : x≤y) (yz : y≤z) {a b}
    (before : Fits read x y a) (after_ : Fits read y z b) : Fits read x z (merge a b) := by
  cases a with
  | none =>
    cases b with
    | none =>
      intro j l h
      by_cases early : j<y
      · exact before j l early
      · exact after_ j (Nat.le_of_not_gt early) h
    | some sb =>
      obtain ⟨l,sorted,r,first,last,cover⟩ := after_
      refine ⟨xy.trans l,sorted,r,first,last,?_⟩
      intro j lo hi named
      by_cases early : j<y
      · rw [before j lo early] at named;contradiction
      · exact cover j (Nat.le_of_not_gt early) hi named
  | some sa =>
    obtain ⟨l,sorted,r,first,last,cover⟩ := before
    cases b with
    | none =>
      refine ⟨l,sorted,r.trans_le yz,first,last,?_⟩
      intro j lo hi named
      by_cases early : j<y
      · exact cover j lo early named
      · rw [after_ j (Nat.le_of_not_gt early) hi] at named;contradiction
    | some sb =>
      obtain ⟨l',sorted',r',first',last',cover'⟩ := after_
      refine ⟨l,sorted.trans ((r.le.trans l').trans sorted'),r',first,last',?_⟩
      intro j lo hi named
      by_cases early : j<y
      · exact ⟨(cover j lo early named).1,(early.le.trans l').trans sorted'⟩
      · exact ⟨(sorted.trans r.le).trans (Nat.le_of_not_gt early),(cover' j (Nat.le_of_not_gt early) hi named).2⟩

inductive View (A : Type*) : Option ℝ → Tree → Type _
  | quiet {p} (t : Tree) : View A p t
  | real {p} (b : Bool) (slot rank : Nat) (name : A) : View A p (.vertex b)
  | clock {p l r} (w : ℝ) (pos : 0<w) (reserve : ℝ) (id : Nat) (band : Segment)
      (left : View A (some w) l) (right : View A (some w) r) : View A p (.join l w r)
  | share {l r} (w : ℝ) (id : Nat) (band : Segment) (left : View A (some w) l) (right : View A (some w) r) :
      View A (some w) (.join l w r)

def View.band : View A p t → Option Segment
  | .quiet _ => none
  | .real _ _ i _ => some ⟨i,i⟩
  | .clock _ _ _ _ s _ _ => some s
  | .share _ _ s _ _ => some s

def View.shape : View A p t → Shape p t
  | .quiet t => .quiet t
  | .real b _ _ _ => .leaf b
  | .clock w pos spare _ _ l r => .clock w pos spare l.shape r.shape
  | .share w _ _ l r => .share w l.shape r.shape

def node {p : Option ℝ} {l r : Tree} (w : ℝ) (pos : 0<w) (reserve : Nat → ℝ) (id : Nat)
    (left : View A (some w) l) (right : View A (some w) r) : View A p (.join l w r) :=
  match merge left.band right.band with
  | none => .quiet _
  | some band => if same : p=some w then same.symm ▸ View.share w id band left right
                 else .clock w pos (reserve id) id band left right

theorem node_band {p : Option ℝ} {l r : Tree} (w : ℝ) (pos : 0<w) (reserve : Nat → ℝ) (id : Nat)
    (left : View A (some w) l) (right : View A (some w) r) :
    (node (p:=p) w pos reserve id left right).band=merge left.band right.band := by
  cases joined : merge left.band right.band with
  | none => simp only [node,joined];rfl
  | some s =>
    by_cases same : p=some w
    · subst p;simp only [node,joined];rfl
    · simp only [node,joined,dite_eq_right same];rfl

structure Built (A : Type*) (p : Option ℝ) (t : Tree) where
  nextNode : Nat
  nextLeaf : Nat
  view : View A p t

def build (reserve : Nat → ℝ) (read : Nat → Option A) (p : Option ℝ) (id i : Nat) :
    (t : Tree) → CompleteNativeGrid.PositiveWidths t → Built A p t
  | .vertex b,_ =>
    ⟨id+1,i+1,match read i with | none => .quiet _ | some a => .real b id i a⟩
  | .join l w r,pos =>
    let left := build reserve read (some w) (id+1) i l pos.2.1
    let right := build reserve read (some w) left.nextNode left.nextLeaf r pos.2.2
    ⟨right.nextNode,right.nextLeaf,node w pos.1 reserve id left.view right.view⟩
termination_by t => sizeOf t
decreasing_by all_goals decreasing_tactic

theorem measured (reserve : Nat → ℝ) (read : Nat → Option A) (p : Option ℝ) (id i : Nat)
    (t : Tree) (pos : CompleteNativeGrid.PositiveWidths t) :
    let out := build reserve read p id i t pos
    out.nextNode=id+NativeClockBlueprint.size t ∧ out.nextLeaf=i+rank.lpack t ∧ Fits read i out.nextLeaf out.view.band := by
  induction t generalizing p id i with
  | vertex b =>
    rw [build]
    refine ⟨rfl,rfl,?_⟩
    cases lookup : read i with
    | none =>
      intro j lo hi
      change j<i+1 at hi
      obtain rfl : j=i := by omega
      exact lookup
    | some a =>
      refine ⟨le_rfl,le_rfl,Nat.lt_succ_self _,by simp [lookup],by simp [lookup],?_⟩
      intro j lo hi _;change j<i+1 at hi;change i≤j ∧ j≤i;omega
  | join l w r il ir =>
    let left := build reserve read (some w) (id+1) i l pos.2.1
    let right := build reserve read (some w) left.nextNode left.nextLeaf r pos.2.2
    obtain ⟨nl,ll,okl⟩ := il (some w) (id+1) i pos.2.1
    obtain ⟨nr,lr,okr⟩ := ir (some w) left.nextNode left.nextLeaf pos.2.2
    change left.nextNode=_ at nl
    change left.nextLeaf=_ at ll
    change right.nextNode=_ at nr
    change right.nextLeaf=_ at lr
    rw [build]
    refine ⟨?_,?_,?_⟩
    · change right.nextNode=id+(1+NativeClockBlueprint.size l+NativeClockBlueprint.size r);omega
    · change right.nextLeaf=i+(rank.lpack l+rank.lpack r);omega
    · change Fits read i right.nextLeaf (node (p:=p) w pos.1 reserve id left.view right.view).band
      rw [node_band];exact joined (y:=left.nextLeaf) (by omega) (by omega) okl okr

def read (names : Vector (Option A) n) (i : Nat) : Option A :=
  if hi : i<n then names[i] else none

theorem physical (t : Tree) (loc : MarkTree.Site t → Option A) (x : MarkTree.Site t) :
    read (NativeColdLeaves.names t loc) (rank x)=loc x := by
  have inRange := (NativeColdLeaves.address t x).isLt
  change rank x<2^(NativeColdLeaves.width t) at inRange
  rw [read,dite_eq_left inRange]
  exact NativeColdLeaves.named t loc x

end UndirectedSSSP.NativeColdGeometry
