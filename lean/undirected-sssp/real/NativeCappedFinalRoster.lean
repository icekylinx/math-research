import NativeCappedClosure

/-! Exhaust the complete saved list in its original order at a permanent
cap. A final sweep consumes hot residents as well as residual cold
intervals. Retirements in an earlier piece preserve the pending
representatives needed by each later cold piece. -/

noncomputable section
namespace UndirectedSSSP.NativeCappedFinalRoster

open scoped NNReal
open NativeColdIntervals (Range)
open NativeColdOrder (Acc Item Service hot length)
open NativeColdPivot (Directory)
open NativeClockMachine (Frame)
open NativeColdPhysical (State)
open NativeClockGaps (Anchors)
open NativeColdOffers (Handles)
open NativeCappedEffects (Effect Finishes Band None_ Ready)
open NativeSplitBlocks (Index)
open OriginalOutput (Graph)
local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock
variable {A T M V I : Type} {G : Graph V ℝ≥0 I} {pts : Anchors A V}
variable {zone : Range h} (bands : NativeColdBands.Children zone m)

inductive Piece (M : Type) (m : Nat) where
  | cold (i j : Fin (m+1)) (ordered : i.val≤j.val)
  | hot (i : Fin (m+1)) (memo : M)

def raw : Piece M m → Item M h m
  | .cold i j ord => .cold (bands.span i j ord)
  | .hot i mem => .hot i mem

def area : Piece M m → Fin (m+1) → Prop
  | .cold i j _,x => Band i j x
  | .hot i _,x => x=i

def coldArea : Piece M m → Fin (m+1) → Prop
  | .cold i j _,x => Band i j x
  | .hot _ _,_ => False

def total (xs : List (Piece M m)) (i : Fin (m+1)) := ∃p∈xs,area p i
def idle (xs : List (Piece M m)) (i : Fin (m+1)) := ∃p∈xs,coldArea p i

theorem included (p : Piece M m) (i : Fin (m+1)) : coldArea p i → area p i := by
  cases p with
  | cold => exact id
  | hot => exact False.elim

def Isolated (xs : List (Piece M m)) := xs.Pairwise fun p q => ∀i,area p i → ¬area q i
variable (owns : Fin (m+1) → A → Prop)
variable (service : Service A T g h m M)
def HotFinishes (i : Fin (m+1)) (mem : M) (s : State A T g h) :=
  let out := service.visit i mem s
  out.2=none ∧ ∀j x,owns j x → out.1.store.machine.finished x=NativeCappedEffects.bit (j=i) (s.store.machine.finished x)

variable [DecidableEq A] (slots : Handles A h) (leaders : Array (Index h)) (gaps : NativeGapRelease.Children G pts m)
variable (d : Directory h m) (places : NativeCappedBands.Located bands slots leaders d) (f : Frame w)
variable (end_ : NativeColdForce.finalCell f=true) (named : ∀i,owns i (places.names i))
variable (visit : ∀p : NativeColdPivot.Pivot A h m,f.slice.Contains p.key → ∀s,Finishes owns service p s)
include end_ named visit

theorem complete (xs : List (Piece M m)) (disjoint : Isolated xs) (a : Acc A T g h m M)
    (coldReady : Ready places.names (idle xs) a)
    (resident : ∀i mem,Piece.hot i mem∈xs → ∀s,HotFinishes owns service i mem s) :
    Effect owns (idle xs) (total xs) a
      (NativeCappedSweep.sweep (NativeColdForce.step slots leaders gaps d f) d service (xs.map (raw bands)) a) := by
  induction xs generalizing a with
  | nil =>
    have noCold : idle ([] : List (Piece M m))=None_ := funext fun i => propext (by simp [idle,None_])
    have noChild : total ([] : List (Piece M m))=None_ := funext fun i => propext (by simp [total,None_])
    rw [noCold,noChild]
    exact NativeCappedEffects.empty owns a
  | cons p xs ih =>
    let step_ := NativeColdForce.step (T:=T) (g:=g) slots leaders gaps d f
    let mid := match raw bands p with
      | .hot i mem => hot service i mem a
      | .cold r => NativeCappedSweep.scan step_ d service (length r) r a
    have one : Effect owns (coldArea p) (area p) a mid := by
      cases p with
      | cold i j ord =>
        apply NativeCappedClosure.scan bands slots leaders gaps d places f end_ owns named service visit _ i j ord a _ le_rfl
        exact fun x hx => coldReady x ⟨_,List.mem_cons_self,hx⟩
      | hot i mem =>
        obtain ⟨done_,effect⟩ := resident i mem List.mem_cons_self a.state
        refine ⟨fun _ => (NativeCappedEffects.no (id (α:=False)) _).symm,effect,?_⟩
        simp [mid,raw,hot,done_]
    obtain ⟨apart,rest⟩ := List.pairwise_cons.mp disjoint
    have ready : Ready places.names (idle xs) mid := by
      apply NativeCappedEffects.preserved owns places.names named one coldReady
      rintro i ⟨q,mem,covers⟩
      have other := included q i covers
      have outside : ¬area p i := fun h => apart q mem i h other
      exact ⟨⟨q,List.mem_cons_of_mem p mem,covers⟩,fun h => outside (included p i h),outside⟩
    have more := ih rest mid ready (fun i mem hit => resident i mem (List.mem_cons_of_mem p hit))
    have combined := NativeCappedEffects.join owns one more (out:=idle (p::xs)) (done_:=total (p::xs))
      (fun i => by simp [idle]) (fun i => by simp [total])
    cases p <;> exact combined

end UndirectedSSSP.NativeCappedFinalRoster
