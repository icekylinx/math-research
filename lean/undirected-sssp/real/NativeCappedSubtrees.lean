import NativeCappedSentinels

/-! Packed child instructions retain the precise original subtree that
was traversed to emit them, including its preorder and leaf coordinates,
packet readiness, occurrence of all its private sentinels and the strict
decrease in compilation depth. -/

noncomputable section
namespace UndirectedSSSP.NativeCappedSubtrees

open scoped NNReal
open NativeColdGeometry (View Tree)
open NativeColdFrontier (Head Child emit children)
open NativeClockGaps (Anchors Leg)
open NativeColdBuild (Packet)
open NativeColdTerminal (Route)
open NativeColdRegistration (Valid)
open NativePacketReady (Ready)
open NativeCappedSentinels (Tagged)
open NativeClockBlueprint (size)
open OriginalOutput (Graph)
open OrderedCuts (rank)
variable {A V I : Type} {G : Graph V ℝ≥0 I} {pts : Anchors A V}
variable (read : Nat → Option A) (fallback : A) (spare : Nat → ℝ≥0) (paths : ∀a b,Leg G pts a b)
variable (table : Array (Option (Packet G pts))) (reserve : Nat → ℝ)

structure Origin {w : ℝ} {home t : Tree} (v : View A p t) (id : Nat) (child : Child A w home) : Prop where
  data : ∃u j, Valid read reserve u j (child.head.view (p:=some w)) ∧
    Ready read fallback spare paths table (child.head.view (p:=some w)) ∧ id≤u ∧ u+size child.tree≤id+size t
  labels : ∀k,Tagged k (child.head.view (p:=some w)) → Tagged k v
  small : size child.tree≤size t

theorem frontier {w : ℝ} (v : View A (some w) t) (route : Route w home t) {id lo : Nat}
    (valid : Valid read reserve id lo v) (ready : Ready read fallback spare paths table v)
    (child : Child A w home) (mem : child∈emit v route []) : Origin read fallback spare paths table reserve v id child := by
  induction t generalizing id lo with
  | vertex b =>
    cases v with
    | quiet => simp [emit] at mem
    | real b j i a =>
      rw [emit] at mem
      obtain rfl := List.mem_singleton.mp mem
      exact ⟨⟨id,lo,valid,ready,le_rfl,le_rfl⟩,fun _ x => x,le_rfl⟩
  | join l v_ r il ir =>
    cases v with
    | quiet => simp [emit] at mem
    | clock u pos rad k band left right =>
      rw [emit] at mem
      obtain rfl := List.mem_singleton.mp mem
      exact ⟨⟨id,lo,valid,ready,le_rfl,le_rfl⟩,fun _ x => x,le_rfl⟩
    | share w j band left right =>
      rw [emit,←List.nil_append (emit right (.right route) []),NativeColdFrontier.suffix] at mem
      rcases List.mem_append.mp mem with first|last
      · have old := il left (.left route) valid.2.2.1 ready.1 first
        obtain ⟨u,i,good,ok,lb,ub⟩ := old.data
        refine ⟨⟨u,i,good,ok,by omega,by simp only [size];omega⟩,fun k hk => .inl (old.labels k hk),?_⟩
        have s := old.small; simp only [size];omega
      · have old := ir right (.right route) valid.2.2.2 ready.2 last
        obtain ⟨u,i,good,ok,lb,ub⟩ := old.data
        refine ⟨⟨u,i,good,ok,by omega,by simp only [size];omega⟩,fun k hk => .inr (old.labels k hk),?_⟩
        have s := old.small; simp only [size];omega

theorem direct {w : ℝ} {l r : Tree} (pos : 0<w) (rad : ℝ) (node : Nat) (band : NativeColdGeometry.Segment)
    (left : View A (some w) l) (right : View A (some w) r) {id lo : Nat} {parent : Option ℝ}
    (valid : Valid read reserve id lo (.clock (p:=parent) w pos rad node band left right))
    (ready : Ready read fallback spare paths table (.clock (p:=parent) w pos rad node band left right))
    (child : Child A w (.join l w r)) (actual : child∈children left right) :
    Origin read fallback spare paths table reserve (.clock (p:=parent) w pos rad node band left right) id child ∧
      size child.tree<size (.join l w r) := by
  let top := Route.here (w:=w) (.join l w r)
  change child∈emit left (.left top) (emit right (.right top) []) at actual
  rw [←List.nil_append (emit right (.right top) []),NativeColdFrontier.suffix] at actual
  rcases List.mem_append.mp actual with first|last
  · have sub := frontier read fallback spare paths table reserve left (.left top) valid.2.2.2.2.1 ready.1 child first
    obtain ⟨u,i,good,ok,lb,ub⟩ := sub.data
    have small := sub.small
    have lt : size child.tree<size (.join l w r) := by simp only [size];omega
    exact ⟨⟨⟨u,i,good,ok,by omega,by simp only [size];omega⟩,fun k hk => .inr (.inl (sub.labels k hk)),lt.le⟩,lt⟩
  · have sub := frontier read fallback spare paths table reserve right (.right top) valid.2.2.2.2.2 ready.2.1 child last
    obtain ⟨u,i,good,ok,lb,ub⟩ := sub.data
    have small := sub.small
    have lt : size child.tree<size (.join l w r) := by simp only [size];omega
    exact ⟨⟨⟨u,i,good,ok,by omega,by simp only [size];omega⟩,fun k hk => .inr (.inr (sub.labels k hk)),lt.le⟩,lt⟩

end UndirectedSSSP.NativeCappedSubtrees
