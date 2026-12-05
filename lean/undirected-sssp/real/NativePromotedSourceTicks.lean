import NativePlateauFrameHosts
import NativePromotedMemoryJobs

/-! Every actual moved positive target has an old preplacement owner.
Across the entire source-ordered job roster, a fixed promoted old owner
emits at most two distinct physical packet ticks, including all body
views, both copies and all sixteen memory lanes. -/
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1200000
namespace UndirectedSSSP.NativePromotedSourceTicks
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (Parameters)
open NativeMemoryJobs (Forest Handle)
open NativePromotedMemoryPlan (side laneNode)
open NativePlateauHosts (promote)
open NativePlateauFrameHosts (lift)
open AffordablePlacement (Container front rear)
open NativeCappedForest (ClockTree)
variable {n m : Nat} {s : Fin n} {es : InputEdges n m ℝ≥0} {mask : SourceMask es s}
    (q : mask.Quotient) (p : Parameters) (D : Forest q.addresses.size) (δ η ν : ℝ)
local notation "H" => Handle q D
local notation "req" => NativePromotedMemoryJobs.request q p D δ η ν
local notation "base" => NativeMemoryJobs.targets q p D δ η
local notation "home" => NativeMemoryJobs.start q p D δ
local notation "frame" => NativeMemoryJobs.first q p D δ
local notation "roster" => NativeMemoryJobs.orderedRoster q p D

def Owns (i : Nat) (c : Container (D.trees i)) (a : H) : Prop :=
  (side (base a).position).isSome=true ∧
    ∃same : (home a).tree=i,same ▸ promote (base a).position.container=lift (frame i) c

theorem origin (a : H) (positive : 0<(base a).position.container.height)
    (moved : (side (base a).position).isSome=true) :
    ∃c : Container (D.trees (home a).tree),c.height=(base a).position.container.height ∧
      Owns q p D δ η (home a).tree c a := by
  obtain ⟨b,same,rose⟩ := NativePlateauFrameHosts.actual q p D δ η a positive
  exact ⟨promote b,(NativePlateauHosts.retained b).trans same.symm,moved,rfl,rose⟩

private theorem atHost {family : Nat→ClockTree} {i j : Nat} (same : i=j)
    (c : Container (family i)) (d : Container (family j)) (eq : same ▸ c=d) (mode : Bool) (ν : ℝ) :
    (if mode then front (laneNode ν c) else rear (laneNode ν c))=
      (if mode then front (laneNode ν d) else rear (laneNode ν d)) := by
  cases same;cases eq;rfl

theorem tick (i : Nat) (c : Container (D.trees i)) (a : H) (owner : Owns q p D δ η i c a) :
    (req a).position.tick=front (laneNode ν (lift (frame i) c)) ∨
      (req a).position.tick=rear (laneNode ν (lift (frame i) c)) := by
  obtain ⟨moved,same,host⟩ := owner
  obtain ⟨dir,yes⟩ := Option.isSome_iff_exists.mp moved
  have found := NativePromotedMemoryPlan.issued q p D δ η ν a dir yes
  have transported := atHost (family:=NativeMemoryJobs.oldTrees q p D δ) same _ _ host dir ν
  exact (Bool.dichotomy dir).elim
    (fun right => .inr (by simpa only [right,Bool.false_eq_true,ite_false] using found.trans transported))
    (fun left => .inl (by simpa only [left,ite_true] using found.trans transported))

def ticks (i : Nat) (c : Container (D.trees i)) : Finset Nat := by
  classical
  exact (((roster).filter (fun a => decide (Owns q p D δ η i c a))).map
    (fun a => (req a).position.tick)).toFinset

theorem multiplicity (i : Nat) (c : Container (D.trees i)) :
    (ticks q p D δ η ν i c).card≤2 := by
  classical
  let k := laneNode ν (lift (frame i) c)
  have incl : ticks q p D δ η ν i c⊆({front k,rear k} : Finset Nat) := by
    intro x mem
    obtain ⟨a,listed,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp mem)
    have owned := of_decide_eq_true (List.mem_filter.mp listed).2
    rcases tick q p D δ η ν i c a owned with fr|re
    · simp [k,fr]
    · simp [k,re]
  exact (Finset.card_le_card incl).trans (Finset.card_le_two ..)

end UndirectedSSSP.NativePromotedSourceTicks
