import NativePromotedBodyTargets
import NativeMemoryRegistration

/-! Replace the actual sparse-body target of each banked memory handle
by the highest equal-unit physical host. The original anchor and the
selected side survive lane expansion. A single physical host therefore
issues at most two different packet ticks across all sparse body views. -/
noncomputable section
set_option quotPrecheck false
namespace UndirectedSSSP.NativePromotedMemoryPlan
open NativeCappedForest (ClockTree)
open NativePhysicalExtremes (Position extreme)
open NativeScopedPlacements (anchor)
open NativePlateauHosts (promote)
open NativeMemoryTargets (Target)
open AffordablePlacement (Container front rear span)
open MarkTree (Site)
variable {t : ClockTree}

def side : {t : ClockTree}→Position t→Option Bool
  | _,.original _ => none
  | _,.first _ => some true
  | _,.last _ => some false
  | _,.left p | _,.right p => side p

private theorem inside (p : Position t) : p.container.Holds (anchor p) := by
  induction p with
  | original | first | last => trivial
  | left _ ih | right _ ih => exact ih

def placed (p : Position t) : Position t :=
  match side p with
  | none => p
  | some first => extreme first (promote p.container) (anchor p) (NativePlateauHosts.holds _ _ (inside p))

theorem kept (p : Position t) : anchor (placed p)=anchor p := by
  unfold placed
  split
  · rfl
  · exact NativeScopedPlacements.moved_anchor ..

/-- The fallback dependent-position implementation records every height
comparison on the ascent. A pointer-table implementation can instead
read the promoted integer node from the shared plateau table. -/
def measured : {t : ClockTree}→(c : Container t)→Container t×Nat
  | _,.here => (.here,0)
  | .join _ w _,.left c =>
    if w=c.height then (.here,1) else
      let prior := measured c
      (.left prior.1,prior.2+1)
  | .join _ w _,.right c =>
    if w=c.height then (.here,1) else
      let prior := measured c
      (.right prior.1,prior.2+1)

theorem measured_host (c : Container t) : (measured c).1=promote c := by
  induction c with
  | here => rfl
  | left c ih | right c ih =>
    simp only [measured,promote]
    split <;> simp_all

def target {x : Site t} (base : Target x) : Target x :=
  match yes : side base.position with
  | none => base
  | some first =>
    let found := measured base.position.container
    have covers : found.1.Holds (anchor base.position) := by
      rw [show found.1=promote base.position.container from measured_host _]
      exact NativePlateauHosts.holds _ _ (inside _)
    ⟨extreme first found.1 (anchor base.position) covers,
      (NativeScopedPlacements.moved_anchor ..).trans base.source,base.comparisons+found.2⟩

theorem extreme_congr (first : Bool) {c d : Container t} {x y : Site t} (atC : c.Holds x) (atD : d.Holds y)
    (cell : c=d) (site : x=y) : extreme first c x atC=extreme first d y atD := by
  subst d
  subst y
  rfl

theorem target_position {x : Site t} (base : Target x) : (target base).position=placed base.position := by
  unfold target placed
  split <;> rename_i h
  · rw [h]
  · rw [h]
    simp only
    exact extreme_congr _ _ _ (measured_host _) rfl


def laneNode (ν : ℝ) : {t : ClockTree}→Container t→Container (NativeLaneAnchors.tree ν t)
  | _,.here => .here
  | .join _ w _,.left c => .left (laneNode (min ν w) c)
  | .join _ w _,.right c => .right (laneNode (min ν w) c)

private theorem exposed (c : Container t) (x : Site t) (on : c.Holds x) (first : Bool) (k : Fin 16) (ν : ℝ) :
    (NativeLaneAnchors.lift ν (extreme first c x on) k).tick=
      if first then front (laneNode ν c) else rear (laneNode ν c) := by
  induction c generalizing ν with
  | here => cases first <;> rfl
  | @left l w r c ih =>
    cases x with
    | right => exact False.elim on
    | left x =>
      change (NativeLaneAnchors.lift (min ν w) (extreme first c x on) k).tick+1=_
      rw [ih x on]
      cases first <;> rfl
  | @right l w r c ih =>
    cases x with
    | left => exact False.elim on
    | right x =>
      change (NativeLaneAnchors.lift (min ν w) (extreme first c x on) k).tick+span (NativeLaneAnchors.tree (min ν w) l)+2=_
      rw [ih x on]
      cases first <;> rfl

theorem tick (p : Position t) (first : Bool) (yes : side p=some first) (ν : ℝ) (k : Fin 16) :
    (NativeLaneAnchors.lift ν (placed p) k).tick=
      if first then front (laneNode ν (promote p.container)) else rear (laneNode ν (promote p.container)) := by
  unfold placed
  rw [yes]
  exact exposed ..

/-- This finite count is independent of the number of sparse views,
the number of copies of a role, and the length of the suppressed chain. -/
theorem multiplicity [DecidableEq (Container t)] (ν : ℝ) (c : Container t) (xs : List (Position t×Fin 16)) :
    let rows := xs.filter (fun e => (side e.1).isSome && decide (promote e.1.container=c))
    ((rows.map (fun e => (NativeLaneAnchors.lift ν (placed e.1) e.2).tick)).toFinset).card≤2 := by
  intro rows
  let keys : Finset Nat := {front (laneNode ν c),rear (laneNode ν c)}
  have sub : (rows.map (fun e => (NativeLaneAnchors.lift ν (placed e.1) e.2).tick)).toFinset⊆keys := by
    intro x present
    obtain ⟨⟨p,k⟩,atP,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp present)
    obtain ⟨_,both⟩ := List.mem_filter.mp atP
    obtain ⟨has,eq⟩ := Bool.and_eq_true_iff.mp both
    obtain ⟨first,yes⟩ := Option.isSome_iff_exists.mp has
    have same : promote p.container=c := of_decide_eq_true eq
    rw [tick p first yes ν k,same]
    cases first <;> simp [keys]
  exact (Finset.card_le_card sub).trans (Finset.card_le_two ..)

open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (Parameters)
open NativeMemoryJobs (Handle Forest)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s}
  (q : mask.Quotient) (p : Parameters) (D : Forest q.addresses.size) (δ η ν : ℝ)

def targets (a : Handle q D) := target (NativeMemoryJobs.targets q p D δ η a)

def requests := NativeLaneForest.request ν (NativeMemoryJobs.start q p D δ) (targets q p D δ η)

theorem issued (a : Handle q D) (first : Bool) (moved : side (NativeMemoryJobs.targets q p D δ η a).position=some first) :
    let c := promote (NativeMemoryJobs.targets q p D δ η a).position.container
    (requests q p D δ η ν a).position.tick=if first then front (laneNode ν c) else rear (laneNode ν c) :=
  by
    change (NativeLaneAnchors.lift ν (target _).position _).tick=_
    rw [target_position]
    exact tick _ first moved ν (NativeLaneAnchors.code a)

theorem coordinate (a : Handle q D) :
    NativeLaneForest.coordinate (requests q p D δ η ν a)=
      ((NativeMemoryJobs.start q p D δ a).tree,16*OrderedCuts.rank (NativeMemoryJobs.start q p D δ a).site+
        (NativeLaneAnchors.code a).val) :=
  NativeLaneForest.request_key ..

end UndirectedSSSP.NativePromotedMemoryPlan
