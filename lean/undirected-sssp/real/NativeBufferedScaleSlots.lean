import NativeBufferedHostOwners
import NativeGraftSourceHierarchy
import NativePreplacementClocks

/-! The original catalogue numbers every native node, including the
nodes hidden by pocket substitution. Overlay the normalized physical
source on that numbering. Reordered binary joins use their retained
catalogue slot to read the very same normalized exterior unit. -/
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1600000
namespace UndirectedSSSP.NativeBufferedScaleSlots
open scoped NNReal
open NativeMergeHierarchy (Tree Link)
open NativeLevelGroups (size)
open NativeScaleDivergence (Aligned)
open NativeGraftPositiveScale (view)
open ExecutableFrontend (InputEdges SourceMask)
open NativeShadowSeeds (seed back)
open NativeVariableCenters (Prepared)
open NativeAtomBank (Bank)
open NativeRecordLegs (Outer)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s} {q : mask.Quotient}
  {limit : Nat} {p : Prepared q (seed q limit) (back q limit)} {idx : NativeAtomCapIndex.Compiled q limit}
  {ε : ℝ≥0} (b : Bank q limit p idx ε)
local notation "source" => NativeGraftCombinedForest.tree b
local notation "width" => NativeBufferedWidths.width idx ε
local notation "K" => NativeGraftCombinedNames.Count q
local notation "roots" => NativeCatalogBoundaries.trees (NativeShadowMerge.records q limit)
abbrev Row := Option (Nat×ℝ)

def emit : Outer q → Tree K (NativeGraftPositiveScale.Edge K) ℝ→List Row→List Row
  | .join l e r,.join L a R,tail =>
    if e.height=0 then List.replicate (size (.join l e r)) none ++tail
    else some (e.height,a.height)::emit l L (emit r R tail)
  | t,_,tail => List.replicate (size t) none ++tail

theorem volume (t : Outer q) (clock : Tree K (NativeGraftPositiveScale.Edge K) ℝ) (tail : List Row) :
    (emit t clock tail).length=size t+tail.length := by
  induction t generalizing clock tail with
  | leaf => cases clock <;> simp only [emit,List.length_append,List.length_replicate]
  | join l e r il ir =>
    cases clock with
    | leaf => simp only [emit,List.length_append,List.length_replicate]
    | join L a R =>
      rw [emit]
      split
      · simp only [List.length_append,List.length_replicate]
      · simp only [List.length_cons,il,ir,size];omega

def law (w : Nat→ℝ) (row : Row) : Prop :=
  ∀i u,row=some (i,u) → u≤w i ∧ w i<2*u

private theorem empty (w : Nat→ℝ) : law w none := by intro _ _ h;cases h

theorem prices (t : Outer q) (clock : Tree K (NativeGraftPositiveScale.Edge K) ℝ)
    (aligned : Aligned (view (source t)) clock) (tail : List Row) (past : ∀x∈tail,law width x) :
    ∀x∈emit t clock tail,law width x := by
  have pad (t : Outer q) (xs : List Row) (ok : ∀x∈xs,law width x) :
      ∀x∈List.replicate (size t) none ++xs,law width x := by
    intro x atX
    rcases List.mem_append.mp atX with gone|old
    · have eq : x=none := (List.mem_replicate.mp gone).2
      rw [eq];exact empty _
    · exact ok x old
  induction t generalizing clock tail with
  | leaf x => cases clock <;> exact pad _ tail past
  | join l e r il ir =>
    cases clock with
    | leaf x => exact pad _ tail past
    | join L a R =>
      rw [emit]
      split
      · exact pad _ tail past
      next outer =>
        rw [NativeGraftCombinedForest.tree,ite_eq_right outer,view] at aligned
        split at aligned
        next positive =>
          cases aligned with
          | join _ value lo hi left right =>
            intro row listed
            rcases List.mem_cons.mp listed with rfl|later
            · intro i u eq
              obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj eq)
              exact ⟨lo,hi⟩
            · exact il _ left _ (ir _ right _ past) row later
        next zero => cases aligned

def sourceClock (C : Nat) (cp : 0<C) (t : Outer q) :=
  NativeScaleClocks.clocks (NativeScaleMass.native C cp (view (source t)))

def slots (C : Nat) (cp : 0<C) : Array Row :=
  ((roots).foldr (fun t tail => emit t (sourceClock b C cp t) tail) []).toArray

private theorem folded {A : Type*} (xs : List A) (run : A→List Row→List Row) (P : Row→Prop)
    (safe : ∀a∈xs,∀tail,(∀row∈tail,P row) → ∀row∈run a tail,P row) :
    ∀row∈xs.foldr run [],P row := by
  induction xs with
  | nil => simp
  | cons a xs ih => exact safe a List.mem_cons_self _ (ih (fun x mem => safe x (List.mem_cons_of_mem _ mem)))

theorem stored (eps : 0<ε) (C : Nat) (cp : 0<C) (i : Nat) (h : Nat) (u : ℝ)
    (read : (slots b C cp)[i]?.join=some (h,u)) : u≤width h ∧ width h<2*u := by
  have each (t : Outer q) (listed : t∈roots) : (source t).Ordered := by
    have seen : source t∈NativeGraftCombinedRoster.complete (NativeGraftCombinedForest.forest b) :=
      List.mem_append_left _ (List.mem_map_of_mem listed)
    have slot := (NativeGraftCombinedRoster.stored b eps _ _).mpr ⟨seen,rfl⟩
    exact NativeGraftSourceHierarchy.actual b eps slot
  have all := folded roots (fun t tail => emit t (sourceClock b C cp t) tail) (law width)
    (fun t member tail good => prices b t _ (NativeScaleDivergence.raw C cp _
      (NativeGraftPositiveScale.ordered _ (each t member))) tail good)
  obtain ⟨row,atRow,found⟩ := Option.bind_eq_some_iff.mp (show ((slots b C cp)[i]?).bind id=some (h,u) from read)
  apply all row _ h u found
  have hit := List.mem_iff_getElem?.mpr ⟨i,by simpa only [slots,List.getElem?_toArray] using atRow⟩
  exact hit

def unit (cache : Array Row) (w : Nat→ℝ) (h owner : Nat) : ℝ :=
  match cache[owner]?.join with
  | some (label,u) => if label=h then u else w h
  | none => w h

theorem lookup (eps : 0<ε) (C : Nat) (cp : 0<C) (h owner : Nat) (positive : 0<width h) :
    let u := unit (slots b C cp) width h owner
    u≤width h ∧ width h<2*u := by
  dsimp only
  unfold unit
  cases read : (slots b C cp)[owner]?.join with
  | none => exact ⟨le_rfl,by linarith⟩
  | some entry =>
    obtain ⟨h',u⟩ := entry
    by_cases same : h'=h
    · subst h'
      simpa only [ite_true] using stored b eps C cp owner h u read
    · simpa only [ite_eq_right same] using (show width h≤width h ∧ width h<2*width h from ⟨le_rfl,by linarith⟩)

end UndirectedSSSP.NativeBufferedScaleSlots
