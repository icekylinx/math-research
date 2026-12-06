import NativeLargeSubatomGraph
import NativeBareRanks
import NativeSubatomRadialGuard

/-! The ordinary local compilation pass shared by rooted atoms and recursive
subatoms. Base instances materialize the actual ordered merge forest. Larger
instances retain only shell arcs that pass the cached physical detour test.
Every protected numbered word has a lift in the retained array. -/
noncomputable section
namespace UndirectedSSSP.NativeSubatomProgram
open scoped NNReal
open OriginalSSSP (Edges)
open TruncatedPrim (Connected)
open LocalCopies (Arc Copy native legal)
open LocalWords (Lift Protected slice)
open NativeLargeShellBank (Route)
open NativeMergeHierarchy (Link State)
open Accounting (bits)
variable {n m : Nat} (es : Edges n m) (conn : Connected (OriginalLocal.tagged es)) (s : Fin n) (j : Nat)

def baseEvents : List (NativeMergeObserver.Event n Nat ℝ Unit) := (NativeLocalBase.order es).1.map .link

def base := NativeMergeObserver.run (NativeMergeHierarchy.initial n) (baseEvents es)

@[simp] theorem links : NativeMergeObserver.links (baseEvents es)=(NativeLocalBase.order es).1 := by
  simp [baseEvents,NativeMergeObserver.links,List.filterMap_map]

theorem base_cut (allow : ℝ→Prop) (down : ∀{x y},x≤y → allow y → allow x) (x y : Fin n) :
    NativeMergeHierarchy.Class (base es).state allow x y ↔
      Bottleneck.Path (fun u v => ∃ i,LocalArms.Uses es u i v ∧ allow ((es.get i).weight:ℝ)) x y := by
  have h := NativeMergeObserver.history (NativeMergeHierarchy.initial n) [] (NativeMergeHierarchy.initial_history n)
    (baseEvents es) (by simpa using NativeLocalBase.ordered es) (by simp)
  have c := h.exact allow down x y
  rw [links,List.append_nil] at c
  apply c.trans (Iff.trans _ (NativeLocalBase.threshold es allow down))
  constructor
  · exact Bottleneck.Path.mono (fun ⟨e,mem,ok,dirs⟩ => ⟨e,List.mem_reverse.mp mem,ok,dirs⟩)
  · exact Bottleneck.Path.mono (fun ⟨e,mem,ok,dirs⟩ => ⟨e,List.mem_reverse.mpr mem,ok,dirs⟩)

abbrev q := NativeDistortedBank.input es conn s j
abbrev grid := NativeDistortedBank.grid es conn s j

def keep := (NativePlanningDetours.original es conn s j).zipWith (· && ·)
  (NativeSubatomRadialGuard.mask (q es conn s j))

theorem kept (i : Fin m) : (keep es conn s j).get i=true ↔
    (NativePlanningDetours.original es conn s j).get i=true ∧
    (NativeSubatomRadialGuard.mask (q es conn s j)).get i=true := by
  rw [show (keep es conn s j).get i=_ from Vector.getElem_zipWith i.isLt]
  exact Bool.and_eq_true_iff

def rows : List (Arc n m) :=
  let allowed := (keep es conn s j).get
  (NativeDistortedBank.rows es conn s j).filter (fun a => a.id.elim true allowed)

theorem row_count : (rows es conn s j).length≤8*m+4*n :=
  (List.length_filter_le ..).trans (NativeDistortedBank.size ..)

private theorem retained {x y ids} (w : Lift es (grid es conn s j) (q es conn s j).macros.get x y ids)
    (all : ∀i∈ids,(keep es conn s j).get i=true) : Route (rows es conn s j) x y ids := by
  have eq : rows es conn s j=(NativeWideBlocks.bank es (grid es conn s j) (q es conn s j).macros.get).filter
      (fun a => a.id.elim true (keep es conn s j).get) := by unfold rows NativeDistortedBank.rows; rw [NativeLocalStateBank.bank_exact]; rfl
  induction w with
  | nil => exact .nil
  | @row x y i ids _ mem ih =>
    have here : (⟨x,some i,y⟩ : Arc n m)∈rows es conn s j := by
      rw [eq]; exact List.mem_filter.mpr ⟨List.mem_append_left _ mem,all i (by simp)⟩
    exact Route.snoc (ih fun a h => all a (List.mem_append_left _ h)) here
  | @turn x y ids _ mem ih =>
    have here : (⟨x,none,y⟩ : Arc n m)∈rows es conn s j := by
      rw [eq]; exact List.mem_filter.mpr ⟨List.mem_append_right _ mem,rfl⟩
    simpa only [Option.toList_none,List.append_nil] using Route.snoc (ih all) here

theorem numbered (C : ℝ≥0) (covers : (C:ℝ)≤2^j) (rec : NativeLocalModes.mode n j=.recursive)
    (v : Nat→Fin n) (id : Nat→Fin m) (N : Nat) (used : ∀i<N,LocalArms.Uses es (v i) (id i) (v (i+1)))
    (selected : Protected es v id N C) : ∃c,c.site=v N ∧ legal (grid es conn s j) c ∧
      Route (rows es conn s j) (native (v 0) .inward) c (slice id 0 N) := by
  obtain ⟨c,end_,legal_,run⟩ := NativeDistortedBank.numbered es conn s C j covers ((NativeLocalModes.large n j).mp rec).1 v id N used selected
  refine ⟨c,by simpa using end_,legal_,retained es conn s j run ?_⟩
  have claims (k : Nat) (hk : k≤N) : ∀i∈slice id 0 k,(keep es conn s j).get i=true := by
    induction k with
    | zero => simp [slice]
    | succ k ih =>
      intro i hi
      rcases List.mem_append.mp hi with lh|rh
      · exact ih (by omega) i lh
      · obtain rfl := List.mem_singleton.mp rh
        apply (kept es conn s j _).mpr
        exact ⟨NativePlanningDetours.survives es conn s j covers v id N used selected (by omega : 0+k<N),
          NativeSubatomRadialGuard.survives es conn s j C covers ((NativeLocalModes.large n j).mp rec).1
            v id N used selected (by omega : 0+k<N)⟩
  exact claims N le_rfl

inductive Stage (n m : Nat) where
  | base (forest : State n Nat ℝ)
  | ordinary (mesh : LocalCopies.Mesh n) (macros : Vector Bool m) (arcs : List (Arc n m))

def compile : Stage n m := if NativeLocalModes.mode n j=.recursive then .ordinary (grid es conn s j) (q es conn s j).macros (rows es conn s j) else .base (base es).state

end UndirectedSSSP.NativeSubatomProgram
