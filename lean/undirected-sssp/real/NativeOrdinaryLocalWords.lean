import NativeOrdinaryUnitGeometry
import NativeSubatomBusinessRows

/-! The retained ordinary bank routes every unit-protected local input word without a recursive-size premise. -/
noncomputable section
namespace UndirectedSSSP.NativeOrdinaryLocalWords
open scoped NNReal
open OriginalSSSP (Edges)
open TruncatedPrim (Connected)
open LocalCopies (Arc Copy native legal)
open LocalWords (Lift Protected slice)
open NativeLargeShellBank (Route)
open NativeSubatomProgram (grid rows keep kept)
variable {n m : Nat} (es : Edges n m) (conn : Connected (OriginalLocal.tagged es)) (s : Fin n) (j : Nat)
private theorem retained {x y ids} (w : Lift es (grid es conn s j) (NativeDistortedBank.input es conn s j).macros.get x y ids)
    (all : ∀i∈ids,(keep es conn s j).get i=true) : Route (rows es conn s j) x y ids := by
  have eq : rows es conn s j=(NativeWideBlocks.bank es (grid es conn s j) (NativeDistortedBank.input es conn s j).macros.get).filter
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

theorem routed (two : 2≤n)
    (v : Nat→Fin n) (id : Nat→Fin m) (N : Nat) (used : ∀i<N,LocalArms.Uses es (v i) (id i) (v (i+1)))
    (selected : Protected es v id N 1) : ∃c,c.site=v N ∧ legal (grid es conn s 0) c ∧
      Route (rows es conn s 0) (native (v 0) .inward) c (slice id 0 N) := by
  have room : 4*((1:ℝ≥0):ℝ)*((n-1:Nat):ℝ)≤(n:ℝ)^3 := by simpa using NativeOrdinaryUnitGeometry.scale two
  obtain ⟨c,end_,legal_,run⟩ := NativeOrdinaryUnitGeometry.lift es conn s 1 0 (by norm_num) two room v id N used selected
  refine ⟨c,by simpa using end_,legal_,retained es conn s 0 run ?_⟩
  have claims (k : Nat) (hk : k≤N) : ∀i∈slice id 0 k,(keep es conn s 0).get i=true := by
    induction k with
    | zero => simp [slice]
    | succ k ih =>
      intro i hi
      rcases List.mem_append.mp hi with lh|rh
      · exact ih (by omega) i lh
      · obtain rfl := List.mem_singleton.mp rh
        apply (kept es conn s 0 _).mpr
        exact ⟨NativePlanningDetours.survives es conn s 0 (by norm_num) v id N used selected (by omega : 0+k<N),
          NativeOrdinaryUnitGeometry.radial es conn s (j:=0) 1 (by norm_num) two room
            v id N used selected (by omega : 0+k<N)⟩
  exact claims N le_rfl

theorem numbered (two : 2≤n) (v : Nat→Fin n) (id : Nat→Fin m) (N : Nat)
    (used : ∀i<N,LocalArms.Uses es (v i) (id i) (v (i+1))) (selected : Protected es v id N 1) :
    ∃c : Copy n,c.site=v N ∧ legal (grid es conn s 0) c ∧
      NativeSubatomBusinessRows.Travel (NativeSubatomBusinessRows.wires es conn s 0)
        (NativeSubatomBusinessRows.handle es conn s 0 (native (v 0) .inward))
        (NativeSubatomBusinessRows.handle es conn s 0 c) (slice id 0 N)
        (NativeSubatomBusinessRows.weight es (slice id 0 N)) := by
  obtain ⟨c,hc,valid,path⟩ := routed es conn s two v id N used selected
  exact ⟨c,hc,valid,NativeSubatomBusinessRows.admitted es conn s 0 path⟩

end UndirectedSSSP.NativeOrdinaryLocalWords
