import NativeLargeNoPeak
import NativeLocalStateBank

/-! The large local shell constructor uses the measured auxiliary labels
and the twice-pruned original ordinals. Only qualifying radial rows
enter near components. Every protected word has a route in the filtered
finite row bank, starting at its native inward copy with all IDs intact. -/
noncomputable section
namespace UndirectedSSSP.NativeLargeShellBank
open scoped NNReal
open OriginalSSSP (Edges)
open TruncatedPrim (Connected)
open NativeLargePivots (Stage)
open NativeAuxiliaryCoordinates (values)
open LocalArms (Uses Price)
open LocalWords (Emits Protected slice)
open LocalCopies (Arc Copy native legal)
variable {n m j : Nat} {es : Edges n m} {conn : Connected (OriginalLocal.tagged es)} {s : Fin n}
variable (p : Stage es conn s j) (pos : ∀i,0<(es.get i).weight)
variable (out : NativeSmallBranchInput.Result (NativeAuxiliaryForest.input p pos))

def input : NativeNearComponents.Input n m :=
  let labels := values p pos out
  let kept := NativeLargeSecondTest.allowed p pos out
  let classified := NativeLargePrices.radial p pos
  let macros := Vector.ofFn (fun i => !(classified.get i && kept.get i))
  ⟨es,labels,macros,j+6⟩

theorem radial (i : Fin m) : (input p pos out).macros.get i=false ↔
    (NativeLargePrices.radial p pos).get i=true ∧ (NativeLargeSecondTest.allowed p pos out).get i=true := by
  rw [show (input p pos out).macros.get i=_ from Vector.getElem_ofFn _]
  simp only [Bool.not_eq_false',Bool.and_eq_true]

abbrev grid := NativeLocalStateBank.mesh (input p pos out) (by change 0<j+6; omega)

def keep := let flags := NativeLargeSecondTest.allowed p pos out
  fun (a : Arc n m) => a.id.elim true flags.get

def rows : List (Arc n m) :=
  let bank := NativeLocalStateBank.bank (input p pos out) (by change 0<j+6; omega)
  let allowed := keep p pos out
  bank.filter allowed

theorem source_rows : rows p pos out=
    (NativeWideBlocks.bank es (grid p pos out) (input p pos out).macros.get).filter (keep p pos out) := by
  unfold rows; rw [NativeLocalStateBank.bank_exact]; rfl

theorem size : (rows p pos out).length≤8*m+4*n :=
  List.length_filter_le .. |>.trans (NativeLocalStateBank.size ..)

theorem shell_work : NativeLocalStateBank.shellWork (input p pos out)≤8*m+10*n+4*n*(j+6) :=
  NativeLocalStateBank.shell_work _

variable (v : Nat → Fin n) (id : Nat → Fin m) {N : Nat}
variable (used : ∀i<N,Uses es (v i) (id i) (v (i+1)))
variable {C : ℝ} (covered : C≤2^j) (selected : Protected es v id N C)

include used covered selected in
theorem emits : Emits es (grid p pos out) (input p pos out).macros.get v id 0 N := by
  apply LocalWords.emit_segments v id N used
  intro a k within normal
  let vs := fun r => v (a+r)
  let ids := fun r => id (a+r)
  have seg (r : Nat) (hr : r<k) : Uses es (vs r) (ids r) (vs (r+1)) ∧ (input p pos out).macros.get (ids r)=false :=
    ⟨used (a+r) (by omega),normal (a+r) (by omega) (by omega)⟩
  have opt : Protected es vs ids k C := by
    intro x z hk c path
    have sub := selected (a+x) z (by omega) c (by simpa only [vs,Nat.add_assoc] using path)
    change RadialPaths.total (fun r => (fun i => Price es (id i)) (a+r)) x z≤_
    rw [LocalWords.shifted_total (fun i => Price es (id i)) a x z]
    exact sub
  have peak := NativeLargeNoPeak.peaks p pos out vs ids (fun r h => (seg r h).1)
    (fun r h => ((radial p pos out (ids r)).mp (seg r h).2).1) covered opt
  have scale := NativeLocalStateBank.scale (input p pos out) (by change 0<j+6; omega)
  have np : MultiGrid.NoPeak ((grid p pos out).radius ∘ vs) (grid p pos out).factor k := by
    rw [show (grid p pos out).factor=(2:ℝ)^(j+6) from scale]
    exact peak
  obtain ⟨z,finish,live,walk⟩ := LocalWords.radial_lift (NativeLocalStateBank.names (input p pos out) _) vs ids k seg np
  change LocalWords.Lift es (grid p pos out) (input p pos out).macros.get (native (vs 0) .inward) z (slice ids 0 k) at walk
  exact ⟨z,by simpa [vs] using finish,live,by simpa [vs,ids,LocalWords.slice_shift] using walk⟩

/-- The row membership of each individual step refers to the materialized
bank. Numberless administrative transitions append the empty list. -/
inductive Route (bank : List (Arc n m)) (start : Copy n) : Copy n → List (Fin m) → Prop where
  | nil : Route bank start start []
  | snoc {a : Arc n m} {ids : List (Fin m)} : Route bank start a.tail ids → a∈bank →
      Route bank start a.head (ids++a.id.toList)

private theorem retained {x y ids}
    (walk : LocalWords.Lift es (grid p pos out) (input p pos out).macros.get x y ids) :
    (∀i∈ids,(NativeLargeSecondTest.allowed p pos out).get i=true) → Route (rows p pos out) x y ids := by
  induction walk with
  | nil => exact fun _ => .nil
  | @row x y i ids _ member ih =>
    intro all
    have step : (⟨x,some i,y⟩ : Arc n m)∈rows p pos out := by
      rw [source_rows]
      exact List.mem_filter.mpr ⟨List.mem_append_left _ member,all i (by simp)⟩
    exact Route.snoc (ih fun t h => all t (List.mem_append_left _ h)) step
  | @turn x y ids _ member ih =>
    intro all
    have step : (⟨x,none,y⟩ : Arc n m)∈rows p pos out := by
      rw [source_rows]
      exact List.mem_filter.mpr ⟨List.mem_append_right _ member,rfl⟩
    simpa only [Option.toList_none,List.append_nil] using Route.snoc (ih all) step

include used covered selected in
theorem numbered : ∃c,c.site=v N ∧ legal (grid p pos out) c ∧
    Route (rows p pos out) (native (v 0) .inward) c (slice id 0 N) := by
  obtain ⟨c,finish,live,walk⟩ := emits p pos out v id used covered selected
  refine ⟨c,by simpa using finish,live,retained p pos out walk ?_⟩
  have kept {k : Nat} (bound : k≤N) : ∀t∈slice id 0 k,(NativeLargeSecondTest.allowed p pos out).get t=true := by
    induction k with
    | zero => simp [slice]
    | succ k ih =>
      intro t h
      rcases List.mem_append.mp h with h|h
      · exact ih (by omega) t h
      · obtain rfl := List.mem_singleton.mp h
        exact NativeLargeSecondTest.survives p pos out covered v id used selected (by omega : 0+k<N)
  exact kept le_rfl

end UndirectedSSSP.NativeLargeShellBank
