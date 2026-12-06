import NativeSubatomClockRouting

/-! Spacing on the exact positive source tree after normalization.
A descendant boundary which changes its selected unit has at most
half the parent unit. The array of selected widths is the same one
read by the sparse query pass. -/
noncomputable section
namespace UndirectedSSSP.NativeSubatomClockSpacing
open scoped NNReal
open NativeMergeHierarchy (Tree Link)
open NativeScaleRoots (Metric Level Header)
open NativeScaleDivergence (Aligned)
open NativeScaleClocks (clocks)
open OriginalSSSP (Edges)
open TruncatedPrim (Connected)
variable {n m : Nat} {I W : Type*}

def Fit (parent : Option ℝ) : Tree n I ℝ→Prop
  | .leaf _ => True
  | .join l e r => 0<e.height ∧ (∀p,parent=some p → e.height=p ∨ 2*e.height≤p) ∧ Fit (some e.height) l ∧ Fit (some e.height) r

theorem actual (C : Nat) (parent : Option Header) (t : Tree n I Level) (safe : NativeScaleMass.Safe C parent t) :
    Fit (parent.map (fun h => h.tape.unit)) (clocks t) := by
  induction t generalizing parent with
  | leaf => trivial
  | join l e r il ir =>
    obtain ⟨good,_,_,rule,_,left,right⟩ := safe
    refine ⟨good.positive.trans_le (good.ladder.at_least good.positive),?_,il _ left,ir _ right⟩
    intro p saved
    obtain ⟨h,atH,rfl⟩ := Option.map_eq_some_iff.mp saved
    simpa only [two_mul] using (rule h atH).spacing

def Bands (unit : I→ℝ≥0) (parent : Option I) : Tree n I W→Prop
  | .leaf _ => True
  | .join l e r => 0<unit e.id ∧ (∀p,parent=some p → unit e.id=unit p ∨ 2*unit e.id≤unit p) ∧
      Bands unit (some e.id) l ∧ Bands unit (some e.id) r

theorem indexed (unit : I→ℝ≥0) (parent : Option I) {t : Tree n I Metric} {u : Tree n I ℝ} (align : Aligned t u)
    (exact : ∀e∈u.links,(unit e.id:ℝ)=e.height) (fits : Fit (parent.map (fun i => (unit i:ℝ))) u) : Bands unit parent t := by
  induction align generalizing parent with
  | leaf => trivial
  | join f w lo hi L R il ir =>
    have value := exact ⟨f.tail,f.head,f.id,w⟩ List.mem_cons_self
    change (unit f.id:ℝ)=w at value
    have pos : 0<(unit f.id:ℝ) := by rw [value];exact fits.1
    refine ⟨by exact_mod_cast pos,?_,?_,?_⟩
    · rintro p rfl
      obtain eq|half := fits.2.1 (unit p) rfl
      · exact .inl (by exact_mod_cast value.trans eq)
      · exact .inr (by rw [←value] at half;exact_mod_cast half)
    · apply il (some f.id) (fun e mem => exact e (List.mem_cons_of_mem _ (List.mem_append_left _ mem)))
      simpa only [Option.map_some,value] using fits.2.2.1
    · apply ir (some f.id) (fun e mem => exact e (List.mem_cons_of_mem _ (List.mem_append_right _ mem)))
      simpa only [Option.map_some,value] using fits.2.2.2

variable (es : Edges n m) (conn : Connected (OriginalLocal.tagged es)) (s : Fin n) (j C : Nat) (pos : 0<C)
set_option quotPrecheck false
local notation "F" => NativeSubatomPositiveCertificate.forest es conn s j
local notation "U" => NativeSubatomClockRouting.unit es conn s j C pos

theorem spaced (t) (mem : t∈F) : Bands U none t :=
  indexed U none (NativeSubatomScaleSource.aligned es conn s j C pos t mem)
    (NativeSubatomClockRouting.read es conn s j C pos t mem) (actual C none _ (NativeScaleMass.safe C pos t (NativeSubatomPositiveCertificate.ordered es conn s j t mem)))

end UndirectedSSSP.NativeSubatomClockSpacing
