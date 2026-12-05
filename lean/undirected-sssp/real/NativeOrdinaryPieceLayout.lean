import NativeOrdinaryWorldEffects

/-! The positive packet occupies one consecutive run of complete atom
blocks in the actual piece split bank, even though the roster builder
filters zero-radius representatives before grouping equal widths. -/
noncomputable section
namespace UndirectedSSSP.NativeOrdinaryPieceLayout
open scoped NNReal
open NativeSmallBranchInput (Input)
open NativeBranchPieces (piece)
open NativeBranchPieceCalendars (Packet rows)
open NativeBranchPieceBanks (atoms contents indices)
open NativeBranchDispatch (atom)
set_option quotPrecheck false
set_option maxHeartbeats 400000
variable {n m h : Nat} (P : Input n m h) (r : Packet P) (saved : r∈rows P)
local notation "geom" => NativeBranchCalendarGeometry.ofInput P
local notation "rad" => NativeSmallBranchMetrics.radius P
local notation "len" => NativeSmallBranchMetrics.length P

theorem positive {x y : Fin n} (shared : piece P x=piece P y) (pos : 0<rad x) : 0<rad y := by
  have joined := (NativeBranchComponents.comparison_exact geom x y).mp (NativeBranchPieces.compared P shared)
  clear shared
  induction joined with
  | nil => exact pos
  | @cons x u y edge _ ih =>
    apply ih
    by_contra! dead
    have zero : rad u=0 := le_antisymm dead zero_le
    have stop := NativeOrdinaryZeroIngress.zero P u zero
    obtain ⟨_,_,near⟩ := edge
    have cut : rad x≤16*len u := near.1
    rw [stop,mul_zero] at cut
    exact pos.not_ge cut

include saved in
theorem roster : NativeBranchPieceCalendars.input P r.1=(atoms P).get r.1 := by
  apply List.filter_eq_self.mpr
  intro v found
  have where_ : piece P v=r.1 := by
    unfold atoms at found
    rw [BusinessIndex.bucketed_at] at found
    exact Option.some.inj (of_decide_eq_true (List.mem_filter.mp found).2)
  have first := (NativeBranchPieceCalendars.members P saved r.2.first).mp List.mem_cons_self
  exact decide_eq_true (positive P ((congrArg Prod.fst first.2.1).trans where_.symm) first.2.2)

def block (x : Fin n) := (NativeBareComponents.groups P.edges (NativeBranchDispatch.flags P)).get (atom P x)

include saved in
theorem contiguous :
    ∃left right : List (Fin n), (contents P).get r.1=left++r.2.sites.flatMap (block P)++right := by
  obtain ⟨lo,hi,seen⟩ := List.append_of_mem ((NativeBranchPieceCalendars.present P).mp saved)
  have eq := NativeBranchWidthRuns.expand (NativeBranchPieceCalendars.rank P) (NativeBranchPieceCalendars.input P r.1)
  rw [seen,roster P r saved] at eq
  refine ⟨(lo.flatMap NativeBranchWidthRuns.Run.sites).flatMap (block P),(hi.flatMap NativeBranchWidthRuns.Run.sites).flatMap (block P),?_⟩
  rw [NativeBranchPieceBanks.read,←eq]
  simp only [List.flatMap_append,List.flatMap_cons,List.append_assoc]
  rfl

theorem nonempty (v : Fin n) : (block P v)≠[] := fun eq => by
  have at_ : v∈block P v := (NativeBareComponents.group_at ..).mpr rfl
  rw [eq] at at_
  contradiction

theorem position (xs ys : List (Fin n)) (v : Fin n) (layout : (contents P).get r.1=xs++v::ys) :
    (indices P r.1 v).val=xs.length := by
  have bound : xs.length<NativeBranchPieceBanks.length P r.1 := by
    unfold NativeBranchPieceBanks.length
    rw [layout,List.length_append,List.length_cons]
    omega
  let i := (⟨xs.length,bound⟩ : Fin (NativeBranchPieceBanks.length P r.1))
  have cell : ((contents P).get r.1).get i=v := by
    change ((contents P).get r.1)[xs.length]=_
    simp [layout]
  rw [←cell,NativeBranchPieceBanks.index_read]

end UndirectedSSSP.NativeOrdinaryPieceLayout
