import NativeOrdinaryOriginalReadings

/-! A retained numeric original-output vector. Each sparse write carries an
original walk and only lowers its saved entry. -/
noncomputable section
namespace UndirectedSSSP.NativeOrdinaryOriginalBook
open scoped NNReal
open NativeSmallBranchInput (Input)
variable {n m h : Nat} (P : Input n m h)
local notation "G" => OriginalSSSP.Graph P.edges
local notation "len" => NativeSmallBranchMetrics.length P

structure Book where
  labels : Vector ℝ≥0 n
  reached : ∀x,OriginalOutput.OriginalWalk G P.source x (labels.get x)
  upper : ∀x,labels.get x≤len x

def initial : Book P where
  labels := Vector.ofFn len
  reached x := by
    rw [show (Vector.ofFn len).get x=len x from Vector.getElem_ofFn (f:=len) x.isLt]
    exact NativeOrdinaryZeroIngress.path P x
  upper x := (Vector.getElem_ofFn x.isLt).le

private theorem access (v : Vector ℝ≥0 n) (x y : Fin n) (w : ℝ≥0) :
    (v.set x.val w x.isLt).get y = if y=x then w else v.get y := by
  by_cases same : y=x
  · subst y
    exact (Vector.getElem_set_self x.isLt).trans (by simp)
  · rw [ite_eq_right same]
    exact Vector.getElem_set_ne x.isLt y.isLt (fun eq => same (Fin.ext eq.symm))

def put (b : Book P) (x : Fin n) (p : ℝ≥0) (witness : OriginalOutput.OriginalWalk G P.source x p) : Book P :=
  if cheaper : p<b.labels.get x then
    ⟨b.labels.set x.val p x.isLt,fun y => by
      rw [access];split
      next eq => exact eq.symm ▸ witness
      next => exact b.reached y,
     fun y => by
      rw [access];split
      next eq => exact eq.symm ▸ (cheaper.le.trans (b.upper x))
      next => exact b.upper y⟩
  else b

theorem prior (b : Book P) (x y : Fin n) (p : ℝ≥0) (walk : OriginalOutput.OriginalWalk G P.source x p) :
    (put P b x p walk).labels.get y≤b.labels.get y := by
  unfold put
  split
  next improved =>
    rw [access];split
    next eq => exact eq.symm ▸ improved.le
    next => exact le_rfl
  next => exact le_rfl

theorem written (b : Book P) (x : Fin n) (p : ℝ≥0) (walk : OriginalOutput.OriginalWalk G P.source x p) :
    (put P b x p walk).labels.get x≤p := by
  unfold put
  split
  next => rw [access,ite_eq_left rfl]
  next no => exact le_of_not_gt no

def save (b : Book P) (batch : List (Fin n×ℝ≥0))
    (sound : ∀z∈batch,OriginalOutput.OriginalWalk G P.source z.1 z.2) : Book P :=
  match batch with
  | [] => b
  | z::zs => save (put P b z.1 z.2 (sound z List.mem_cons_self)) zs
      (fun y hy => sound y (List.mem_cons_of_mem _ hy))

theorem preserved (b : Book P) (batch : List (Fin n×ℝ≥0))
    (sound : ∀z∈batch,OriginalOutput.OriginalWalk G P.source z.1 z.2) (x : Fin n) :
    (save P b batch sound).labels.get x≤b.labels.get x := by
  induction batch generalizing b with
  | nil => exact le_rfl
  | cons z zs ih => exact (ih _ _).trans (prior P b z.1 x z.2 _)

theorem captured (b : Book P) (batch : List (Fin n×ℝ≥0))
    (sound : ∀z∈batch,OriginalOutput.OriginalWalk G P.source z.1 z.2) (x : Fin n) (p : ℝ≥0) (found : (x,p)∈batch) :
    (save P b batch sound).labels.get x≤p := by
  induction batch generalizing b with
  | nil => cases found
  | cons z zs ih =>
    rcases List.mem_cons.mp found with eq|later
    · subst z
      exact (preserved P _ zs _ x).trans (written P b x p _)
    · exact ih _ _ later

theorem lower (b : Book P) (x : Fin n) : NativeBranchDispatch.distance P x≤b.labels.get x :=
  (NativeBranchDispatch.exact P x).2 _ (b.reached x)

theorem zero (b : Book P) (x : Fin n) (silent : NativeSmallBranchMetrics.radius P x=0) : b.labels.get x=0 :=
  le_antisymm ((b.upper x).trans_eq (NativeOrdinaryZeroIngress.zero P x silent)) zero_le

end UndirectedSSSP.NativeOrdinaryOriginalBook
