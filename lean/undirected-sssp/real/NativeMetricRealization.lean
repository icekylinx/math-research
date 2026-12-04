import NativeTreeMetricIndex

/-! Realize a cached numerical tree quote by composing the actual
original-edge legs of its rows. Any unused numerical allowance is put
in the vertical bound, so the physical packet's exact cost is its
stored quote. The witness introduces no shortest-distance input. -/

noncomputable section
set_option maxHeartbeats 1800000
namespace UndirectedSSSP.NativeMetricRealization
open scoped NNReal
open OriginalSSSP (Edges)
open MSTTreeBuilder (Named Good)
open NativeClockGaps (Anchors Leg)
open NativeCertificateTrace (stationary join)
open PathBound (Weighted)
open OriginalOutput (Graph)
open LocalArms (Uses Price)
variable {A V I : Type*} {n m : Nat} {G : Graph V ℝ≥0 I} {points : Anchors A V}

def pad {a b : A} (path : Leg G points a b) (quote : ℝ≥0) (bound : path.cost≤(quote:ℝ)) :
    Leg G points a b where
  horizontal := path.horizontal
  path := path.path
  vertical := quote-path.horizontal
  shift := by
    have room : path.horizontal≤quote := by
      have paid : (path.horizontal:ℝ)≤(quote:ℝ) :=
        (le_add_of_nonneg_right path.vertical.coe_nonneg).trans bound
      exact_mod_cast paid
    rw [NNReal.coe_sub room]
    have held := path.shift
    change (path.horizontal:ℝ)+(path.vertical:ℝ)≤(quote:ℝ) at bound
    linarith

theorem cost {a b : A} (path : Leg G points a b) (quote : ℝ≥0) (bound : path.cost≤(quote:ℝ)) :
    (pad path quote bound).cost=(quote:ℝ) := by
  have room : path.horizontal≤quote := by
    have paid : (path.horizontal:ℝ)≤(quote:ℝ) :=
      (le_add_of_nonneg_right path.vertical.coe_nonneg).trans bound
    exact_mod_cast paid
  simp only [pad,Leg.cost,NNReal.coe_sub room]
  ring

variable (es : Edges n m) {pts : Anchors (Fin n) V}
    (rows : (i : Fin m)→Leg G pts (es.get i).left (es.get i).right)
    (priced : ∀i,(rows i).cost≤((es.get i).weight:ℝ))

include priced in
theorem edge {x y : Fin n} (i : Fin m) (uses : Uses es x i y) :
    ∃path : Leg G pts x y,path.cost≤((es.get i).weight:ℝ) := by
  obtain ⟨record,read,_,direction⟩ := uses
  obtain rfl := Option.some.inj read
  rcases direction with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨rows i,priced i⟩
  · exact ⟨(rows i).back,priced i⟩

include priced in
theorem walk {ids : List (Fin m)} {x y : Fin n} {weight : ℝ}
    (trace : Weighted (NativePlanningRoutes.Kept es ids) x y weight) :
    ∃path : Leg G pts x y,path.cost≤weight := by
  induction trace with
  | nil x => exact ⟨stationary _,by rw [NativeCertificateTrace.stationary_cost]⟩
  | @cons x y z first rest arc trace ih =>
    obtain ⟨i,_,incidence,price⟩ := arc
    obtain ⟨head,paid⟩ := edge es rows priced i incidence
    obtain ⟨tail,funded⟩ := ih
    refine ⟨join head tail,?_⟩
    rw [NativeCertificateTrace.join_cost]
    exact add_le_add (paid.trans_eq price) funded

include priced in
theorem exists_quote {ids : List (Fin m)} {t : Named n m} (good : Good (OriginalLocal.tagged es) ids t)
    (x y : Fin n) (left : x∈t.sites) (right : y∈t.sites) :
    ∃path : Leg G pts x y,path.cost=(NativeTreeMetricIndex.query es t x y:ℝ) := by
  obtain ⟨path,bound⟩ := walk es rows priced (NativeTreeMetricIndex.realized es good x y left right)
  exact ⟨pad path _ bound,cost path _ bound⟩

def quoted {ids : List (Fin m)} {t : Named n m} (good : Good (OriginalLocal.tagged es) ids t)
    (x y : Fin n) (left : x∈t.sites) (right : y∈t.sites) : Leg G pts x y :=
  Classical.choose (exists_quote es rows priced good x y left right)

theorem quoted_cost {ids : List (Fin m)} {t : Named n m} (good : Good (OriginalLocal.tagged es) ids t)
    (x y : Fin n) (left : x∈t.sites) (right : y∈t.sites) :
    (quoted es rows priced good x y left right).cost=(NativeTreeMetricIndex.query es t x y:ℝ) :=
  Classical.choose_spec (exists_quote es rows priced good x y left right)

end UndirectedSSSP.NativeMetricRealization
