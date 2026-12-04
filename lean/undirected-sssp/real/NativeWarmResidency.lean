import NativeWarmKeys

/-! The lifecycle of one physical warm-master proxy. A rejected finite key saves a
dispatch cut and three neighboring nominal cells. Later decreases use only the
saved record. A proxy at infinity is reconsidered on its first finite decrease. -/

noncomputable section
namespace UndirectedSSSP.NativeWarmResidency

open NativeCuts (Cut)
open NativeSchedule (lowerCut)
open NativeWarmProjection (Position)
open NativeWarmKeys (Key exactKey tentativeKey corrected)
open NativeWarmCorrection (tentative locate)

local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock

local instance (c : Cut ℝ) (v : ℝ) : Decidable (c.Admits v) := by
  unfold Cut.Admits
  split <;> infer_instance

inductive Status where
  | tentative
  | finite
  | admitted (dispatch : Cut ℝ)
  | beyond
  | saved (nominal : ℝ) (dispatch : Cut ℝ)

structure Entry where
  left : Bool
  depth : Nat
  first : ℝ
  width : ℝ
  cap : ℝ
  minimum : ℝ
  status : Status

def Entry.key (e : Entry) : Key :=
  match e.status with
  | .tentative | .finite | .admitted _ => tentativeKey (tentative e.left e.width e.minimum)
  | .beyond => ⊤
  | .saved base _ => corrected e.left e.depth e.first e.width e.cap base e.minimum

/-- This certificate is maintained only for the finite saved interval. At infinity,
no neighboring cells need to be saved or reached by a subsequent decrease. -/
def Entry.Sound (e : Entry) : Prop :=
  0 < e.width ∧ match e.status with
  | .tentative => True
  | .finite => e.minimum ≤ e.cap
  | .admitted cut => cut.Admits e.minimum
  | .beyond => e.cap < e.minimum
  | .saved base cut => e.minimum ≤ e.cap ∧ (lowerCut base).Included cut ∧
      ¬ cut.Admits e.minimum ∧ e.minimum ≤ base+e.width+e.width

def Entry.reject (e : Entry) (base : ℝ) (cut : Cut ℝ) : Entry :=
  {e with status := if e.cap < e.minimum then .beyond else .saved base cut}

def Entry.reduce (e : Entry) (value : ℝ) : Entry :=
  if value < e.minimum then
    let next := match e.status with
    | .tentative => Status.tentative
    | .finite => .finite
    | .admitted cut => .admitted cut
    | .beyond => if e.cap < value then .beyond else .finite
    | .saved base cut => if cut.Admits value then .admitted cut else .saved base cut
    {e with minimum := value, status := next}
  else e

private theorem saved_lower {base value : ℝ} {cut : Cut ℝ} (includes : (lowerCut base).Included cut)
    (failed : ¬ cut.Admits value) : base ≤ value :=
  le_of_not_gt (fun below => failed (includes (not_le.mpr below)))

private theorem tentative_mono {u v w : ℝ} (left : Bool) (decrease : u ≤ v) :
    tentativeKey (tentative left w u) ≤ tentativeKey (tentative left w v) := by
  have low : tentative left w u ≤ tentative left w v := by cases left <;> simp [tentative] <;> linarith
  rcases lt_or_eq_of_le low with smaller | same
  · exact WithTop.coe_le_coe.mpr ((Prod.Lex.toLex_le_toLex).mpr (.inl smaller))
  · rw [same]

/-- A decrease into the previously rejected cut can safely re-tentativize using
an ordinary handled decrease-key, also at equal coordinates. -/
private theorem reentry (e : Entry) (base value : ℝ) (positive : 0 < e.width)
    (low : base ≤ e.minimum) (high : e.minimum ≤ base+e.width+e.width)
    (near : e.minimum ≤ e.cap) (decrease : value ≤ e.minimum) :
    tentativeKey (tentative e.left e.width value) ≤
      corrected e.left e.depth e.first e.width e.cap base e.minimum := by
  have cell := NativeWarmCorrection.locate_correct positive low high
  cases side : e.left with
  | true =>
    simp only [corrected,not_lt.mpr near,↓reduceIte]
    apply (NativeWarmKeys.tentative_le ..).mpr
    change value-e.width ≤ max (locate base e.width e.minimum) e.first
    have lower := le_max_left (locate base e.width e.minimum) e.first
    linarith [cell.2.1]
  | false =>
    simp only [corrected,not_lt.mpr near,Bool.false_eq_true,↓reduceIte]
    apply (NativeWarmKeys.tentative_le ..).mpr
    have within : (NativeSchedule.meet (lowerCut (locate base e.width e.minimum+e.width)) ⟨e.cap,true⟩).Admits
        e.minimum := (NativeSchedule.meet_iff ..).mpr ⟨not_le.mpr cell.2.1,near⟩
    have bound := ProxyCalendar.endpoint_mono (NativeSchedule.openBelow within)
    exact decrease.trans bound

theorem reduce_sound (e : Entry) (sound : e.Sound) (value : ℝ) :
    (e.reduce value).Sound ∧ (e.reduce value).key ≤ e.key := by
  by_cases decrease : value < e.minimum
  · rcases sound with ⟨positive,stored⟩
    cases rule : e.status with
    | tentative =>
      simpa [Entry.reduce,decrease,rule,Entry.Sound,Entry.key,positive] using
        tentative_mono (w:=e.width) e.left decrease.le
    | finite =>
      simp only [rule] at stored
      simpa [Entry.reduce,decrease,rule,Entry.Sound,Entry.key,positive,decrease.le.trans stored] using
        tentative_mono (w:=e.width) e.left decrease.le
    | admitted cut =>
      simp only [rule] at stored
      simpa [Entry.reduce,decrease,rule,Entry.Sound,Entry.key,positive,cut.downward decrease.le stored] using
        tentative_mono (w:=e.width) e.left decrease.le
    | beyond =>
      by_cases far : e.cap < value <;>
        simp [Entry.reduce,decrease,rule,Entry.Sound,Entry.key,positive,far]
      linarith
    | saved base cut =>
      simp only [rule] at stored
      obtain ⟨near,includes,failed,upper⟩ := stored
      by_cases inCut : cut.Admits value
      · simpa [Entry.reduce,decrease,rule,Entry.Sound,Entry.key,positive,inCut] using
          reentry e base value positive (saved_lower includes failed) upper near decrease.le
      · refine ⟨?_,?_⟩
        · simpa [Entry.reduce,decrease,rule,Entry.Sound,positive,inCut] using
            And.intro (decrease.le.trans near) (And.intro includes (decrease.le.trans upper))
        · simpa [Entry.reduce,decrease,rule,Entry.key,inCut] using
            NativeWarmKeys.corrected_mono e.left e.depth e.first e.width e.cap base positive decrease.le
  · simp [Entry.reduce,decrease,sound]

theorem reject_sound (e : Entry) (base : ℝ) (cut : Cut ℝ) (positive : 0 < e.width)
    (inside : (lowerCut base).Included cut) (failed : ¬ cut.Admits e.minimum)
    (nearby : e.minimum ≤ base+e.width+e.width) : (e.reject base cut).Sound := by
  by_cases bound : e.cap < e.minimum <;>
    simp [Entry.reject,Entry.Sound,positive,bound,inside,failed,nearby,le_of_not_gt] at *

/-- The dispatch cut of the actual record contains the open nominal start.
This also holds when the group follows the observer and reads its open left cut. -/
theorem stack_lower {r : NativeWarmCorrection.Record} {z : ℝ} {p : Position}
    (physical : NativeWarmCorrection.Located r z p.cut) :
    (lowerCut r.cell.nominal).Included r.dispatch := by
  cases branch : r.rightDispatch with
  | false => simpa [NativeWarmCorrection.Record.dispatch,NativeCuts.Slice.admission,branch,lowerCut]
      using NativeSchedule.open_le r.cell.start_le
  | true =>
    have allow := NativeSchedule.openBelow physical.occupied.2
    simpa [NativeWarmCorrection.Record.dispatch,NativeCuts.Slice.admission,branch]
      using (NativeSchedule.open_le (r.cell.start_le.trans physical.occupied.1)).inc_trans allow

/-- Stack observations provide all neighboring-cell bounds from the actual
failed master comparison and the actual rejected dispatch cut. -/
theorem reject_stack (e : Entry) {r : NativeWarmCorrection.Record} {z : ℝ} {p : Position}
    (physical : NativeWarmCorrection.Located r z p.cut)
    (side : e.left = r.leftGroup) (width : e.width = r.cell.width)
    (timely : tentativeKey (tentative e.left e.width e.minimum) ≤ exactKey p)
    (failed : ¬ r.dispatch.Admits e.minimum) :
    (e.reject r.cell.nominal r.dispatch).Sound := by
  have price := (NativeWarmKeys.tentative_le ..).mp timely
  have zlo := r.cell.start_le.trans physical.occupied.1
  have zhi := lt_of_not_ge (r.cell.below_nominal_end physical.occupied.2)
  have post := physical.upper.trans r.cell.right_le
  apply reject_sound _ _ _ (by rw [width]; linarith) (stack_lower physical) failed
  rw [side,width] at price
  rw [width]
  cases left : r.leftGroup <;> simp [tentative,left] at price <;> linarith

/-- The off-stack saving rule obtains the same certificate directly from the
physical common LCA cut and the outcome of the master comparison. -/
theorem reject_deeper (e : Entry) {g : MarkTree.Tree ℝ} (p : NativeWarmPaths.Spine g)
    (v : NativeCutPatches.Visit g) (x : MarkTree.Site g)
    (deep : p.position v.path.site < p.position x) (positive : 0 < e.width)
    (timely : tentativeKey (tentative e.left e.width e.minimum) ≤ exactKey (NativeWarmProjection.projected p v))
    (failed : ¬ (v.reading.cut x).Admits e.minimum) :
    (e.reject (NativeWarmProjection.projected p v).cut.endpoint (v.reading.cut x)).Sound := by
  let c := (NativeWarmProjection.projected p v).cut
  have same : c = v.reading.cut x := NativeWarmCorrection.cold_cut p v x deep
  have start : (lowerCut c.endpoint).Included c := by
    intro value below
    have h : value < c.endpoint := lt_of_not_ge below
    cases flag : c.closed <;> simp [Cut.Admits,flag,h,h.le]
  apply reject_sound _ _ _ positive (same ▸ start) failed
  obtain ⟨_,range,_⟩ := NativeWarmCorrection.off_stack p v x deep e.left positive
    ((NativeWarmKeys.tentative_le ..).mp timely) le_rfl failed
  cases side : e.left <;> simp [side] at range <;> linarith

/-- After entering a saved dispatch cut, every later occurrence cut containing
the saved cut admits the current minimum without a second failed correction. -/
theorem admitted_later (e : Entry) (sound : e.Sound) {a b : Cut ℝ}
    (old : e.status = .admitted a) (later : a.Included b) : b.Admits e.minimum := by
  apply later
  simpa [old] using sound.2

def Status.credit : Status → Nat
  | .tentative => 2
  | .beyond | .finite => 1
  | .saved .. | .admitted _ => 0

def Status.uncorrected : Status → Bool
  | .tentative | .finite => true
  | _ => false

/-- Entering the saved cut, changing the minimum identity and returning from
infinity create no correction credit. -/
theorem reduce_credit (e : Entry) (value : ℝ) :
    (e.reduce value).status.credit ≤ e.status.credit := by
  by_cases decrease : value < e.minimum
  · cases rule : e.status with
    | tentative | finite | admitted => simp [Entry.reduce,decrease,rule]
    | beyond => by_cases far : e.cap < value <;> simp [Entry.reduce,decrease,rule,far,Status.credit]
    | saved base cut => by_cases enters : cut.Admits value <;> simp [Entry.reduce,decrease,rule,enters,Status.credit]
  · simp [Entry.reduce,decrease]

/-- A numerically failed tentative winner consumes one credit from its residence.
An initially unbounded minimum can be corrected once to infinity and once more
after its first return below the permanent cap. -/
theorem reject_credit (e : Entry) (sound : e.Sound) (base : ℝ) (cut : Cut ℝ)
    (fresh : e.status.uncorrected = true) : (e.reject base cut).status.credit + 1 ≤ e.status.credit := by
  have valid := sound.2
  cases rule : e.status <;> simp [rule,Status.uncorrected] at fresh
  · by_cases far : e.cap < e.minimum <;> simp [Entry.reject,far,Status.credit]
  · simp only [rule] at valid
    simp [Entry.reject,not_lt.mpr valid,Status.credit]

end UndirectedSSSP.NativeWarmResidency
