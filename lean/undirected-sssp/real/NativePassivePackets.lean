import NativeLaneForest

/-! A shared last group puts all virtual-only tickets before its actual
callbacks. Only the virtual subtree receives the micro-unit. Real slots
retain the old node's unit and their independently supplied certificate
order. All lookups use integer DFS ranks. -/

noncomputable section
set_option maxHeartbeats 1200000
namespace UndirectedSSSP.NativePassivePackets
open NativeCappedForest (ClockTree)
open NativeRegularExtremes (Group)
open NativeFiberRefinement (packet port port_rank depth depth_size)
open CompleteNativeGrid (PositiveWidths)
open OrderedCuts (Below Hierarchy rank)
open MarkTree (Site)
open ProxyCalendar.ObservedForest (barrier)
variable {t : ClockTree}

private def index (keys : List Nat) (k : Nat) : Fin (2^(depth keys.length)) :=
  if h : keys.idxOf k<keys.length then ⟨keys.idxOf k,h.trans_le (depth_size _).1⟩ else ⟨0,by positivity⟩

private theorem index_at (keys : List Nat) (k : Nat) (found : k∈keys) : (index keys k).val=keys.idxOf k := by
  simp [index,List.idxOf_lt_length_of_mem found]

abbrev keys (xs : List (Site t)) := xs.map rank

def block (w : ℝ) (xs : List (Site t)) : ClockTree := packet w (depth (keys xs).length)

def slot (w : ℝ) (xs : List (Site t)) (x : Site t) : Site (block w xs) :=
  port w _ (index (keys xs) (rank x))

theorem slot_rank (w : ℝ) (xs : List (Site t)) {x : Site t} (found : x∈xs) :
    rank (slot w xs x)=(keys xs).idxOf (rank x) :=
  (port_rank ..).trans (index_at _ _ (List.mem_map_of_mem found))

private theorem unique (w : ℝ) (xs : List (Site t)) {x y : Site t} (hx : x∈xs) (hy : y∈xs)
    (equal : slot w xs x=slot w xs y) : x=y := by
  have atX := List.idxOf_lt_length_of_mem (List.mem_map_of_mem (f := rank) hx)
  have atY := List.idxOf_lt_length_of_mem (List.mem_map_of_mem (f := rank) hy)
  have idx := congrArg rank equal
  rw [slot_rank w xs hx,slot_rank w xs hy] at idx
  apply NativeFiberJobs.rank_injective t
  exact (List.getElem_idxOf atX).symm.trans ((getElem_congr_idx idx).trans (List.getElem_idxOf atY))

private theorem block_below (xs : List (Site t)) {w h : ℝ} (cap : w≤h) : Below h (block w xs) := by
  unfold block
  generalize depth (keys xs).length=d
  induction d with
  | zero => trivial
  | succ d ih => exact ⟨cap,ih,ih⟩

private theorem block_size (w : ℝ) (xs : List (Site t)) : rank.lpack (block w xs)≤1+2*xs.length := by
  rw [block,NativeFiberRefinement.leaves]
  simp only [keys,List.length_map]
  by_cases e : xs.length=0
  · simp [e,depth]
  · have cap := (depth_size xs.length).2
    rw [max_eq_right (by omega : 1≤xs.length)] at cap
    omega

def group (ν w : ℝ) (pos : 0<ν) (real : Site t → Bool)
    (virtuals actual : List (Site t)) : Group t w where
  tree := .join (block (min ν w) virtuals) w (block w actual)
  slot x := if real x then .right (slot w actual x) else .left (slot (min ν w) virtuals x)
  below := ⟨le_rfl,block_below virtuals (min_le_right ..),block_below actual le_rfl⟩
  ordered := ⟨block_below virtuals (min_le_right ..),block_below actual le_rfl,
    NativeFiberRefinement.ordered ..,NativeFiberRefinement.ordered ..⟩
  positive := fun wp => ⟨wp,NativeFiberRefinement.positive (lt_min pos wp) _,NativeFiberRefinement.positive wp _⟩

def members (real : Site t → Bool) (virtuals actual : List (Site t)) (x : Site t) : Prop :=
  if real x then x∈actual else x∈virtuals

theorem distinct (ν w : ℝ) (np : 0<ν) (real : Site t → Bool) (virtuals actual : List (Site t))
    {x y : Site t} (hx : members real virtuals actual x) (hy : members real virtuals actual y)
    (equal : (group ν w np real virtuals actual).slot x=(group ν w np real virtuals actual).slot y) : x=y := by
  cases rx : real x <;> cases ry : real y <;> simp [group,rx,ry] at equal
  · exact unique _ _ (by simpa [members,rx] using hx) (by simpa [members,ry] using hy) equal
  · exact unique _ _ (by simpa [members,rx] using hx) (by simpa [members,ry] using hy) equal

theorem population (ν w : ℝ) (np : 0<ν) (real : Site t → Bool) (virtuals actual : List (Site t)) :
    rank.lpack (group ν w np real virtuals actual).tree≤2+2*(virtuals.length+actual.length) := by
  change rank.lpack (block (min ν w) virtuals)+rank.lpack (block w actual)≤_
  have l := block_size (min ν w) virtuals
  have r := block_size w actual
  omega

/-- A backward passive step in the same container pays only the
virtual micro-unit, independently of the real widths in the group. -/
theorem backwards (ν w : ℝ) (np : 0<ν) (real : Site t → Bool) (virtuals actual : List (Site t))
    (x y : Site t) (xv : real x=false) (yv : real y=false) :
    barrier ((group ν w np real virtuals actual).slot x) ((group ν w np real virtuals actual).slot y)≤ν := by
  simp only [group,xv,yv,Bool.false_eq_true,ite_false,barrier]
  apply (NativeOldRegistration.localTest_barrier np.le _ _).mp
  exact (NativeOldRegistration.localTest_exact ..).mpr (OrderedCuts.permits_below (block_below virtuals (min_le_left ..)) _ _)

/-- The virtual bank is earlier than every actual H in this last group,
including the real terminal which consumes its own clone. -/
theorem real_after (ν w : ℝ) (np : 0<ν) (real : Site t → Bool) (virtuals actual : List (Site t))
    (x y : Site t) (xv : real x=false) (yr : real y=true) :
    barrier ((group ν w np real virtuals actual).slot x) ((group ν w np real virtuals actual).slot y)=0 := by
  simp [group,xv,yr,barrier]

theorem forwards (ν w : ℝ) (np : 0<ν) (wp : 0<w) (real : Site t → Bool) (virtuals actual : List (Site t))
    (x y : Site t) (xv : real x=false) (yv : real y=false) (hx : x∈virtuals) (hy : y∈virtuals)
    (prior : (keys virtuals).idxOf (rank x)≤(keys virtuals).idxOf (rank y)) :
    barrier ((group ν w np real virtuals actual).slot x) ((group ν w np real virtuals actual).slot y)≤0 := by
  simp only [group,xv,yv,Bool.false_eq_true,ite_false,barrier]
  apply (NativeOldRegistration.localTest_barrier (fee := 0) le_rfl _ _).mp
  apply (NativeOldRegistration.localTest_exact ..).mpr
  apply (NativeFiberRefinement.zero_iff _ (NativeFiberRefinement.positive (lt_min np wp) _) _ _).mpr
  exact (slot_rank (min ν w) virtuals hx).le.trans (prior.trans (slot_rank (min ν w) virtuals hy).symm.le)

end UndirectedSSSP.NativePassivePackets
