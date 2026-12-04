import NativeRegularExtremes
import NativeFiberJobs

/-! Allocate a separate physical leaf to every retained first/last anchor.
Only anchors that actually stop at a node enter its balanced group.
Unmoved anchors continue into their original child. -/

noncomputable section
set_option maxHeartbeats 1000000
namespace UndirectedSSSP.NativeExtremeGroups
open NativeRegularExtremes (Side Frame Group stop)
open NativeFiberRefinement (packet port port_rank depth depth_size)
open NativeCappedForest (ClockTree)
open OrderedCuts (rank Below)
open MarkTree (Site)

structure Endpoint where
  side : Side
  allowance : ℝ

private theorem packetBound (w : ℝ) (d : Nat) : Below w (packet w d) := by
  induction d with
  | zero => trivial
  | succ d ih => exact ⟨le_rfl,ih,ih⟩

private def slot (keys : List Nat) (key : Nat) : Fin (2^depth keys.length) :=
  let i := keys.idxOf key
  if h : i<keys.length then ⟨i,h.trans_le (depth_size _).1⟩ else ⟨0,by positivity⟩

private theorem known (keys : List Nat) (key : Nat) (mem : key∈keys) :
    (slot keys key).val=keys.idxOf key := by
  simp [slot,List.idxOf_lt_length_of_mem mem]

/-- A balanced group carries exactly the original DFS ranks which stop
there, with padding up to the next power of two. -/
def group (old : ClockTree) (w : ℝ) (xs : List (Site old)) : Group old w :=
  let keys := xs.map rank
  let d := depth keys.length
  ⟨packet w d,fun x => port w d (slot keys (rank x)),packetBound w d,
    NativeFiberRefinement.ordered w d,fun positive => NativeFiberRefinement.positive positive d⟩

theorem group_rank (old : ClockTree) (w : ℝ) (xs : List (Site old)) (x : Site old) (member : x∈xs) :
    rank ((group old w xs).slot x)=(xs.map rank).idxOf (rank x) :=
  (port_rank ..).trans (known _ _ (List.mem_map.mpr ⟨x,member,rfl⟩))

theorem group_unique (old : ClockTree) (w : ℝ) (xs : List (Site old)) {u v : Site old}
    (inU : u∈xs) (inV : v∈xs) (atPort : (group old w xs).slot u=(group old w xs).slot v) : u=v := by
  let keys := xs.map rank
  have hu : rank u∈keys := List.mem_map.mpr ⟨u,inU,rfl⟩
  have hv : rank v∈keys := List.mem_map.mpr ⟨v,inV,rfl⟩
  have eqAt := congrArg rank atPort
  change rank (port w (depth keys.length) (slot keys (rank u))) =
    rank (port w (depth keys.length) (slot keys (rank v))) at eqAt
  rw [port_rank,port_rank,known _ _ hu,known _ _ hv] at eqAt
  have getU := List.getElem_idxOf (List.idxOf_lt_length_of_mem hu)
  have getV := List.getElem_idxOf (List.idxOf_lt_length_of_mem hv)
  apply NativeFiberJobs.rank_injective old
  exact getU.symm.trans ((getElem_congr_idx eqAt).trans getV)

theorem group_size (old : ClockTree) (w : ℝ) (xs : List (Site old)) :
    rank.lpack (group old w xs).tree ≤ 1+2*xs.length := by
  change rank.lpack (packet w (depth (xs.map rank).length)) ≤ _
  rw [NativeFiberRefinement.leaves,List.length_map]
  by_cases empty : xs.length=0
  · simp [empty,depth]
  · have bound := (depth_size xs.length).2
    rw [max_eq_right (by omega : 1≤xs.length)] at bound
    omega

private def leftSite {l r : ClockTree} {w : ℝ} : Site (.join l w r) → Option (Site l)
  | .left x => some x
  | .right _ => none

private def rightSite {l r : ClockTree} {w : ℝ} : Site (.join l w r) → Option (Site r)
  | .left _ => none
  | .right x => some x

def part {old : ClockTree} (w : ℝ) (cfg : Site old → Endpoint) (xs : List (Site old)) (which : Side) :=
  xs.filter fun u => decide (stop w (cfg u).allowance (cfg u).side=which)

private theorem part_mem {old : ClockTree} (w : ℝ) (cfg : Site old → Endpoint) (xs : List (Site old))
    (which : Side) (u : Site old) :
    u∈part w cfg xs which ↔ u∈xs ∧ stop w (cfg u).allowance (cfg u).side=which := by simp [part]

/-- Each anchor belongs to exactly one of the two stopping groups or a
single recursive child, regardless of the sizes of the real weights. -/
private theorem parts_size {l r : ClockTree} (w : ℝ) (cfg : Site (.join l w r) → Endpoint)
    (xs : List (Site (.join l w r))) :
    (part w cfg xs .front).length+(part w cfg xs .rear).length+
      ((part w cfg xs .fixed).filterMap leftSite).length+((part w cfg xs .fixed).filterMap rightSite).length=xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : stop w (cfg x).allowance (cfg x).side <;> cases x <;>
      simp [part,h,leftSite,rightSite] at ih ⊢ <;> omega

def build : (old : ClockTree) → (Site old → Endpoint) → List (Site old) → Frame old
  | .vertex mark,_,_ => .leaf mark
  | .join l w r,cfg,xs =>
    let through := part w cfg xs .fixed
    .fork w (group _ w (part w cfg xs .front)) (group _ w (part w cfg xs .rear))
      (build l (fun u => cfg (.left u)) (through.filterMap leftSite))
      (build r (fun u => cfg (.right u)) (through.filterMap rightSite))

def position {old : ClockTree} (cfg : Site old → Endpoint) (xs : List (Site old)) (u : Site old) :=
  (build old cfg xs).place (cfg u).side (cfg u).allowance u

/-- Linear physical size, including the original anchors, the unused
front/rear placeholders and the padding of the occupied groups. -/
theorem physical_size (old : ClockTree) (cfg : Site old → Endpoint) (xs : List (Site old)) :
    rank.lpack (build old cfg xs).tree + 2 ≤ 3*rank.lpack old+2*xs.length := by
  induction old with
  | vertex mark => change 1+2≤3*1+2*xs.length; omega
  | join l w r il ir =>
    let through := part w cfg xs .fixed
    have left := il (fun u => cfg (.left u)) (through.filterMap leftSite)
    have right := ir (fun u => cfg (.right u)) (through.filterMap rightSite)
    have first := group_size _ w (part w cfg xs .front)
    have last := group_size _ w (part w cfg xs .rear)
    have partition := parts_size w cfg xs
    change rank.lpack (group _ w (part w cfg xs .front)).tree+
      (rank.lpack (build l (fun u => cfg (.left u)) (through.filterMap leftSite)).tree+
       rank.lpack (build r (fun u => cfg (.right u)) (through.filterMap rightSite)).tree+
       rank.lpack (group _ w (part w cfg xs .rear)).tree)+2 ≤ 3*(rank.lpack l+rank.lpack r)+2*xs.length
    change (part w cfg xs Side.front).length+(part w cfg xs Side.rear).length+
      (through.filterMap leftSite).length+(through.filterMap rightSite).length=xs.length at partition
    omega

private theorem stops {old : ClockTree} {cfg : Site old → Endpoint} {xs : List (Site old)}
    {u : Site old} (h : u∈xs) {w : ℝ} {direction : Side}
    (selected : stop w (cfg u).allowance (cfg u).side=direction) : u∈part w cfg xs direction :=
  (part_mem ..).mpr ⟨h,selected⟩

private theorem inLeft {l r : ClockTree} {w : ℝ} {xs : List (Site (.join l w r))} {u : Site l}
    (member : .left u∈xs) : u∈xs.filterMap leftSite :=
  List.mem_filterMap.mpr ⟨.left u,member,rfl⟩

private theorem inRight {l r : ClockTree} {w : ℝ} {xs : List (Site (.join l w r))} {u : Site r}
    (member : .right u∈xs) : u∈xs.filterMap rightSite :=
  List.mem_filterMap.mpr ⟨.right u,member,rfl⟩

/-- Different retained original anchors decode to different physical
leaves, even when they choose the very same front or rear group. -/
theorem position_unique (old : ClockTree) (cfg : Site old → Endpoint) (xs : List (Site old)) {u v : Site old}
    (inU : u∈xs) (inV : v∈xs) (same : position cfg xs u=position cfg xs v) : u=v := by
  induction old with
  | vertex => cases u; cases v; rfl
  | join l w r il ir =>
    unfold position at same
    simp only [build,Frame.place] at same
    cases a : stop w (cfg u).allowance (cfg u).side <;> rw [a] at same <;>
      cases b : stop w (cfg v).allowance (cfg v).side <;> rw [b] at same
    all_goals try contradiction
    case fixed.rear => exact nomatch Site.right.inj same
    case rear.fixed => exact nomatch Site.right.inj same
    case front.front =>
      exact group_unique _ _ _ (stops inU a) (stops inV b) (Site.left.inj same)
    case rear.rear =>
      exact group_unique _ _ _ (stops inU a) (stops inV b) (Site.right.inj (Site.right.inj same))
    case fixed.fixed =>
      have eq := Site.left.inj (Site.right.inj same)
      cases u with
      | left u =>
        cases v with
        | left v => exact congrArg Site.left (il _ _ (inLeft (stops inU a)) (inLeft (stops inV b)) (Site.left.inj eq))
        | right v => contradiction
      | right u =>
        cases v with
        | left v => contradiction
        | right v => exact congrArg Site.right (ir _ _ (inRight (stops inU a)) (inRight (stops inV b)) (Site.right.inj eq))

end UndirectedSSSP.NativeExtremeGroups
