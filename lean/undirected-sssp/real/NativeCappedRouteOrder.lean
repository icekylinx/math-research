import NativePhysicalReserveRoutes
import NativeCappedRouteCuts
import NativeCappedTemporalLayout

/-! Actual child ordinals order their complete physical subtrees, including
unnamed ticket sites. The native tagged cuts of two distinct services in a
single capped frame are therefore nested at every site of their parent. -/
noncomputable section
set_option maxHeartbeats 1200000
namespace UndirectedSSSP.NativeCappedRouteOrder
open scoped NNReal
open NativeCappedForest (ClockTree)
open NativeColdTerminal (Route)
open NativeCappedShape (embed)
open NativePhysicalReserveRoutes (descend)
open NativeCappedPhysicalOrigins (offset position)
open NativeCappedRouteCuts (lift)
open NativeCappedTemporalLayout (GroupData)
open NativeColdProgram (Program Group)
open NativeColdOffers (Handles)
open NativeClockGaps (Anchors)
open NativeClockMachine (Frame)
open NativeSchedule (lowerCut)
open NativeCuts (Cut)
open AffordablePlacement (Container front rear)
open OrderedCuts (rank)
open MarkTree (Site)
open OriginalOutput (Graph)
local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock

theorem holds (r : Route w t u) (c : Container u) (z : Site t) :
    (descend r c).Holds z ↔ ∃x,embed r x=z ∧ c.Holds x := by
  induction r with
  | here => exact ⟨fun h => ⟨z,rfl,h⟩,by rintro ⟨_,rfl,h⟩; exact h⟩
  | left r ih =>
    rw [descend,ih]
    constructor
    · rintro ⟨x,at_,inside⟩
      cases x with
      | left x => exact ⟨x,at_,inside⟩
      | right x => exact inside.elim
    · rintro ⟨x,at_,inside⟩;exact ⟨.left x,at_,inside⟩
  | right r ih =>
    rw [descend,ih]
    constructor
    · rintro ⟨x,at_,inside⟩
      cases x with
      | left x => exact inside.elim
      | right x => exact ⟨x,at_,inside⟩
    · rintro ⟨x,at_,inside⟩;exact ⟨.right x,at_,inside⟩

theorem nested {t : ClockTree} (c d : Container t) (below : c.Nested d) (x : Site t) (inside : c.Holds x) : d.Holds x := by
  induction d with
  | here => trivial
  | left d ih => cases c <;> cases x <;> first | contradiction | exact ih _ below _ inside
  | right d ih => cases c <;> cases x <;> first | contradiction | exact ih _ below _ inside

theorem before {t : ClockTree} (x y : Site t) (ord : BarrierOrder.Before x y) : rank x≤rank y := by
  induction t with
  | vertex => cases x;cases y;exact le_rfl
  | join l w r il ir =>
    cases x <;> cases y <;> simp only [BarrierOrder.Before,rank] at ord ⊢
    · exact il _ _ ord
    · have cap := OrderedCuts.rank_lt (g:=l) (by assumption)
      omega
    · exact Nat.add_le_add_left (ir _ _ ord) _

theorem strictly {t : ClockTree} {a b : Container t} {x y : Site t} (ha : a.Holds x) (hb : b.Holds y)
    (gap : rear a<front b) : rank x<rank y := by
  have weak := before _ _ (AffordablePlacement.disjoint_old ha hb gap)
  apply lt_of_le_of_ne weak
  intro equal
  have eq := NativeFiberJobs.rank_injective _ equal
  subst y
  have after_ := (AffordablePlacement.old_between ha).2
  have prior := (AffordablePlacement.old_between hb).1
  omega

variable {A V I : Type} {G : Graph V ℝ≥0 I} {pts : Anchors A V}

theorem physical (slots : Handles A h) (g : Group G pts h (Program G pts h k) t) (name : Site t→Option A)
    (data : GroupData slots g name) (i j : Fin (g.count+1)) (less : i.val<j.val) :
    ∀x y,rank (embed (g.route i) x)<rank (embed (g.route j) y) := by
  let left := descend (g.route i) .here
  let right := descend (g.route j) .here
  have allL (x) : left.Holds (embed (g.route i) x) := (holds ..).mpr ⟨x,rfl,trivial⟩
  have allR (x) : right.Holds (embed (g.route j) x) := (holds ..).mpr ⟨x,rfl,trivial⟩
  obtain ⟨x,hit⟩ := data.anchor i
  obtain ⟨y,seen⟩ := data.anchor j
  have atX : (name (embed (g.route i) x)).isSome := by change name (embed (g.route i) x)=_ at hit; simp [hit]
  have atY : (name (embed (g.route j) y)).isSome := by change name (embed (g.route j) y)=_ at seen; simp [seen]
  rcases AffordablePlacement.laminar left right with sub|sub|ahead|back
  · obtain ⟨u,where_,_⟩ := (holds ..).mp (nested left right sub _ (allL x))
    have loop := data.order i j less x u atX (where_ ▸ atX)
    rw [where_] at loop
    exact (Nat.lt_irrefl _ loop).elim
  · obtain ⟨u,where_,_⟩ := (holds ..).mp (nested right left sub _ (allR y))
    have loop := data.order i j less u y (where_ ▸ atY) atY
    rw [where_] at loop
    exact (Nat.lt_irrefl _ loop).elim
  · exact fun a b => strictly (allL a) (allR b) ahead
  · exact (Nat.lt_asymm (data.order i j less x y atX atY) (strictly (allR y) (allL x) back)).elim

theorem cut (f : Frame w) (p : Route w t u) (q : Route w t v)
    (order : ∀x y,rank (embed p x)<rank (embed q y)) (a : Site u→Cut ℝ) (b : Site v→Cut ℝ)
    (below : ∀x,(a x).Included f.slice.rightCut) (above : ∀y,(lowerCut f.slice.lower).Included (b y))
    (bounds : (lowerCut f.slice.lower).Included f.slice.rightCut) (z : Site t) :
    (lift f p a z).Included (lift f q b z) := by
  have sep (x : Site u) (y : Site v) := order x y
  rcases NativeCappedRouteCuts.location f p a z with ⟨x,rfl⟩|⟨early,left⟩|⟨late,left⟩
  · rw [NativeCappedRouteCuts.local_]
    rcases NativeCappedRouteCuts.location f q b (embed p x) with ⟨y,eq⟩|⟨_,right⟩|⟨bad,_⟩
    · exact (Nat.lt_irrefl _ (eq ▸ sep x y)).elim
    · rw [right];exact below x
    · have h := sep x (MarkTree.root v)
      rw [position q] at h
      have cap := OrderedCuts.rank_lt (MarkTree.root v)
      omega
  · rw [left]
    rcases NativeCappedRouteCuts.location f q b z with ⟨y,eq⟩|⟨_,right⟩|⟨bad,_⟩
    · have h := sep (MarkTree.root u) y
      rw [eq,position] at h
      omega
    · rw [right];exact Cut.inc_refl _
    · have h := sep (MarkTree.root u) (MarkTree.root v)
      rw [position,position] at h
      have cap := OrderedCuts.rank_lt (MarkTree.root v)
      omega
  · rw [left]
    rcases NativeCappedRouteCuts.location f q b z with ⟨y,rfl⟩|⟨_,right⟩|⟨_,right⟩
    · rw [NativeCappedRouteCuts.local_];exact above y
    · rw [right];exact bounds
    · rw [right];exact Cut.inc_refl _

end UndirectedSSSP.NativeCappedRouteOrder
