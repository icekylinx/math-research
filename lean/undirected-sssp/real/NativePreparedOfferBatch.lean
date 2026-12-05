import NativeAssignedPairMinimum
import NativeRetimeMixedService

/-! All real copies buy their installed roads in one integer-pair join. The
two dense key ranges are the actual handle universe. Equal-cost bids may
select either certified path, and every request retains its own result cell. -/
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1600000
namespace UndirectedSSSP.NativePreparedOfferBatch
open scoped NNReal
open NativeRetimeMixedService (Offer adjacent buckets)
open NativeCertificateRouter (Quote)
open NativeClockGaps (Anchors)
open NativeCopiedRows (Copy)
open OriginalOutput (Graph)
variable {n c : Nat} {V I : Type*} {G : Graph V ℝ≥0 I} {pts : Anchors (Copy n c) V}
local notation "H" => Copy n c
local notation "O" => Offer G pts

def key (bid : O) := (bid.src.index,bid.dst.index)
def price (bid : O) := bid.road.amount

private theorem matched (x y : H) (old : Quote G pts x y) (bid : O) (left : bid.src=x) (right : bid.dst=y) :
    (NativeRetimeMixedService.compare x y old bid).amount=min old.amount bid.road.amount := by
  unfold NativeRetimeMixedService.compare
  simp only [dite_eq_left left,dite_eq_left right]
  split
  · rename_i less
    exact (min_eq_right less.le).symm
  · rename_i large
    exact (min_eq_left (le_of_not_gt large)).symm

private theorem foldFloor (x y : H) (floor : ℝ≥0) (stock : List O) (old : Quote G pts x y)
    (first : floor≤old.amount) (all : ∀bid∈stock,bid.src=x → bid.dst=y → floor≤bid.road.amount) :
    floor≤(stock.foldl (NativeRetimeMixedService.compare x y) old).amount := by
  induction stock generalizing old with
  | nil => exact first
  | cons a xs ih =>
    apply ih (NativeRetimeMixedService.compare x y old a) _ (fun bid seen => all bid (List.mem_cons_of_mem _ seen))
    by_cases h : a.src=x
    · by_cases k : a.dst=y
      · rw [matched x y old a h k]
        exact le_min first (all a List.mem_cons_self h k)
      · simpa only [NativeRetimeMixedService.compare,dite_eq_left h,dite_eq_right k] using first
    · simpa only [NativeRetimeMixedService.compare,dite_eq_right h] using first

variable (base : ∀x y : Copy n c,Quote G pts x y) (stock : List (Offer G pts))

private theorem floor (x y : H) (other : x≠y) (v : ℝ≥0) (first : v≤(base x y).amount)
    (lower : ∀bid∈stock,bid.src=x → bid.dst=y → v≤bid.road.amount) :
    v≤(adjacent base (buckets stock) x y).amount := by
  unfold NativeRetimeMixedService.adjacent
  rw [dite_eq_right other]
  apply foldFloor x y v _ _ first
  intro bid held
  rw [buckets,BusinessIndex.bucketed_at] at held
  exact lower bid (List.mem_filter.mp held).1

def choose (x y : H) (saved : Option O) : Quote G pts x y :=
  if same : x=y then
    ⟨0,by subst y;exact ⟨NativeCertificateTrace.stationary x,by simp⟩⟩
  else match saved with
    | none => base x y
    | some bid => NativeRetimeMixedService.compare x y (base x y) bid

variable {k : Nat} (pairs : Vector (Copy n c × Copy n c) k)
def asks := pairs.map fun v => (v.1.index,v.2.index)
def roads : (i : Fin k)→Quote G pts (pairs.get i).1 (pairs.get i).2 :=
  let bought := NativeAssignedPairMinimum.build (key (pts:=pts)) price (asks pairs) stock
  fun i => choose base (pairs.get i).1 (pairs.get i).2 (bought.get i)

theorem agrees (i : Fin k) :
    (roads base stock pairs i).amount=(adjacent base (buckets stock) (pairs.get i).1 (pairs.get i).2).amount := by
  let x := (pairs.get i).1
  let y := (pairs.get i).2
  let tab := NativeAssignedPairMinimum.build (key (pts:=pts)) price (asks pairs) stock
  change (choose base x y (tab.get i)).amount=(adjacent base (buckets stock) x y).amount
  by_cases same : x=y
  · simp only [choose,adjacent,dite_eq_left same] <;> rfl
  have ask : (asks pairs).get i=(x.index,y.index) := Vector.getElem_map ..
  by_cases seen : ∃b∈stock,key b=(asks pairs).get i
  · obtain ⟨b,hb,kb⟩ := seen
    obtain ⟨win,held,coords,hit,lower⟩ := NativeAssignedPairMinimum.purchase (key (pts:=pts)) price
      (asks pairs) stock i b hb kb
    change tab.get i=some win at hit
    have l : win.src=x := Copy.index_injective (congrArg Prod.fst (coords.trans ask))
    have r : win.dst=y := Copy.index_injective (congrArg Prod.snd (coords.trans ask))
    rw [choose.eq_def,dite_eq_right same,hit,matched x y (base x y) win l r]
    apply le_antisymm
    · apply floor base stock x y same _ (min_le_left _ _)
      intro v hv vx vy
      apply (min_le_right _ _).trans
      apply lower v hv
      rw [ask]
      exact Prod.ext (congrArg Copy.index vx) (congrArg Copy.index vy)
    · apply le_min (NativeRetimeMixedService.cheaper ..)
      have purchased := NativeRetimeMixedService.purchased base stock win held
      exact (congrArg₂ (fun a b => (adjacent base (buckets stock) a b).amount) l.symm r.symm).le.trans purchased
  · have missing (bid : O) (held : bid∈stock) : key bid≠(asks pairs).get i := fun equal => seen ⟨bid,held,equal⟩
    have hit : tab.get i=none := NativeAssignedPairMinimum.absent (key (pts:=pts)) price (asks pairs) stock i missing
    rw [choose.eq_def,dite_eq_right same,hit]
    apply le_antisymm _ (NativeRetimeMixedService.cheaper ..)
    apply floor base stock x y same _ le_rfl
    intro bid held l r
    apply False.elim (missing bid held _)
    rw [ask]
    exact Prod.ext (congrArg Copy.index l) (congrArg Copy.index r)

theorem work : NativeAssignedPairMinimum.work (key (pts:=pts)) price (asks pairs) stock≤
    2*(8*n*c)+k+9*(stock.length+k) := by
  simpa only [two_mul] using NativeAssignedPairMinimum.bound (key (pts:=pts)) price (asks pairs) stock

end UndirectedSSSP.NativePreparedOfferBatch
