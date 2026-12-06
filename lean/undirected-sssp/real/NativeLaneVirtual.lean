import NativeLaneGeometry

/-! A single occupied body/root view controls the actual expanded
memory-lane banks. The rank used to resolve equal first or last
groups comes from the finished physical tree, after all expansions. -/

noncomputable section
set_option maxHeartbeats 1200000
namespace UndirectedSSSP.NativeLaneVirtual
open NativeCappedForest (ClockTree)
open NativeRegularExtremes (Frame)
open NativeLaneGeometry (address physical)
open NativePhysicalExtremes (Position)
open NativeBodyExtremes (pos)
open NativeVirtualTree (View)
open MarkTree (Site)
open CompleteNativeGrid (PositiveWidths)
open OrderedCuts (Hierarchy rank)
open AffordablePlacement (Address Role place highest Container)
open BarrierOrder (HeightOrdered)
open ProxyCalendar.ObservedForest (barrier)
open IndexedAffordablePlacement (Cache)
variable {t : ClockTree} {ν : ℝ}
variable (f : Frame (NativeLaneAnchors.tree ν t)) (v : View t)

def ranked (ord : HeightOrdered t) (r : Role v.tree) (cache : Cache r.anchor) (i : Fin 16) : Role v.tree :=
  {r with rank := rank (physical f (pos v ord r cache) i)}

private theorem addr_ext {a b : Address t} (hc : a.container=b.container) (hs : a.slot=b.slot) (hr : a.rank=b.rank) : a=b := by
  obtain ⟨_,_,_,_⟩ := a
  obtain ⟨_,_,_,_⟩ := b
  cases hc; cases hs; cases hr; rfl

theorem aligned (ord : HeightOrdered t) (r : Role v.tree) (cache : Cache r.anchor) (i : Fin 16) :
    address f (pos v ord r cache) i=v.address (place (ranked f v ord r cache i)) := by
  let old := NativeScopedPlacements.assemble t []
  have orig := NativeBodyExtremes.aligned old v ord r cache
  apply addr_ext
  · have atContainer := congrArg Address.container orig
    simpa [address,ranked,NativePhysicalExtremes.address,View.address,NativeBodyExtremes.ranked] using atContainer
  · have atTick := congrArg Address.slot orig
    cases dir : r.atFront <;> simpa [address,ranked,NativePhysicalExtremes.address,View.address,NativeBodyExtremes.ranked,
      place,dir,Address.first,Address.last] using atTick
  · cases dir : r.atFront <;> simp [address,ranked,View.address,place,dir,Address.first,Address.last]

theorem source (ord : HeightOrdered t) (r : Role v.tree) (a : Cache r.anchor) :
    NativeScopedPlacements.anchor (pos v ord r a)=v.site r.anchor :=
  NativeScopedPlacements.moved_anchor ..

/-- A long or resetting original edge between distinct old numbered
endpoints pays at most its original obstacle and both chosen budgets. -/
theorem paid (np : 0<ν) (widths : PositiveWidths t) (shape : Hierarchy t)
    (x y : Role v.tree) (a : Cache x.anchor) (b : Cache y.anchor) (i j : Fin 16)
    (hx : 0≤x.budget) (hy : 0≤y.budget) (apart : v.site x.anchor≠v.site y.anchor) :
    let ord := NativeBodyExtremes.ordered shape widths
    barrier (physical f (pos v ord x a) i) (physical f (pos v ord y b) j)≤
      max (barrier (v.site x.anchor) (v.site y.anchor)) (max x.budget y.budget) := by
  intro ord
  have original : NativeScopedPlacements.anchor (pos v ord x a)≠NativeScopedPlacements.anchor (pos v ord y b) := by
    rwa [source,source]
  have direct := NativeLaneGeometry.distinct f np widths shape (pos v ord x a) (pos v ord y b) i j original
  rw [aligned f v ord x a i,aligned f v ord y b j,v.moved_barrier] at direct
  rw [v.barrier_eq]
  exact direct.trans (AffordablePlacement.place_bound (v.ordered ord).1
    (ranked f v ord x a i) (ranked f v ord y b j) hx hy)

private theorem forward (np : 0<ν) (widths : PositiveWidths t) (ord : HeightOrdered t)
    (x y : Role v.tree) (a : Cache x.anchor) (b : Cache y.anchor) (i j : Fin 16)
    (before : (place (ranked f v ord x a i)).Before (place (ranked f v ord y b j))) :
    barrier (physical f (pos v ord x a) i) (physical f (pos v ord y b) j)≤0 := by
  apply NativeLaneGeometry.forward f np widths
  rw [aligned f v ord x a i,aligned f v ord y b j]
  exact (v.address_before ..).mpr before

theorem passive (np : 0<ν) (widths : PositiveWidths t) (ord : HeightOrdered t)
    (x y : Role v.tree) (a : Cache x.anchor) (b : Cache y.anchor) (i j : Fin 16)
    (first : x.atFront=false) (last : y.atFront=false) (mono : x.budget≤y.budget)
    (legal : barrier (v.site x.anchor) (v.site y.anchor)≤y.budget)
    (different : highest x.budget x.anchor≠highest y.budget y.anchor) :
    barrier (physical f (pos v ord x a) i) (physical f (pos v ord y b) j)≤0 := by
  apply forward f v np widths ord x y a b i j
  simp only [place,ranked,first,last,Bool.false_eq_true,ite_false]
  rw [v.barrier_eq] at legal
  exact AffordablePlacement.passive_forward _ _ mono legal different _ _

theorem active (np : 0<ν) (widths : PositiveWidths t) (ord : HeightOrdered t)
    (x y : Role v.tree) (a : Cache x.anchor) (b : Cache y.anchor) (i j : Fin 16)
    (first : x.atFront=true) (last : y.atFront=true) (mono : y.budget≤x.budget)
    (legal : barrier (v.site x.anchor) (v.site y.anchor)≤x.budget)
    (different : highest x.budget x.anchor≠highest y.budget y.anchor) :
    barrier (physical f (pos v ord x a) i) (physical f (pos v ord y b) j)≤0 := by
  apply forward f v np widths ord x y a b i j
  simp only [place,ranked,first,last,ite_true]
  rw [v.barrier_eq] at legal
  exact AffordablePlacement.active_forward _ _ mono legal different _ _

/-- The real H can choose a different compatible container from the
active proof's terminal memory. It still succeeds every first-group
observer in a distinct source container on a nonreset edge. -/
theorem terminal (np : 0<ν) (widths : PositiveWidths t) (ord : HeightOrdered t)
    (x y : Role v.tree) (a : Cache x.anchor) (b : Cache y.anchor) (i j : Fin 16)
    (first : x.atFront=true) (last : y.atFront=false) {proofBudget : ℝ} (mono : proofBudget≤x.budget)
    (legal : barrier (v.site x.anchor) (v.site y.anchor)≤x.budget)
    (different : highest x.budget x.anchor≠highest proofBudget y.anchor) :
    barrier (physical f (pos v ord x a) i) (physical f (pos v ord y b) j)≤0 := by
  apply forward f v np widths ord x y a b i j
  simp only [place,ranked,first,last,ite_true,Bool.false_eq_true,ite_false]
  rw [v.barrier_eq] at legal
  exact (AffordablePlacement.active_fixed_or_terminal _ _ mono legal different _ (AffordablePlacement.highest_holds _ _)
    _ _).2

end UndirectedSSSP.NativeLaneVirtual
