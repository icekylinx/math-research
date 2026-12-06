import NativeMemoryTerminalBanks

/-! Compare a ticket and callback that share an old numbered base even if
they choose opposite endpoints of their own affordable containers. -/
noncomputable section
set_option maxHeartbeats 1800000
set_option quotPrecheck false
namespace UndirectedSSSP.NativeMemorySameBase
open scoped NNReal
open NativeCappedForest (ClockTree)
open NativeRegularExtremes (Frame)
open NativeLanePointers (Pointer origin placed)
open NativeLaneGeometry (address physical)
open NativeLaneAnchors (tree)
open NativeScopedPlacements (anchor)
open NativeOldRegistration (test base)
open OrderedCuts (Location Hierarchy)
open CompleteNativeGrid (PositiveWidths)
open ProxyCalendar.ObservedForest (barrier)
open MarkTree (Site)

private theorem diagonal {t : ClockTree} (x : Site t) : barrier x x=0 := by
  induction x <;> simp_all [barrier]

theorem pair {ts : Nat→ClockTree} {ν : ℝ} (hp : 0<ν) (f : ∀i,Frame (tree ν (ts i))) (x y : Pointer ts)
    (same : origin x=origin y) (widths : PositiveWidths (ts x.root)) (shape : Hierarchy (ts x.root))
    (cap : ℝ) (low : 0≤cap) (hx : x.position.container.height≤cap) (hy : y.position.container.height≤cap) :
    test (max ν cap) (placed f x) (placed f y)=true := by
  obtain ⟨i,x,k⟩ := x
  obtain ⟨j,y,l⟩ := y
  have roots : i=j := congrArg Location.tree same
  subst j
  have equal : anchor x=anchor y := by
    change (Location.mk i (anchor x):Location ts)=⟨i,anchor y⟩ at same
    exact eq_of_heq (Location.mk.inj same).2
  let ord := NativeBodyExtremes.ordered shape widths
  have paid := NativeLaneGeometry.all (f i) hp widths shape x y k l
  have bound := AffordablePlacement.moved_bound ord (anchor x) (anchor y) (address (f i) x k) (address (f i) y l)
    (NativeEndpointMotion.holds x) (NativeEndpointMotion.holds y)
  rw [equal,diagonal] at bound
  have inner : max (0:ℝ) (max x.container.height y.container.height)≤cap := max_le low (max_le hx hy)
  change (if h : i=i then _ else _)=true
  rw [dite_eq_left rfl]
  apply (NativeOldRegistration.localTest_barrier (hp.le.trans (le_max_left ν cap)) ..).mpr
  exact paid.trans (max_le ((bound.trans inner).trans (le_max_right ..)) (le_max_left ..))

open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (Parameters geometry)
open NativeMemoryJobs (Forest Handle roster clock start)
open NativeMemoryRegistration (micro)
open NativeMemoryOperating (pointer)
open NativeBodyMemory (radius)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s}
  (q : mask.Quotient) (p : Parameters) (D : Forest q.addresses.size)
local notation "G" => geometry q p

theorem actual (δ ε : ℝ) (ep : 0≤ε) (a b : Handle q D) (listed : a∈roster q p D)
    (role : base a.role=base b.role) (slot : NativeMemoryCopies.old a.slot=NativeMemoryCopies.old b.slot) :
    test (max (micro q) (2*ε*radius G a.site)) (clock q p D δ ε (micro q) a) (clock q p D δ ε (micro q) b)=true := by
  let i := (start q p D δ a).tree
  have valid := NativeMemoryJobs.root_valid q p D δ a ((NativeMemoryJobs.roster_exact q p D a).mp listed).2
  let root : Fin D.count := ⟨i,valid⟩
  have same := NativeMemoryTerminalBanks.old_base q p D δ a b role slot
  have sites : a.site=b.site := (congrArg NativeRoles.Address.site role : (base a.role).site=(base b.role).site)
  have radii : radius G a.site=radius G b.site := congrArg (radius G) sites
  apply pair (NativeMemoryRegistration.micro_positive q) (NativeMemoryJobs.frames q p D δ ε (micro q))
    (pointer q p D δ ε a) (pointer q p D δ ε b)
  · rwa [NativeMemoryOperating.origin_eq,NativeMemoryOperating.origin_eq]
  · exact (NativeMemoryJobs.first q p D δ i).positive (D.positive root)
  · exact (NativeMemoryJobs.first q p D δ i).ordered (D.shapes root)
  · exact mul_nonneg (by linarith) (NNReal.coe_nonneg _)
  · exact NativeMemoryOperating.allowance q p D δ ε ep a
  · rw [radii]; exact NativeMemoryOperating.allowance q p D δ ε ep b

end UndirectedSSSP.NativeMemorySameBase
