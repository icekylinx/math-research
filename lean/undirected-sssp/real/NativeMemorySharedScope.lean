import NativeMemorySameBase
import NativeMemoryActiveObserver
import NativePassiveContainers

/-! In a shared active container, any resident first-group callback can
replace the named sentinel in both comparisons used for catch-up. The
passive receipt and its named sentinel start at the same old base. -/
noncomputable section
namespace UndirectedSSSP.NativeMemorySharedScope
open scoped NNReal
open NativeCappedForest (ClockTree)
open AffordablePlacement (Container joiningUnit movedBarrier front)
open NativeRegularExtremes (Frame)
open NativeLaneGeometry (address physical)
open NativeLaneAnchors (tree)
open NativeLanePointers (Pointer placed origin)
open NativeScopedPlacements (anchor)
open NativePhysicalExtremes (Position)
open NativeOldRegistration (test base)
open CompleteNativeGrid (PositiveWidths)
open OrderedCuts (Hierarchy Location)
open MarkTree (Site)

theorem joint {t : ClockTree} (p q : Container t) (x : Site t) (left : p.Holds x) (right : q.Holds x) :
    joiningUnit p q≤max p.height q.height := by
  induction t with
  | vertex b => cases p;cases q;exact le_max_left _ _
  | join l w r il ir =>
    cases p with
    | here => cases q <;> exact le_max_left _ _
    | left p => cases q with
      | here => exact le_max_right _ _
      | left q => cases x with | left x => exact il p q x left right | right x => contradiction
      | right q => cases x <;> contradiction
    | right p => cases q with
      | here => exact le_max_right _ _
      | left q => cases x <;> contradiction
      | right q => cases x with | left x => contradiction | right x => exact ir p q x left right

theorem local_ {t : ClockTree} {ν cap : ℝ} (f : Frame (tree ν t)) (np : 0<ν) (widths : PositiveWidths t)
    (shape : Hierarchy t) (p q : Position t) (i j : Fin 16) (nonnegative : 0≤cap) (units : joiningUnit p.container q.container≤cap) :
    NativeOldRegistration.localTest (max ν cap) (physical f p i) (physical f q j)=true := by
  have charge := NativeLaneGeometry.all f np widths shape p q i j
  apply (NativeOldRegistration.localTest_barrier (np.le.trans (le_max_left ..)) _ _).mpr
  apply charge.trans (max_le _ (le_max_left ..))
  apply le_trans _ (le_max_right ν cap)
  unfold movedBarrier
  split
  · exact nonnegative
  · exact units

theorem pair {trees : Nat→ClockTree} {ν cap : ℝ} (f : ∀i,Frame (tree ν (trees i))) (np : 0<ν)
    (x c y : Pointer trees) (widths : PositiveWidths (trees x.root)) (shape : Hierarchy (trees x.root))
    (same : origin x=origin y) (home : c.root=y.root) (scope : front c.position.container=front y.position.container)
    (nonneg : 0≤cap) (pass : x.position.container.height≤cap) (real : y.position.container.height≤cap) :
    test (max ν cap) (placed f x) (placed f c)=true ∧ test (max ν cap) (placed f c) (placed f y)=true := by
  obtain ⟨i,x,k⟩ := x;obtain ⟨a,c,n⟩ := c;obtain ⟨b,y,l⟩ := y
  change a=b at home;subst b
  have roots : i=a := congrArg Location.tree same
  subst a
  have equal : anchor x=anchor y := by
    change (Location.mk i (anchor x):Location trees)=⟨i,anchor y⟩ at same
    exact eq_of_heq (Location.mk.inj same).2
  have group : c.container=y.container := NativePassiveContainers.front_injective scope
  have first := joint x.container y.container (anchor x) (NativeEndpointMotion.holds x) (equal ▸ NativeEndpointMotion.holds y)
  have second := joint y.container y.container (anchor y) (NativeEndpointMotion.holds y) (NativeEndpointMotion.holds y)
  constructor
  · change (if h : i=i then _ else _)=true
    rw [dite_eq_left rfl]
    exact local_ (f i) np widths shape x c k n nonneg (by rw [group];exact first.trans (max_le pass real))
  · change (if h : i=i then _ else _)=true
    rw [dite_eq_left rfl]
    exact local_ (f i) np widths shape c y n l nonneg (by rw [group];exact second.trans (max_le real real))

open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (Parameters geometry)
open NativeMemoryJobs (Forest Handle roster scope)
open NativeMemoryOperating (pointer)
open NativeMemoryRegistration (micro)
open NativeBodyMemory (radius)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s}
  (q : mask.Quotient) (p : Parameters) (D : Forest q.addresses.size) (δ ε : ℝ)
local notation "G" => geometry q p
local notation "clock" => NativeMemoryJobs.clock q p D δ ε (micro q)

theorem actual (ep : 0≤ε) (x c y : Handle q D) (listed : x∈roster q p D)
    (roles : base x.role=base y.role) (slot : NativeMemoryCopies.old x.slot=NativeMemoryCopies.old y.slot)
    (home : (clock c).tree=(clock y).tree) (shared : scope q p D δ ε c=scope q p D δ ε y) :
    let fee := max (micro q) (2*ε*radius G y.site)
    test fee (clock x) (clock c)=true ∧ test fee (clock c) (clock y)=true := by
  have root := NativeMemoryJobs.root_valid q p D δ x ((NativeMemoryJobs.roster_exact q p D _).mp listed).2
  let i : Fin D.count := ⟨_,root⟩
  have sites : x.site=y.site := (congrArg NativeRoles.Address.site roles : (base x.role).site=(base y.role).site)
  have left := NativeMemoryOperating.allowance q p D δ ε ep x
  rw [sites] at left
  apply pair (NativeMemoryJobs.frames q p D δ ε (micro q)) (NativeMemoryRegistration.micro_positive q)
    (pointer q p D δ ε x) (pointer q p D δ ε c) (pointer q p D δ ε y)
    ((NativeMemoryJobs.first q p D δ i.val).positive (D.positive i)) ((NativeMemoryJobs.first q p D δ i.val).ordered (D.shapes i))
  · rw [NativeMemoryOperating.origin_eq,NativeMemoryOperating.origin_eq]
    exact NativeMemoryTerminalBanks.old_base q p D δ x y roles slot
  · exact home
  · exact shared
  · exact mul_nonneg (by linarith) (NNReal.coe_nonneg _)
  · exact left
  · exact NativeMemoryOperating.allowance q p D δ ε ep y

end UndirectedSSSP.NativeMemorySharedScope
