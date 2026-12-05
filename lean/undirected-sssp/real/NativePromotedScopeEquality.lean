import NativePromotedMemoryJobs

/-! Within a shared sparse body, promotion preserves both equality
and inequality of the registered container IDs. Thus the old
coalescence branch of a nonreset operation still uses the same
promoted front/rear group, and its unequal branch stays free. -/
noncomputable section
namespace UndirectedSSSP.NativePromotedScopeEquality
open NativeCappedForest (ClockTree)
open AffordablePlacement (Container highest front)
open NativePromotedBodyTargets (host)
open NativeVirtualTree (View)
open MarkTree (Site)
variable {t : ClockTree}

private theorem extent (c d : Container t) (same : ∀x : Site t,c.Holds x ↔ d.Holds x) : c=d := by
  induction t with
  | vertex => cases c;cases d;rfl
  | join l w r il ir =>
    cases c with
    | here =>
      cases d with
      | here => rfl
      | left d => exact False.elim ((same (.right (MarkTree.root r))).mp trivial)
      | right d => exact False.elim ((same (.left (MarkTree.root l))).mp trivial)
    | left c =>
      cases d with
      | here => exact False.elim ((same (.right (MarkTree.root r))).mpr trivial)
      | left d => exact congrArg Container.left (il c d (fun x => same (.left x)))
      | right d =>
        obtain ⟨x,inside⟩ := NativeMemoryVirtualRoster.contains c
        exact False.elim ((same (.left x)).mp inside)
    | right c =>
      cases d with
      | here => exact False.elim ((same (.left (MarkTree.root l))).mpr trivial)
      | left d =>
        obtain ⟨x,inside⟩ := NativeMemoryVirtualRoster.contains c
        exact False.elim ((same (.right x)).mp inside)
      | right d => exact congrArg Container.right (ir c d (fun x => same (.right x)))

theorem exact_ (v : View t) (ord : BarrierOrder.HeightOrdered t) (x y : Site v.tree) (a b : ℝ)
    (nnA : 0≤a) (nnB : 0≤b) : host v a x=host v b y ↔ highest a x=highest b y := by
  constructor
  · intro same
    apply extent
    intro z
    rw [←NativePromotedBodyTargets.visible v ord a nnA x z,←NativePromotedBodyTargets.visible v ord b nnB y z,same]
  · exact congrArg (fun c => NativePlateauHosts.promote (v.node c))

theorem key (v : View t) (ord : BarrierOrder.HeightOrdered t) (x y : Site v.tree) (a b : ℝ)
    (nnA : 0≤a) (nnB : 0≤b) : front (host v a x)=front (host v b y) ↔
      front (v.node (highest a x))=front (v.node (highest b y)) := by
  have inject : Function.Injective v.node := by
    intro c d same
    exact extent c d fun z => (v.holds c z).symm.trans (same ▸ v.holds d z)
  rw [NativeMemoryVirtualRoster.front_injective.eq_iff,NativeMemoryVirtualRoster.front_injective.eq_iff,inject.eq_iff]
  exact exact_ v ord x y a b nnA nnB

end UndirectedSSSP.NativePromotedScopeEquality
