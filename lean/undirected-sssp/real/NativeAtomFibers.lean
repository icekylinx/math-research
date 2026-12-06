import NativeAtomRoot
import NativeClockProjection
import NativeCappedClock

/-! Relate the stored capped port vector to the original numbered
selected component. All equality transports are proof-only; the runtime
continues to read the one cached address vector. -/
noncomputable section
namespace UndirectedSSSP.NativeAtomFibers
open scoped NNReal
open NativeAtomClock (Compiled)
open NativeAtomPorts (Atom)
open NativeRoles (Address)
open NativeAtomMerges (project)
open MarkTree (Site)
variable {n m k q : Nat} {s : Fin n} {es : OriginalMarks.Original n m}
    {p : OriginalMarks.Prepared es s k} {g : HardeningPipeline.Geometry es p}
    {ports : Fin q→Address n} {K factor : ℝ≥0}
    {one : 1≤K} {ε cap : ℝ≥0} {a : Atom g ports K factor}
set_option maxHeartbeats 1500000

theorem transport {l r : MarkTree.Tree ℝ} (eq : l=r) (x : Site l) :
    HEq (project (eq ▸ x)) (project x) := by cases eq;rfl

theorem projected (c : Compiled one ε cap a) (i : Fin q) :
    HEq (project (NativeAtomRoot.site c.cache i)) (c.addresses.get i) :=
  (transport (NativeAtomRoot.erased c.cache) (c.cache.site i)).trans
    ((c.cache.address i).trans (c.addresses_exact i).symm)

theorem same (c : Compiled one ε cap a) (i j : Fin q)
    (equal : c.addresses.get i=c.addresses.get j) :
    project (NativeAtomRoot.site c.cache i)=project (NativeAtomRoot.site c.cache j) :=
  eq_of_heq ((projected c i).trans ((heq_of_eq equal).trans (projected c j).symm))

theorem clipped (c : Compiled one ε cap a) (fl : 1≤factor) (positive : 0<cap) (i j : Fin q)
    (equal : (NativeCappedClock.build c fl).addresses.get i=(NativeCappedClock.build c fl).addresses.get j) :
    project (NativeAtomRoot.site c.cache i)=project (NativeAtomRoot.site c.cache j) := by
  have atSlot (v : Fin q) : (NativeCappedClock.build c fl).addresses.get v=
      project (NativeCappedForest.capSite (cap:ℝ) (c.addresses.get v)) := Vector.getElem_map _ v.isLt
  rw [atSlot,atSlot] at equal
  exact same c i j (NativeClockProjection.clipped c.positive cap (by exact_mod_cast positive) _ _ equal)

end UndirectedSSSP.NativeAtomFibers
