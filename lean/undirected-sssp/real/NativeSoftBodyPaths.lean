import NativeCappedPatchedPaths
import NativeCompressedHooks

/-! Restrict an actual physical invocation path to a registered body.
Every retained fork reads the original cell, including its open or
closed right endpoint. Unary connectors disappear without changing
the cuts observed by any registered passive ticket. -/
noncomputable section
namespace UndirectedSSSP.NativeSoftBodyPaths
open NativeVirtualTree (View)
open NativeCutPatches (Path Index Width)
open MarkTree (Site)
local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock

def restrict : {tree : MarkTree.Tree ℝ} → (v : View tree) → Path tree → Option (Path v.tree)
  | _,.leaf _,.leaf m cut => some (.leaf m cut)
  | _,.left v,.left _ _ _ child => restrict v child
  | _,.left _,.right .. => none
  | _,.right _,.left .. => none
  | _,.right v,.right _ _ _ child => restrict v child
  | _,.fork a _b,.left f _ _ child =>
    (restrict a child).map (Path.left f ⟨_,rfl⟩ ⟨_,rfl⟩)
  | _,.fork _a b,.right f _ _ child =>
    (restrict b child).map (Path.right f ⟨_,rfl⟩ ⟨_,rfl⟩)

theorem retained {g : MarkTree.Tree ℝ} (v : View g) (p : Path g) (x : Site v.tree) (named : p.site=v.site x) :
    ∃kept,restrict v p=some kept ∧ kept.site=x ∧ ∀y,kept.cuts y=p.cuts (v.site y) := by
  induction v with
  | leaf m => cases p;cases x;exact ⟨_,rfl,rfl,fun _ => rfl⟩
  | left v ih => cases p with
    | left _ _ _ p =>
      obtain ⟨keep,eq,hits,cut⟩ := ih p x (Site.left.inj named)
      exact ⟨keep,eq,hits,cut⟩
    | right => contradiction
  | right v ih => cases p with
    | left => contradiction
    | right _ _ _ p =>
      obtain ⟨keep,eq,hits,cut⟩ := ih p x (Site.right.inj named)
      exact ⟨keep,eq,hits,cut⟩
  | fork a b ihA ihB =>
      cases p with
      | left f _ _ p =>
        cases x with
        | right => contradiction
        | left x =>
          obtain ⟨keep,eq,hits,cut⟩ := ihA p x (Site.left.inj named)
          refine ⟨.left f ⟨_,rfl⟩ ⟨_,rfl⟩ keep,by change (restrict a p).map _=some _;rw [eq];rfl,congrArg Site.left hits,?_⟩
          intro y;cases y with
          | left t => exact cut t
          | right => rfl
      | right f _ _ p =>
        cases x with
        | left => contradiction
        | right x =>
          obtain ⟨keep,eq,hits,cut⟩ := ihB p x (Site.right.inj named)
          refine ⟨.right f ⟨_,rfl⟩ ⟨_,rfl⟩ keep,by change (restrict b p).map _=some _;rw [eq];rfl,congrArg Site.right hits,?_⟩
          intro y;cases y with
          | left => rfl
          | right t => exact cut t

theorem callback {g : MarkTree.Tree ℝ} (v : View g) (pos : NativeCappedPatchedPaths.Position g (.vertex m))
    (last : NativeCuts.Cut ℝ) (x : Site v.tree) (observer : pos.native.embed (.vertex m)=v.site x) :
    ∃kept,restrict v (NativeCappedPatchedPaths.leaf pos last)=some kept ∧ kept.site=x ∧
      ∀y,kept.cuts y=pos.native.lift (fun _ => last) (v.site y) := by
  obtain ⟨kept,eq,hit,cuts⟩ := retained v _ x ((NativeCappedPatchedPaths.leaf_site pos last).trans observer)
  exact ⟨kept,eq,hit,fun y => (cuts y).trans (congrFun (NativeCappedPatchedPaths.leaf_cuts pos last) _)⟩

end UndirectedSSSP.NativeSoftBodyPaths
