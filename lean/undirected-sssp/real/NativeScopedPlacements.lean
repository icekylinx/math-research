import NativePhysicalExtremes
import NativeExtremeGroups

/-! Allocate the actual physical groups requested by several body/root
virtual trees in their one shared clock tree. Positions are directed by
their supplied real ancestor, so a suppressed virtual ancestor never
allocates a spurious callback in a different group. -/

noncomputable section
set_option maxHeartbeats 1000000
namespace UndirectedSSSP.NativeScopedPlacements
open NativePhysicalExtremes (Position site)
open NativeRegularExtremes (Frame)
open NativeExtremeGroups (group group_size group_unique)
open NativeCappedForest (ClockTree)
open MarkTree (Site)
open OrderedCuts (rank)

def anchor : {t : ClockTree} → Position t → Site t
  | _, .original m => .vertex m
  | _, .first x | _, .last x => x
  | _, .left p => .left (anchor p)
  | _, .right p => .right (anchor p)

theorem old_anchor {t : ClockTree} (x : Site t) : anchor (NativePhysicalExtremes.fixed x)=x := by
  induction x with
  | vertex => rfl
  | left x ih => exact congrArg Site.left ih
  | right x ih => exact congrArg Site.right ih

theorem moved_anchor {t : ClockTree} (front : Bool) (c : AffordablePlacement.Container t) (x : Site t) (h : c.Holds x) :
    anchor (NativePhysicalExtremes.extreme front c x h)=x := by
  induction c with
  | here => cases front <;> rfl
  | left c ih =>
    cases x with
    | left x => exact congrArg Site.left (ih x h)
    | right _ => exact False.elim h
  | right c ih =>
    cases x with
    | right x => exact congrArg Site.right (ih x h)
    | left _ => exact False.elim h

private def fronts {l r : ClockTree} {w : ℝ} : Position (.join l w r) → Option (Site (.join l w r))
  | .first x => some x
  | _ => none

private def backs {l r : ClockTree} {w : ℝ} : Position (.join l w r) → Option (Site (.join l w r))
  | .last x => some x
  | _ => none

private def lefts {l r : ClockTree} {w : ℝ} : Position (.join l w r) → Option (Position l)
  | .left p => some p
  | _ => none

private def rights {l r : ClockTree} {w : ℝ} : Position (.join l w r) → Option (Position r)
  | .right p => some p
  | _ => none

def assemble : (t : ClockTree) → List (Position t) → Frame t
  | .vertex m,_ => .leaf m
  | .join l w r,xs => .fork w (group _ w (xs.filterMap fronts)) (group _ w (xs.filterMap backs))
    (assemble l (xs.filterMap lefts)) (assemble r (xs.filterMap rights))

private theorem partition {l r : ClockTree} {w : ℝ} (xs : List (Position (.join l w r))) :
    (xs.filterMap fronts).length + (xs.filterMap backs).length+
      (xs.filterMap lefts).length+(xs.filterMap rights).length=xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    let a := (xs.filterMap fronts).length
    let b := (xs.filterMap backs).length
    let l := (xs.filterMap lefts).length
    let r := (xs.filterMap rights).length
    change a+b+l+r=xs.length at ih
    cases x with
    | first x => change a+1+b+l+r=xs.length+1; omega
    | last x => change a+(b+1)+l+r=xs.length+1; omega
    | left p => change a+b+(l+1)+r=xs.length+1; omega
    | right p => change a+b+l+(r+1)=xs.length+1; omega

theorem population (t : ClockTree) (xs : List (Position t)) :
    rank.lpack (assemble t xs).tree + 2 ≤ 3*rank.lpack t+2*xs.length := by
  induction t with
  | vertex m => change 1+2≤3*1+2*xs.length; omega
  | join l w r il ir =>
    have left := il (xs.filterMap lefts)
    have right := ir (xs.filterMap rights)
    have first := group_size _ w (xs.filterMap fronts)
    have last := group_size _ w (xs.filterMap backs)
    have all := partition xs
    change rank.lpack (group _ w (xs.filterMap fronts)).tree+
      (rank.lpack (assemble l (xs.filterMap lefts)).tree+rank.lpack (assemble r (xs.filterMap rights)).tree+
      rank.lpack (group _ w (xs.filterMap backs)).tree)+2≤3*(rank.lpack l+rank.lpack r)+2*xs.length
    omega

/-- Equal physical leaves imply equal original anchors for every
allocated ticket or callback, regardless of which body supplied it. -/
theorem separate (t : ClockTree) (xs : List (Position t)) {p q : Position t}
    (hp : p∈xs) (hq : q∈xs) (same : site (assemble t xs) p=site (assemble t xs) q) : anchor p=anchor q := by
  induction t with
  | vertex m => cases p <;> cases q <;> first | rfl | (rename_i x; cases x; rfl) | (rename_i x y; cases x; cases y; rfl)
  | join l w r il ir =>
    cases p with
    | first x =>
      cases q with
      | first y =>
        exact group_unique _ w (xs.filterMap fronts)
          (List.mem_filterMap.mpr ⟨.first x,hp,rfl⟩) (List.mem_filterMap.mpr ⟨.first y,hq,rfl⟩) (Site.left.inj same)
      | last _ | left _ | right _ => exact nomatch same
    | last x =>
      cases q with
      | first _ => exact nomatch same
      | last y =>
        exact group_unique _ w (xs.filterMap backs)
          (List.mem_filterMap.mpr ⟨.last x,hp,rfl⟩) (List.mem_filterMap.mpr ⟨.last y,hq,rfl⟩) (Site.right.inj (Site.right.inj same))
      | left _ | right _ => exact nomatch Site.right.inj same
    | left p =>
      cases q with
      | first _ => exact nomatch same
      | last _ => exact nomatch Site.right.inj same
      | right _ => exact nomatch Site.left.inj (Site.right.inj same)
      | left q =>
        exact congrArg Site.left (il (xs.filterMap lefts) (List.mem_filterMap.mpr ⟨.left p,hp,rfl⟩)
          (List.mem_filterMap.mpr ⟨.left q,hq,rfl⟩) (Site.left.inj (Site.left.inj (Site.right.inj same))))
    | right p =>
      cases q with
      | first _ => exact nomatch same
      | last _ => exact nomatch Site.right.inj same
      | left _ => exact nomatch Site.left.inj (Site.right.inj same)
      | right q =>
        exact congrArg Site.right (ir (xs.filterMap rights) (List.mem_filterMap.mpr ⟨.right p,hp,rfl⟩)
          (List.mem_filterMap.mpr ⟨.right q,hq,rfl⟩) (Site.right.inj (Site.left.inj (Site.right.inj same))))

end UndirectedSSSP.NativeScopedPlacements
