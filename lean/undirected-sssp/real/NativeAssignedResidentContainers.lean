import NativeAssignedAnchorCoordinates

/-! The physical image of an original subtree after the two assignments.
Every occupant of this image has its source in the original subtree;
every fixed anchor of that subtree remains inside the image. A positive
native unit is unchanged, including after expansion of the sixteen lanes. -/
noncomputable section
set_option maxHeartbeats 1400000
namespace UndirectedSSSP.NativeAssignedResidentContainers
open NativeCappedForest (ClockTree)
open NativeRegularExtremes (Frame)
open NativePhysicalExtremes (Position fixed site)
open NativeScopedPlacements (anchor)
open NativeLaneAnchors (tree point)
open MarkTree (Site)
open AffordablePlacement (Container)

def framed : {t : ClockTree}→(f : Frame t)→Container t→Container f.tree
  | _,_,.here => .here
  | _,.fork _ _ _ l _,.left c => .right (.left (.left (framed l c)))
  | _,.fork _ _ _ _ r,.right c => .right (.left (.right (framed r c)))

theorem height {t : ClockTree} (f : Frame t) (c : Container t) : (framed f c).height=c.height := by
  induction f with
  | leaf => cases c;rfl
  | fork w first last l r il ir =>
    cases c with
    | here => rfl
    | left c => exact il c
    | right c => exact ir c

theorem resident {t : ClockTree} (f : Frame t) (c : Container t) (p : Position t) :
    (framed f c).Holds (site f p)→c.Holds (anchor p) := by
  induction f with
  | leaf => cases c;exact fun _=>trivial
  | fork w first last l r il ir =>
    cases c with
    | here => exact fun _=>trivial
    | left c =>
      cases p with
      | first x | last x | right x => exact False.elim
      | left p => exact il c p
    | right c =>
      cases p with
      | first x | last x | left x => exact False.elim
      | right p => exact ir c p

theorem fixed_at {t : ClockTree} (f : Frame t) (c : Container t) (x : Site t) :
    (framed f c).Holds (site f (fixed x))↔c.Holds x := by
  induction f with
  | leaf => cases c;rfl
  | fork w first last l r il ir =>
    cases c with
    | here => exact Iff.rfl
    | left c => cases x with
                | left x => exact il c x
                | right x => exact Iff.rfl
    | right c => cases x with
                 | left x => exact Iff.rfl
                 | right x => exact ir c x

def laned (ν : ℝ) : {t : ClockTree}→Container t→Container (tree ν t)
  | _,.here => .here
  | .join _ w _,.left c => .left (laned (min ν w) c)
  | .join _ w _,.right c => .right (laned (min ν w) c)

theorem lane_height (ν : ℝ) {t : ClockTree} (c : Container t) (positive : 0<c.height) :
    (laned ν c).height=c.height := by
  induction c generalizing ν with
  | @here t => cases t with
               | vertex => exact False.elim (lt_irrefl 0 positive)
               | join => rfl
  | left c ih => apply ih;exact positive
  | right c ih => apply ih;exact positive

theorem lane_at (ν : ℝ) {t : ClockTree} (c : Container t) (x : Site t) (k : Fin 16) :
    (laned ν c).Holds (point ν x k)↔c.Holds x := by
  induction c generalizing ν with
  | here => exact Iff.rfl
  | left c ih => cases x with
                 | left x => apply ih
                 | right x => exact Iff.rfl
  | right c ih => cases x with
                  | left x => exact Iff.rfl
                  | right x => apply ih

def image {t : ClockTree} (f : Frame t) (ν : ℝ) (g : Frame (tree ν f.tree)) (c : Container t) :=
  framed g (laned ν (framed f c))

theorem image_height {t : ClockTree} (f : Frame t) (ν : ℝ) (g : Frame (tree ν f.tree)) (c : Container t)
    (positive : 0<c.height) : (image f ν g c).height=c.height := by
  rw [image,height,lane_height ν _ (by rwa [height]),height]

theorem native_at {t : ClockTree} (f : Frame t) (ν : ℝ) (g : Frame (tree ν f.tree)) (c : Container t)
    (x : Site t) (k : Fin 16) :
    (image f ν g c).Holds (site g (fixed (point ν (site f (fixed x)) k)))↔c.Holds x := by
  rw [image,fixed_at,lane_at,fixed_at]

theorem moved_from {t : ClockTree} (f : Frame t) (ν : ℝ) (g : Frame (tree ν f.tree)) (c : Container t)
    (p : Position t) (k : Fin 16) (z : Position (tree ν f.tree))
    (fromSite : anchor z=point ν (site f p) k) (arrives : (image f ν g c).Holds (site g z)) :
    c.Holds (anchor p) := by
  have h:=resident g _ z arrives
  rw [fromSite,lane_at] at h
  exact resident f c p h

theorem prior_from {t : ClockTree} (f : Frame t) (ν : ℝ) (g : Frame (tree ν f.tree)) (c : Container t)
    (p : Position t) (k : Fin 16) (arrives : (image f ν g c).Holds (site g (fixed (point ν (site f p) k)))) :
    c.Holds (anchor p) := by
  rw [image,fixed_at,lane_at] at arrives
  exact resident f c p arrives

def atKey {t : ClockTree} (i : Nat) (c : Container t) (xy : Nat×Nat) :=
  ∃x : Site t,c.Holds x ∧ xy=(i,OrderedCuts.rank x)

theorem at_site {t : ClockTree} (i : Nat) (c : Container t) (x : Site t) :
    atKey i c (i,OrderedCuts.rank x)↔c.Holds x := by
  constructor
  · rintro ⟨y,held,eq⟩
    have h : x=y := NativeFiberJobs.rank_injective _ (congrArg Prod.snd eq)
    exact h.symm ▸ held
  · exact fun h=>⟨x,h,rfl⟩

theorem at_root {t : ClockTree} {i : Nat} {c : Container t} {xy : Nat×Nat} (held : atKey i c xy) : xy.1=i := by
  obtain ⟨_,_,eq⟩:=held
  exact congrArg Prod.fst eq

def relocate {trees : Nat→ClockTree} (f : ∀i,Frame (trees i)) (a : OrderedCuts.Location trees)
    (p : Position (trees a.tree)) : OrderedCuts.Location (NativeExtremeAnchors.trees' f) := ⟨a.tree,site (f a.tree) p⟩

theorem move_key {trees : Nat→ClockTree} (f : ∀i,Frame (trees i)) (i : Nat) (c : Container (trees i))
    (a : OrderedCuts.Location trees) (p : Position (trees a.tree)) (base : anchor p=a.site)
    (found : atKey i (framed (f i) c) (OrderedCuts.original (relocate f a p))) :
    atKey i c (OrderedCuts.original a) := by
  obtain ⟨j,x⟩:=a
  have home : j=i := at_root found
  subst i
  apply (at_site j c x).mpr
  rw [←base]
  exact resident (f j) c p ((at_site j _ _).mp found)

theorem embedded_key {trees : Nat→ClockTree} (f : ∀i,Frame (trees i)) (i : Nat) (c : Container (trees i))
    (a : OrderedCuts.Location trees) :
    atKey i (framed (f i) c) (OrderedCuts.original (NativeAssignedAnchorCoordinates.embed f a)) ↔
      atKey i c (OrderedCuts.original a) := by
  obtain ⟨j,x⟩:=a
  by_cases h : j=i
  · subst i
    change atKey j _ (j,OrderedCuts.rank (site (f j) (fixed x)))↔atKey j c (j,OrderedCuts.rank x)
    rw [at_site,at_site,fixed_at]
  · constructor <;> intro found <;> exact False.elim (h (at_root found))

theorem lane_key {trees : Nat→ClockTree} (ν : ℝ) (i : Nat) (c : Container (trees i))
    (a : OrderedCuts.Location trees) (k : Fin 16) :
    atKey i (laned ν c) (OrderedCuts.original (NativeAssignedAnchorCoordinates.along ν a k))↔
      atKey i c (OrderedCuts.original a) := by
  obtain ⟨j,x⟩:=a
  by_cases h : j=i
  · subst i
    change atKey j _ (j,OrderedCuts.rank (point ν x k))↔atKey j c (j,OrderedCuts.rank x)
    rw [at_site,at_site,lane_at]
  · constructor <;> intro found <;> exact False.elim (h (at_root found))

def transfer {t u : ClockTree} (eq : t=u) (c : Container t) : Container u := eq ▸ c

theorem transferred {t u : ClockTree} (eq : t=u) (c : Container t) (i : Nat) (xy : Nat×Nat) :
    atKey i (transfer eq c) xy↔atKey i c xy := by cases eq;rfl

theorem transfer_height {t u : ClockTree} (eq : t=u) (c : Container t) : (transfer eq c).height=c.height := by cases eq;rfl

end UndirectedSSSP.NativeAssignedResidentContainers
