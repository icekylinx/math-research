import NativePhysicalReserveTable
import NativeCappedPhysicalOrigins
import NativePhysicalPackets

/-! The postorder representative is the same genuinely named first
leaf used by actual physical packets. The radius lookup uses that
packed head's original preorder ID, not a fresh abstract numbering. -/

noncomputable section
set_option maxHeartbeats 2000000
namespace UndirectedSSSP.NativePhysicalReserveAnchors
open scoped NNReal
open NativeClockGaps (Anchors Leg)
open NativeCappedForest (ClockTree)
open NativePhysicalReserveTree (data)
open NativePhysicalReserveTable (subtree embed number)
open NativeColdFrontier (Head)
open NativeColdRegistration (Valid)
open AffordablePlacement (Container)
open OrderedCuts (rank)
open MarkTree (Site)
open OriginalOutput (Graph)
variable {A V I : Type} {G : Graph V ℝ≥0 I} {pts : Anchors A V}

def offset : {t : ClockTree}→Container t→Nat
  | _,.here => 0
  | _,.left c => offset c
  | .join l _ _,.right c => rank.lpack l+offset c

theorem position {t : ClockTree} (c : Container t) (x : Site (subtree c)) :
    rank (embed c x)=offset c+rank x := by
  induction c with
  | @here tree =>
    change Site tree at x
    change rank x=0+rank x
    omega
  | left c ih => exact ih x
  | @right l w r c ih =>
    change Site (subtree c) at x
    change rank.lpack l+rank (embed c x)=rank.lpack l+offset c+rank x
    rw [ih];omega

variable (roads : ∀a b,Leg G pts a b)

theorem empty (t : ClockTree) (name : Site t→Option A) (none_ : ∀x,name x=none) :
    (data roads t name).first=none := by
  induction t with
  | vertex b => exact none_ (.vertex b)
  | join l w r il ir =>
    rw [data,NativePhysicalReserveTree.first_merge,
      il (name ∘ Site.left) (fun x => none_ (.left x)),ir (name ∘ Site.right) (fun x => none_ (.right x))]
    rfl

theorem least (t : ClockTree) (read : Nat→Option A) (lo i : Nat)
    (lower : lo≤i) (upper : i<lo+rank.lpack t) (named : (read i).isSome)
    (before : ∀j,lo≤j → j<i → read j=none) :
    (data roads t (fun x => read (lo+rank x))).first=read i := by
  induction t generalizing lo with
  | vertex b =>
    have eq : i=lo := by change i<lo+1 at upper;omega
    simp [data,rank,eq]
  | join l w r il ir =>
    rw [data,NativePhysicalReserveTree.first_merge]
    change ((data roads l (fun x => read (lo+rank x))).first.orElse
      (fun _ => (data roads r (fun x => read (lo+(rank.lpack l+rank x)))).first))=read i
    by_cases left_ : i<lo+rank.lpack l
    · have first := il lo lower left_ before
      rw [first]
      obtain ⟨a,at_⟩ := Option.isSome_iff_exists.mp named
      rw [at_];rfl
    · have no : (data roads l (fun x => read (lo+rank x))).first=none :=
        empty roads l _ (fun x => before (lo+rank x) (Nat.le_add_right _ _)
          (by have bound := OrderedCuts.rank_lt x;omega))
      rw [no]
      change (data roads r (fun x => read (lo+(rank.lpack l+rank x)))).first=read i
      have last := ir (lo+rank.lpack l) (by omega) (by simpa only [rank.lpack,Nat.add_assoc] using upper)
        (fun j low high => before j (by omega) high)
      simpa only [Nat.add_assoc] using last

theorem first (t : ClockTree) (read : Nat→Option A) (lo : Nat) (band : NativeColdGeometry.Segment)
    (fits : NativeColdGeometry.Fits read lo (lo+rank.lpack t) (some band)) :
    (data roads t (fun x => read (lo+rank x))).first=read band.first := by
  apply least roads t read lo band.first fits.1 (fits.2.1.trans_lt fits.2.2.1) fits.2.2.2.1
  intro j lower upper
  cases at_ : read j with
  | none => rfl
  | some a =>
    have actual : (read j).isSome := by simp [at_]
    have boundary := (fits.2.2.2.2.2 j lower (upper.trans (fits.2.1.trans_lt fits.2.2.1)) actual).1
    omega

variable (t : ClockTree) (name : Site t→Option A) (read : Nat→Option A)
  (numbered : ∀x,read (rank x)=name x)
local notation "spare" => NativePhysicalReserveTable.spare roads t name
local notation "reserve" => NativePhysicalReserveTable.reserve roads t name

include numbered in
theorem radius (c : Container t) (head : Head A (subtree c)) (fallback : A)
    (valid : Valid read reserve (number c) (offset c) (head.view (p:=p)))
    (x : Site (subtree c)) (a : A) (named : name (embed c x)=some a) :
    ∃path : Leg G pts a (NativePhysicalPackets.anchor read fallback head),path.cost≤(spare head.id:ℝ) := by
  have namedSub : name ∘ embed c=fun x => read (offset c+rank x) := by
    funext x
    rw [←position c x]
    exact (numbered (embed c x)).symm
  have index := NativeCappedPhysicalOrigins.id_eq head valid
  have fits := NativeCappedPhysicalOrigins.band head valid
  obtain ⟨b,atB,path,paid⟩ := NativePhysicalReserveTable.reaches roads t name c x a named
  rw [NativePhysicalReserveTable.located,namedSub,first roads (subtree c) read (offset c) head.segment fits] at atB
  have eq : NativePhysicalPackets.anchor read fallback head=b := by
    simp only [NativePhysicalPackets.anchor,atB,Option.getD_some]
  rw [index,eq]
  exact ⟨path,paid⟩

end UndirectedSSSP.NativePhysicalReserveAnchors
