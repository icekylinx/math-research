import NativeGroupCuts
import NativeSoftBodyPacketRanks

/-! An actual output leaf lies in the physical first or last packet
precisely when its old placement selected that packet's tick. All other
issued positions, including those in adjacent packets, are excluded. -/
namespace UndirectedSSSP.NativeSoftBodyPacketSites
open NativeCappedForest (ClockTree)
open NativeRegularExtremes (Frame)
open NativePhysicalExtremes (Position site)
abbrev Packet := NativeGroupCuts.Group
open AffordablePlacement (Container span)
open NativeSoftBodyPassivePorts (banked)
open NativeSoftBodyPortKeys (rear)

def tick : {t : ClockTree} → Packet t → Nat
  | _,.first => 0
  | .join l w r,.last => span (.join l w r)
  | _,.left p => tick p+1
  | .join l _ _,.right p => tick p+span l+2

def last : Packet t → Bool
  | .first => false
  | .last => true
  | .left p | .right p => last p

theorem bound (a : Packet t) : tick a≤span t := by
  induction a with
  | first => exact Nat.zero_le _
  | last => exact le_rfl
  | left _ ih | right _ ih => simp only [tick,span];omega

def container : (f : Frame t) → Packet t → Container f.tree
  | .fork ..,.first => .left .here
  | .fork ..,.last => .right (.right .here)
  | .fork _ _ _ l _,.left u => .right (.left (.left (container l u)))
  | .fork _ _ _ _ r,.right u => .right (.left (.right (container r u)))

theorem contains (a : Packet t) (f : Frame t) (p : Position t) :
    (container f a).Holds (site f p) ↔ p.tick=tick a := by
  induction a with
  | @first l r w =>
    cases f
    cases p with
    | first x => exact iff_of_true trivial rfl
    | last x => change False ↔ span (.join l w r)=0; simp [span]
    | left p => change False ↔ p.tick+1=0;simp only [false_iff];omega
    | right p => change False ↔ p.tick+span l+2=0;simp only [false_iff];omega
  | @last l r w =>
    cases f
    cases p with
    | last x => exact iff_of_true trivial rfl
    | first x => change False ↔ 0=span (.join l w r);simp [span]
    | left p => change False ↔ p.tick+1=span l+span r+3;have := p.fits;simp only [false_iff];omega
    | right p => change False ↔ p.tick+span l+2=span l+span r+3;have := p.fits;simp only [false_iff];omega
  | @left l r w u ih =>
    cases f with
    | fork _ first last L R =>
      cases p with
      | first x => change False ↔ 0=tick u+1;simp only [false_iff];omega
      | last x => change False ↔ span l+span r+3=tick u+1;have := bound u;simp only [false_iff];omega
      | left p =>
        change (container L u).Holds (site L p) ↔ p.tick+1=tick u+1
        rw [ih,Nat.add_left_inj]
      | right p => change False ↔ p.tick+span l+2=tick u+1;have := bound u;simp only [false_iff];omega
  | @right l r w u ih =>
    cases f with
    | fork _ first last L R =>
      cases p with
      | first x => change False ↔ 0=tick u+span l+2;simp only [false_iff];omega
      | last x => change False ↔ span l+span r+3=tick u+span l+2;have := bound u;simp only [false_iff];omega
      | left p => change False ↔ p.tick+1=tick u+span l+2;have := p.fits;simp only [false_iff];omega
      | right p =>
        change (container R u).Holds (site R p) ↔ p.tick+span l+2=tick u+span l+2
        rw [ih,Nat.add_left_inj,Nat.add_left_inj]

theorem bits (a : Packet t) (p : Position t) (match_ : p.tick=tick a) : banked p=true ∧ rear p=last a := by
  induction a with
  | first => cases p <;> simp [Position.tick,tick,span] at match_; exact ⟨rfl,rfl⟩
  | last =>
    cases p with
    | first x => simp [Position.tick,tick,span] at match_
    | last x => exact ⟨rfl,rfl⟩
    | left p => have := p.fits;simp [Position.tick,tick,span] at match_;omega
    | right p => have := p.fits;simp [Position.tick,tick,span] at match_;omega
  | left u ih =>
    cases p with
    | first x => simp [Position.tick,tick] at match_
    | last x => have := bound u;simp [Position.tick,tick,span] at match_;omega
    | left p => exact ih p (Nat.add_right_cancel match_)
    | right p => have := bound u;simp [Position.tick,tick] at match_;omega
  | right u ih =>
    cases p with
    | first x => simp [Position.tick,tick] at match_
    | last x => have := bound u;simp [Position.tick,tick,span] at match_;omega
    | left p => have := p.fits;simp [Position.tick,tick] at match_;omega
    | right p => exact ih p (Nat.add_right_cancel (Nat.add_right_cancel match_))

end UndirectedSSSP.NativeSoftBodyPacketSites
