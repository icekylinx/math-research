import NativeGraftPlateauOrigins

/-! Positive hosts on the installed preplacement forest trace through both ceiling
passes. A callback-only block covers the roles of one old physical leaf. Every
other block has a genuine fork in the calibrated atom/exterior shell, with the
same width that the physical memory scheduler observes. -/
noncomputable section
set_option quotPrecheck false
namespace UndirectedSSSP.NativePreplacementForkOwners
open NativeCappedForest (ClockTree)
open NativeCallbackLeaves (Slot number anchor output)
open NativeGraftPlateauOrigins (Fork width Contains)
open NativeZeroGraft (Shell plain put port item)
open NativePlateauHosts (promote)
open AffordablePlacement (Container)
open MarkTree (Site)
open OrderedCuts (rank)
variable {n : Nat} {A : Type*}

private theorem price (w : ℝ) (d : Nat) (c : Container (NativeFiberRefinement.packet w d)) (positive : 0<c.height) : c.height=w := by
  induction d with
  | zero => cases c;exact (lt_irrefl _ positive).elim
  | succ k ih => cases c with | here => rfl | left c | right c => exact ih c positive

def NamesAt (data : Nat→Slot n) (t : ClockTree) (lo : Nat)
    (f : Fork Slot.tree (number data t lo).2) (x : Site t) : Prop :=
  ∃y,Contains f (anchor data t lo x) y

theorem peel (data : Nat→Slot n) (t : ClockTree) (lo : Nat)
    (f : Fork Slot.tree (number data t lo).2) (positive : 0<width f) :
    (∃u : Site t,width f=(data (lo+rank u)).price ∧ ∀x,NamesAt data t lo f x→x=u) ∨
    (∃c : Container t,c.height=width f ∧ ∀x,NamesAt data t lo f x→c.Holds x) := by
  induction t generalizing lo with
  | vertex m =>
    cases f with
    | inner c =>
      left
      refine ⟨.vertex m,?_,fun x _ => by cases x;rfl⟩
      change c.height=(data (lo+0)).price
      rw [Nat.add_zero]
      exact price _ _ c positive
  | join l w r il ir =>
    cases f with
    | top => exact .inr ⟨.here,rfl,fun _ _ => trivial⟩
    | left f =>
      rcases il lo f positive with ⟨u,fee,support⟩|⟨c,fee,support⟩
      · left
        refine ⟨.left u,fee,?_⟩
        rintro x ⟨y,on⟩
        cases x with
        | left x => exact congrArg Site.left (support x ⟨y,on⟩)
        | right => exact False.elim on
      · right
        refine ⟨.left c,fee,?_⟩
        rintro x ⟨y,on⟩
        cases x with
        | left x => exact support x ⟨y,on⟩
        | right => exact False.elim on
    | right f =>
      rcases ir (number data l lo).1 f positive with ⟨u,fee,support⟩|⟨c,fee,support⟩
      · left
        refine ⟨.right u,?_,?_⟩
        · simpa only [width,NativeCallbackLeaves.extent,rank,Nat.add_assoc] using fee
        · rintro x ⟨y,on⟩
          cases x with
          | right x => exact congrArg Site.right (support x ⟨y,on⟩)
          | left => exact False.elim on
      · right
        refine ⟨.right c,fee,?_⟩
        rintro x ⟨y,on⟩
        cases x with
        | right x => exact support x ⟨y,on⟩
        | left => exact False.elim on

variable (patch : A→ClockTree) (s : Shell A) (data : Nat→Slot n)
local notation "inner" => put patch s none
local notation "outer" => (number data inner 0).2

def InPacket (c : Container (output outer)) (x : Site inner) : Prop :=
  ∃y,(promote c).Holds (port Slot.tree outer none (anchor data inner 0 x) y)

theorem nested (c : Container (output outer)) (pos : 0<c.height) :
    (∃u : Site inner,c.height=(data (rank u)).price ∧ ∀x,InPacket patch s data c x→x=u) ∨
    (∃f : Fork patch s,width f=c.height ∧
      ∀x y,InPacket patch s data c (port patch s none x y)→Contains f x y) := by
  obtain ⟨tag,fee,_,held⟩ := NativeGraftPlateauOrigins.actual outer c pos
  have inside (x : Site inner) (h : InPacket patch s data c x) : NamesAt data inner 0 tag x := by
    obtain ⟨y,on⟩ := h
    exact ⟨y,(held _ y).mp on⟩
  rcases peel data inner 0 tag (fee ▸ pos) with ⟨u,paid,support⟩|⟨d,paid,support⟩
  · exact .inl ⟨u,by simpa only [fee,Nat.zero_add] using paid,fun x h => support x (inside x h)⟩
  · obtain ⟨src,same,_,source⟩ := NativeGraftPlateauOrigins.actual s d ((paid.trans fee).symm ▸ pos)
    refine .inr ⟨src,same.trans (paid.trans fee),?_⟩
    intro x y h
    exact (source x y).mp (NativePlateauHosts.holds _ _ (support _ (inside _ h)))

end UndirectedSSSP.NativePreplacementForkOwners
