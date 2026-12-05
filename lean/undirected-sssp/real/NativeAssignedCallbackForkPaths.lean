import NativeAssignedStableForks
import NativePreplacementForkOwners

/-! Project a normalized port of the actual numbered callback tree.
Internal source ports retain their complete address and unit before
callback refinement. A port in a leaf microtree can contain copies
of only one original site. -/
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1600000
namespace UndirectedSSSP.NativeAssignedCallbackForkPaths
open NativeCallbackLeaves (Slot number anchor)
open NativeCappedForest (ClockTree)
open NativeGraftContainerOrigins (address)
open NativeGraftPlateauOrigins (Fork whereAt width Contains)
open NativePlateauHosts (promote)
open NativeZeroGraft (Shell put roof port)
open NativeAssignedStableForks (Stable)
open AffordablePlacement (Container)
open MarkTree (Site)
variable {n : Nat} (data : Nat→Slot n)

def Held (t : ClockTree) (lo : Nat) (b : Option ℝ)
    (c : Container (put Slot.tree (number data t lo).2 b)) (x : Site t) : Prop :=
  ∃y,c.Holds (port Slot.tree (number data t lo).2 b (anchor data t lo x) y)

private theorem bound {t : ClockTree} {w : ℝ} (c : Container t) (positive : 0<c.height)
    (upper : OrderedCuts.Below w t) : c.height≤w := by
  induction c with
  | @here t =>
    cases t with
    | vertex => exact (lt_irrefl _ positive).elim
    | join => exact upper.1
  | left c ih => exact ih positive upper.2.1
  | right c ih => exact ih positive upper.2.2

private theorem uncapped (b : Option ℝ) (w : ℝ) (inside : ∀h,b=some h → roof b w<h) : roof b w=w := by
  cases b with
  | none => rfl
  | some h =>
    have low := inside h rfl
    change min h w<h at low
    exact min_eq_right (le_of_not_ge (fun ge=>(lt_irrefl _ ((min_eq_left ge) ▸ low))))

theorem project (t : ClockTree) (lo : Nat) (b : Option ℝ)
    (c : Container (put Slot.tree (number data t lo).2 b)) (positive : 0<c.height)
    (normal : promote c=c) (inside : ∀h,b=some h→c.height<h) :
    (∃x : Site t,∀y,Held data t lo b c y→y=x) ∨
      ∃d : Container t,promote d=d ∧ d.height=c.height ∧ address d=address c ∧
        ∀y,Held data t lo b c y→d.Holds y := by
  induction t generalizing lo b with
  | vertex tag =>
    exact .inl ⟨.vertex tag,fun y _=>by cases y;rfl⟩
  | join l w r il ir =>
    cases c with
    | here =>
      exact .inr ⟨.here,rfl,(uncapped b w inside).symm,rfl,fun _ _=>trivial⟩
    | left c =>
      obtain ⟨apart,stable⟩:=NativeAssignedStableForks.left c normal
      have low := lt_of_le_of_ne (bound c positive (NativeZeroGraft.below Slot.tree (number data l lo).2 (roof b w))) (Ne.symm apart)
      have smaller := low.trans_le (NativeZeroGraft.roof_le b w)
      rcases il lo (some (roof b w)) c positive stable (fun _ e=>Option.some.inj e ▸ low)
        with ⟨x,unique⟩ | ⟨d,fixed,fee,path,support⟩
      · left
        refine ⟨.left x,?_⟩
        rintro y ⟨u,h⟩
        cases y with
        | left y => exact congrArg Site.left (unique y ⟨u,h⟩)
        | right => exact False.elim h
      · right
        have different : w≠d.height := by rw [fee];exact ne_of_gt smaller
        refine ⟨.left d,by simp only [promote,ite_eq_right different,fixed],fee,congrArg (false :: ·) path,?_⟩
        rintro y ⟨u,h⟩
        cases y with
        | left y => exact support y ⟨u,h⟩
        | right => exact False.elim h
    | right c =>
      let next := (number data l lo).1
      obtain ⟨apart,stable⟩:=NativeAssignedStableForks.right c normal
      have low := lt_of_le_of_ne (bound c positive (NativeZeroGraft.below Slot.tree (number data r next).2 (roof b w))) (Ne.symm apart)
      have smaller := low.trans_le (NativeZeroGraft.roof_le b w)
      rcases ir next (some (roof b w)) c positive stable (fun _ e=>Option.some.inj e ▸ low)
        with ⟨x,unique⟩ | ⟨d,fixed,fee,path,support⟩
      · left
        refine ⟨.right x,?_⟩
        rintro y ⟨u,h⟩
        cases y with
        | left => exact False.elim h
        | right y => exact congrArg Site.right (unique y ⟨u,h⟩)
      · right
        have different : w≠d.height := by rw [fee];exact ne_of_gt smaller
        refine ⟨.right d,by simp only [promote,ite_eq_right different,fixed],fee,congrArg (true :: ·) path,?_⟩
        rintro y ⟨u,h⟩
        cases y with
        | left => exact False.elim h
        | right y => exact support y ⟨u,h⟩

variable {A : Type*} (patch : A→ClockTree) (s : Shell A)
local notation "inner" => put patch s none
local notation "outer" => NativeCallbackLeaves.output (number data inner 0).2

theorem original (c : Container outer) (positive : 0<c.height) (normal : promote c=c) :
    (∃x : Site inner,∀y,NativePreplacementForkOwners.InPacket patch s data c y→y=x) ∨
      ∃f : Fork patch s,Stable f ∧ width f=c.height ∧ address (whereAt f none)=address c ∧
        ∀x y,NativePreplacementForkOwners.InPacket patch s data c (port patch s none x y)→Contains f x y := by
  have covered (x : Site inner) (on : NativePreplacementForkOwners.InPacket patch s data c x) :
      Held data inner 0 none c x := by
    obtain ⟨y,kept⟩:=on
    exact ⟨y,normal ▸ kept⟩
  rcases project data inner 0 none c positive normal (by simp) with ⟨x,one⟩|⟨d,fixed,fee,path,support⟩
  · exact .inl ⟨x,fun y mem=>one y (covered y mem)⟩
  · obtain ⟨f,⟨unit,position,stable⟩,_⟩:=NativeAssignedStableForks.original s d (fee ▸ positive) fixed
    refine .inr ⟨f,stable,unit.trans fee,(congrArg address position).trans path,?_⟩
    intro x y on
    apply (NativeGraftPlateauOrigins.ports f none x y).mp
    rw [position]
    exact support _ (covered _ on)

end UndirectedSSSP.NativeAssignedCallbackForkPaths
