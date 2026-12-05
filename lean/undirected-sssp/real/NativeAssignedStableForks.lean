import NativeGraftPlateauOrigins

/-! A normalized positive host inside a capped atom remains a
normalized host of the uncapped physical atom. Each fork of the
installed shell has a unique path, including across exterior caps. -/
noncomputable section
namespace UndirectedSSSP.NativeAssignedStableForks
open NativeCappedForest (ClockTree cap)
open NativeZeroGraft (Shell put roof)
open NativeGraftPlateauOrigins (Fork whereAt capNode width Contains)
open NativePlateauHosts (promote)
open AffordablePlacement (Container)
variable {A : Type*} {patch : A→ClockTree}

theorem left {l r : ClockTree} {w : ℝ} (c : Container l)
    (normal : promote (Container.left (r:=r) (w:=w) c)=.left c) :
    w≠c.height ∧ promote c=c := by
  by_cases same : w=c.height
  · simp [promote,same] at normal
  · have eq : Container.left (r:=r) (w:=w) (promote c)=.left c := by
      simpa only [promote,ite_eq_right same] using normal
    exact ⟨same,Container.left.inj eq⟩

theorem right {l r : ClockTree} {w : ℝ} (c : Container r)
    (normal : promote (Container.right (l:=l) (w:=w) c)=.right c) :
    w≠c.height ∧ promote c=c := by
  by_cases same : w=c.height
  · simp [promote,same] at normal
  · have eq : Container.right (l:=l) (w:=w) (promote c)=.right c := by
      simpa only [promote,ite_eq_right same] using normal
    exact ⟨same,Container.right.inj eq⟩

theorem cap_height {t : ClockTree} (c : Container t) (h : ℝ) (pos : 0<c.height) :
    (capNode h c).height=min h c.height := by
  induction c with
  | @here t => cases t with
    | vertex => exact (lt_irrefl _ pos).elim
    | join => rfl
  | left c ih | right c ih => exact ih pos

theorem cap_normal {t : ClockTree} (c : Container t) (h : ℝ) (pos : 0<c.height)
    (normal : promote (capNode h c)=capNode h c) : promote c=c := by
  induction c with
  | here => rfl
  | @left l w r c ih =>
    obtain ⟨diff,inChild⟩ := left (r:=cap h r) (w:=min h w) (capNode h c) normal
    have raw : w≠c.height := by
      intro eq
      exact diff ((congrArg (min h) eq).trans (cap_height c h pos).symm)
    simp only [promote,ite_eq_right raw,ih pos inChild]
  | @right l w r c ih =>
    obtain ⟨diff,inChild⟩ := right (l:=cap h l) (w:=min h w) (capNode h c) normal
    have raw : w≠c.height := by
      intro eq
      exact diff ((congrArg (min h) eq).trans (cap_height c h pos).symm)
    simp only [promote,ite_eq_right raw,ih pos inChild]

def Stable : {s : Shell A}→Fork patch s→Prop
  | _,.inner c => promote c=c
  | _,.top => True
  | _,.left f | _,.right f => Stable f

theorem intrinsic {s : Shell A} (f : Fork patch s) (b : Option ℝ) (pos : 0<width f)
    (normal : promote (whereAt f b)=whereAt f b) : Stable f := by
  induction f generalizing b with
  | inner c =>
    cases b with
    | none => exact normal
    | some h => exact cap_normal c h pos normal
  | top => trivial
  | @left l w r f ih =>
    exact ih (some (roof b w)) pos
      (left (r:=put patch r (some (roof b w))) (w:=roof b w) (whereAt f (some (roof b w))) normal).2
  | @right l w r f ih =>
    exact ih (some (roof b w)) pos
      (right (l:=put patch l (some (roof b w))) (w:=roof b w) (whereAt f (some (roof b w))) normal).2

theorem original (s : Shell A) (c : Container (put patch s none)) (pos : 0<c.height)
    (normal : promote c=c) :
    ∃!f : Fork patch s,width f=c.height ∧ whereAt f none=c ∧ Stable f := by
  obtain ⟨f,fare,loc,_⟩ := NativeGraftPlateauOrigins.actual s c pos
  rw [normal] at loc
  refine ⟨f,⟨fare,loc,intrinsic f none (by rwa [fare]) (by rw [loc];exact normal)⟩,?_⟩
  intro u hu
  exact NativeGraftPlateauOrigins.unique s none (hu.2.1.trans loc.symm)

end UndirectedSSSP.NativeAssignedStableForks
