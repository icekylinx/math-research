import NativePromotedMemoryPlan
import NativeExtremeGroups

/-! The binary realization of a flat regular front/rear list
introduces no extra positive promoted host. Every positive target
in a physical first-pass frame belongs to the image of a single
old equal-unit container, with the same real unit. -/
noncomputable section
namespace UndirectedSSSP.NativePlateauFrameHosts
open NativeCappedForest (ClockTree)
open NativeRegularExtremes (Frame Group)
open NativePlateauHosts (promote)
open AffordablePlacement (Container)
open BarrierOrder (unit)
variable {t : ClockTree}

def lift : {t : ClockTree}→(f : Frame t)→Container t→Container f.tree
  | _,.leaf _,_ => .here
  | _,.fork _ _ _ l r,c =>
    match c with
    | .here => .here
    | .left d => .right (.left (.left (lift l d)))
    | .right d => .right (.left (.right (lift r d)))

theorem price (f : Frame t) (c : Container t) : (lift f c).height=c.height := by
  induction f with
  | leaf => cases c;rfl
  | fork _ _ _ _ _ il ir =>
    cases c with
    | here => rfl
    | left c => exact il c
    | right c => exact ir c

theorem promoted (f : Frame t) (c : Container t) : promote (lift f c)=lift f (promote c) := by
  induction f with
  | leaf => cases c;rfl
  | @fork l r w first last L R il ir =>
    cases c with
    | here => rfl
    | left c =>
      by_cases h : w=c.height
      · simp only [lift,promote,Container.height,Frame.tree,price,ite_eq_left h]
      · simp only [lift,promote,Container.height,Frame.tree,price,ite_eq_right h];exact congrArg (fun x => Container.right (.left (.left x))) (il c)
    | right c =>
      by_cases h : w=c.height
      · simp only [lift,promote,Container.height,Frame.tree,price,ite_eq_left h]
      · simp only [lift,promote,Container.height,Frame.tree,price,ite_eq_right h];exact congrArg (fun x => Container.right (.left (.right x))) (ir c)

def Flat : {t : ClockTree}→Frame t→Prop
  | _,.leaf _ => True
  | _,.fork w first last l r =>
    (∀c : Container first.tree,0<c.height → c.height=w) ∧
    (∀c : Container last.tree,0<c.height → c.height=w) ∧ Flat l ∧ Flat r

private theorem packet (w : ℝ) (d : Nat) (c : Container (NativeFiberRefinement.packet w d))
    (positive : 0<c.height) : c.height=w := by
  induction d with
  | zero => cases c;exact False.elim (lt_irrefl _ positive)
  | succ d ih =>
    cases c with
    | here => rfl
    | left c | right c => exact ih c positive

theorem built (t : ClockTree) (cfg : MarkTree.Site t→NativeExtremeGroups.Endpoint) (xs : List (MarkTree.Site t)) :
    Flat (NativeExtremeGroups.build t cfg xs) := by
  induction t with
  | vertex => trivial
  | join l w r il ir =>
    exact ⟨fun c h => packet w _ c h,fun c h => packet w _ c h,il _ _,ir _ _⟩

theorem assembled (t : ClockTree) (xs : List (NativePhysicalExtremes.Position t)) :
    Flat (NativeScopedPlacements.assemble t xs) := by
  induction t with
  | vertex => trivial
  | join l w r il ir => exact ⟨fun c h => packet w _ c h,fun c h => packet w _ c h,il _,ir _⟩

private theorem leftward {l r : ClockTree} {w : ℝ} (first last : Group (.join l w r) w)
    (L : Frame l) (R : Frame r) (d : Container L.tree) (c : Container l)
    (same : d.height=c.height) (old : promote d=lift L (promote c)) :
    promote (t:= (Frame.fork w first last L R).tree) (.right (.left (.left d)))=
      lift (.fork w first last L R) (promote (.left c)) := by
  by_cases h : w=c.height
  · simp only [lift,promote,Container.height,Frame.tree,same,ite_eq_left h]
  · simp only [lift,promote,Container.height,Frame.tree,same,ite_eq_right h];rw [old]

private theorem rightward {l r : ClockTree} {w : ℝ} (first last : Group (.join l w r) w)
    (L : Frame l) (R : Frame r) (d : Container R.tree) (c : Container r)
    (same : d.height=c.height) (old : promote d=lift R (promote c)) :
    promote (t:=(Frame.fork w first last L R).tree) (.right (.left (.right d)))=
      lift (.fork w first last L R) (promote (.right c)) := by
  by_cases h : w=c.height
  · simp only [lift,promote,Container.height,Frame.tree,same,ite_eq_left h]
  · simp only [lift,promote,Container.height,Frame.tree,same,ite_eq_right h];rw [old]

theorem origin (f : Frame t) (flat : Flat f) (d : Container f.tree) (positive : 0<d.height) :
    ∃c : Container t,d.height=c.height ∧ promote d=lift f (promote c) := by
  induction f with
  | leaf => cases d;exact False.elim (lt_irrefl _ positive)
  | @fork l r w first last L R il ir =>
    have top (x : Container (Frame.fork w first last L R).tree) (same : x.height=w) :
        ∃c : Container (.join l w r),x.height=c.height ∧ promote x=lift (.fork w first last L R) (promote c) :=
      ⟨.here,same,NativePlateauHosts.at_top x same.symm⟩
    cases d with
    | here => exact top _ rfl
    | left c => exact top _ (flat.1 c positive)
    | right c =>
      cases c with
      | here => exact top _ rfl
      | right c => exact top _ (flat.2.1 c positive)
      | left c =>
        cases c with
        | here => exact top _ rfl
        | left d =>
          obtain ⟨c,same,host⟩ := il flat.2.2.1 d positive
          exact ⟨.left c,same,leftward first last L R d c same host⟩
        | right d =>
          obtain ⟨c,same,host⟩ := ir flat.2.2.2 d positive
          exact ⟨.right c,same,rightward first last L R d c same host⟩

open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeMemoryJobs (Forest Handle)
open NativeGroupedSolve (Parameters)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s}
  (q : mask.Quotient) (p : Parameters) (D : Forest q.addresses.size) (δ η : ℝ)

theorem actual (a : Handle q D) (positive : 0<(NativeMemoryJobs.targets q p D δ η a).position.container.height) :
    let i := (NativeMemoryJobs.start q p D δ a).tree
    let d := (NativeMemoryJobs.targets q p D δ η a).position.container
    ∃c : Container (D.trees i),d.height=c.height ∧ promote d=lift (NativeMemoryJobs.first q p D δ i) (promote c) :=
  origin (NativeMemoryJobs.first q p D δ _) (built _ _ _) _ positive

end UndirectedSSSP.NativePlateauFrameHosts
