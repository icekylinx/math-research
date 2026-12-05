import NativeAssignedPivotBoundaries
import NativeLaneAnchors

/-! First-pass front and rear groups are still wider blocks after the
sixteen-lane refinement. Project them in chronological order while
keeping the *whole* original lane gadget at each native leaf. -/
noncomputable section
namespace UndirectedSSSP.NativeAssignedLanePivots
open NativeCappedForest (ClockTree)
open NativeRegularExtremes (Frame)
open NativeReserveMetricBounds (names)
open NativeAdjacentBoundaries (edges)
open NativeAssignedPivotBoundaries (trace join first last point keep)
open MarkTree (Site)
variable {A : Type}

inductive Blocks where
  | fixed (tree : ClockTree)
  | fork (width : ℝ) (first last : ClockTree) (left right : Blocks)

def core : Blocks→ClockTree
  | .fixed t=>t
  | .fork w _ _ l r=>.join (core l) w (core r)

def full : Blocks→ClockTree
  | .fixed t=>t
  | .fork w a b l r=>.join a w (.join (.join (full l) w (full r)) w b)

def lift : (t : Blocks)→Site (core t)→Site (full t)
  | .fixed _,x => x
  | .fork _ _ _ l _,.left x => .right (.left (.left (lift l x)))
  | .fork _ _ _ _ r,.right x => .right (.left (.right (lift r x)))

def project [DecidableEq A] : (t : Blocks)→(Site (full t)→Option A)→Site (full t)→Option A
  | .fixed _,label => label
  | .fork w a b l r,label =>
    let t := Blocks.fork w a b l r
    let fixed := trace (core t) (label ∘ lift t)
    fun
      | .left x => (label (.left x)).bind fun _=>first fixed
      | .right (.left (.left x)) => project l (fun z=>label (.right (.left (.left z)))) x
      | .right (.left (.right x)) => project r (fun z=>label (.right (.left (.right z)))) x
      | .right (.right x) => (label (.right (.right x))).bind fun _=>last fixed

theorem contracted [DecidableEq A] (t : Blocks) (label : Site (full t)→Option A) :
    trace (full t) (project t label)=trace (core t) (label ∘ lift t) := by
  induction t with
  | fixed => rfl
  | fork w a b l r il ir =>
    let L := fun x=>label (.right (.left (.left x)))
    let R := fun x=>label (.right (.left (.right x)))
    let ref := trace (core (.fork w a b l r)) (label ∘ lift (.fork w a b l r))
    change join w (trace a (fun x=>(label (.left x)).bind fun _=>first ref))
      (join w (join w (trace (full l) (project l L)) (trace (full r) (project r R)))
        (trace b (fun x=>(label (.right (.right x))).bind fun _=>last ref)))=ref
    rw [il L,ir R,NativeAssignedPivotBoundaries.color a (fun x=>label (.left x)) (first ref),
      NativeAssignedPivotBoundaries.color b (fun x=>label (.right (.right x))) (last ref)]
    change join w (if _ then .empty else point (first ref))
      (join w ref (if _ then .empty else point (last ref)))=ref
    cases (names a (fun x=>label (.left x))).isEmpty <;>
      cases (names b (fun x=>label (.right (.right x)))).isEmpty <;>
      cases ref <;> simp [first,last,point,join,NativeAssignedPivotBoundaries.step]

theorem transitions [DecidableEq A] (t : Blocks) (label : Site (full t)→Option A) :
    (edges (full t) (project t label)).filter keep=(edges (core t) (label ∘ lift t)).filter keep := by
  rw [←(NativeAssignedPivotBoundaries.inspect (full t) (project t label)).2.2,
    contracted,(NativeAssignedPivotBoundaries.inspect (core t) (label ∘ lift t)).2.2]

def lanes : {t : ClockTree}→(f : Frame t)→ℝ→Blocks
  | .vertex m,.leaf _,ν => .fixed (NativeLaneAnchors.tree ν (.vertex m))
  | _,.fork w a b l r,ν =>
    let k := min ν w
    .fork w (NativeLaneAnchors.tree k a.tree) (NativeLaneAnchors.tree k b.tree) (lanes l k) (lanes r k)

theorem core_eq (f : Frame t) (ν : ℝ) : core (lanes f ν)=NativeLaneAnchors.tree ν t := by
  induction f generalizing ν with
  | leaf => rfl
  | fork w a b l r il ir => simp only [lanes,core,NativeLaneAnchors.tree,il,ir]

theorem full_eq (f : Frame t) (ν : ℝ) : full (lanes f ν)=NativeLaneAnchors.tree ν f.tree := by
  induction f generalizing ν with
  | leaf => rfl
  | fork w a b l r il ir =>
    simp only [lanes,full,NativeLaneAnchors.tree,Frame.tree,il,ir,min_assoc,min_self]

def label {t u : ClockTree} (e : t=u) (f : Site u→Option A) (x : Site t) : Option A := f (e ▸ x)

private theorem reindex {t u : ClockTree} (e : t=u) (f : Site t→Option A) :
    edges u (label e.symm f)=edges t f := by cases e; rfl

def projected [DecidableEq A] (f : Frame t) (ν : ℝ) (page : Site (NativeLaneAnchors.tree ν f.tree)→Option A) :=
  let old := label (full_eq f ν) page
  label (full_eq f ν).symm (project (lanes f ν) old)

def original (f : Frame t) (ν : ℝ) (page : Site (NativeLaneAnchors.tree ν f.tree)→Option A) :=
  let old := label (full_eq f ν) page
  label (core_eq f ν).symm (old ∘ lift (lanes f ν))

theorem actual [DecidableEq A] (f : Frame t) (ν : ℝ) (page : Site (NativeLaneAnchors.tree ν f.tree)→Option A) :
    (edges (NativeLaneAnchors.tree ν f.tree) (projected f ν page)).filter keep=
      (edges (NativeLaneAnchors.tree ν t) (original f ν page)).filter keep := by
  unfold projected original
  rw [reindex,reindex]
  exact transitions _ _

end UndirectedSSSP.NativeAssignedLanePivots
