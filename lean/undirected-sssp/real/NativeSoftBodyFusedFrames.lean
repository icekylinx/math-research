import NativeSoftBodyFrameRead
import NativeCappedPatchedPaths
import NativeColdBuild

/-! All binary branches inside a fused capped clock use the same numerical
register. Its compiled child roster certifies one frame write independently
of the length of the child's binary route. -/
noncomputable section
namespace UndirectedSSSP.NativeSoftBodyFusedFrames
open NativeCuts (Cut)
open NativeClockMachine (Frame)
open NativeColdGeometry (View)
open NativeColdFrontier (Head Child emit children)
open NativeColdTerminal (Route)
open NativeCappedFrameQuery (Live)
open NativeCutTable (Face fromCell)
open NativeCappedPatchedPaths (Position down)
open NativeCutPatches (Path Width)
local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock

structure Ledger where
  frames : Array Face
  writes : Nat

def put (buf : Ledger) (id : Nat) (face : Face) : Ledger :=
  ⟨buf.frames.setIfInBounds id face,buf.writes+1⟩

theorem put_exact (buf : Ledger) (id : Nat) (face : Face) (valid : id<buf.frames.size) :
    (put buf id face).writes=buf.writes+1 ∧ (put buf id face).frames[id]?=some face ∧
      ∀i,i≠id → (put buf id face).frames[i]?=buf.frames[i]? := by
  exact ⟨rfl,Array.getElem?_setIfInBounds_self_of_lt valid,fun i ne => Array.getElem?_setIfInBounds_ne (Ne.symm ne)⟩

private theorem left {l r : MarkTree.Tree ℝ} (f : Frame w) (p : Position full (.join l w r)) (q : Path l) :
    ∃lw rw,(p.left f).frame.wrap q=p.frame.wrap (.left f.slice lw rw q) := by
  obtain ⟨idx,fr⟩ := p;cases idx with
  | node lw rw => exact ⟨lw,rw,rfl⟩

private theorem right {l r : MarkTree.Tree ℝ} (f : Frame w) (p : Position full (.join l w r)) (q : Path r) :
    ∃lw rw,(p.right f).frame.wrap q=p.frame.wrap (.right f.slice lw rw q) := by
  obtain ⟨idx,fr⟩ := p;cases idx with
  | node lw rw => exact ⟨lw,rw,rfl⟩

private theorem emitted {w : ℝ} {parent t : MarkTree.Tree ℝ} (frame : Frame w) (p : Position full parent)
    (data : Array Face) (id : Nat) (now : data[id]?=some (fromCell frame.slice))
    (v : View A (some w) t) (route : Route w parent t) (c : Child A w parent)
    (listed : c∈emit v route []) (q : Path c.tree) (child : Live data (c.head.view (p:=some w)) q id) :
    ∃path,Live data v path id ∧ (down frame c.route p).frame.wrap q=(down frame route p).frame.wrap path := by
  induction t with
  | vertex b =>
    cases v with
    | quiet => simp [emit] at listed
    | real b slot row name =>
      rw [emit] at listed
      obtain rfl := List.mem_singleton.mp listed
      exact ⟨q,child,rfl⟩
  | join l width r il ir =>
    cases v with
    | quiet => simp [emit] at listed
    | clock u pos reserve name band lt rt =>
      rw [emit] at listed
      obtain rfl := List.mem_singleton.mp listed
      exact ⟨q,child,rfl⟩
    | share u other band lt rt =>
      have flattened := NativeColdFrontier.suffix lt (.left route) [] (emit rt (.right route) [])
      simp only [List.nil_append] at flattened
      rw [emit] at listed
      rw [flattened] at listed
      rcases List.mem_append.mp listed with a|b
      · obtain ⟨q',live,wrap⟩ := il lt (.left route) a
        obtain ⟨lw,rw,joined⟩ := left frame (down frame route p) q'
        exact ⟨.left frame.slice lw rw q',.sharedL _ now live,wrap.trans joined⟩
      · obtain ⟨q',live,wrap⟩ := ir rt (.right route) b
        obtain ⟨lw,rw,joined⟩ := right frame (down frame route p) q'
        exact ⟨.right frame.slice lw rw q',.sharedR _ now live,wrap.trans joined⟩

/-- A child of the physical compiler reads the same parent register through
every equal-width wrapper, including when it follows a long left or right chain. -/
theorem selected {w : ℝ} {l r : MarkTree.Tree ℝ} (frame : Frame w) (p : Position full (.join l w r))
    (a : View A (some w) l) (b : View A (some w) r) (id parent : Nat) (scope : NativeColdGeometry.Segment)
    (pos : 0<w) (reserve : ℝ) (data : Array Face) (now : data[id]?=some (fromCell frame.slice))
    (c : Child A w (.join l w r)) (listed : c∈children a b) (q : Path c.tree)
    (child : Live data (c.head.view (p:=some w)) q id) :
    ∃path,Live data (View.clock (p:=tag) w pos reserve id scope a b) path parent ∧
      (down frame c.route p).frame.wrap q=p.frame.wrap path := by
  let route : Route w (.join l w r) (.join l w r) := .here _
  have flattened := NativeColdFrontier.suffix a (.left route) [] (emit b (.right route) [])
  simp only [List.nil_append] at flattened
  change c∈emit a (.left route) (emit b (.right route) []) at listed
  rw [flattened] at listed
  rcases List.mem_append.mp listed with before|after
  · obtain ⟨sub,live,shape⟩ := emitted frame p data id now a (.left route) c before q child
    obtain ⟨lw,rw,joined⟩ := left frame p sub
    exact ⟨.left frame.slice lw rw sub,.clockL _ now live,shape.trans joined⟩
  · obtain ⟨sub,live,shape⟩ := emitted frame p data id now b (.right route) c after q child
    obtain ⟨lw,rw,joined⟩ := right frame p sub
    exact ⟨.right frame.slice lw rw sub,.clockR _ now live,shape.trans joined⟩

end UndirectedSSSP.NativeSoftBodyFusedFrames
