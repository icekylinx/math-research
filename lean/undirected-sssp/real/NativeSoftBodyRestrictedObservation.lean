import NativeSoftBodyObservedPath
import NativeCompressedHooks

/-! Restrict an actual capped callback to a body's branching tree. Suppressed
ancestors keep their inherited clipping in the next retained cell. Therefore
every retained ticket has exactly its original physical admission cut. -/
noncomputable section
namespace UndirectedSSSP.NativeSoftBodyRestrictedObservation
open NativeCuts (Cut)
open NativeCutPatches (Path Visit Index index)
open NativeVirtualTree (View)
open NativeSoftBodyObservedPath (Occurs)
open NativeSchedule (Plan lowerCut)
open MarkTree (Site)
local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock

inductive Tracks : {g : MarkTree.Tree ℝ} → (tree : View g) → Path g → Path tree.tree → Prop where
  | leaf (b : Bool) (cut : Cut ℝ) : Tracks (.leaf b) (.leaf b cut) (.leaf b cut)
  | unaryLeft {a : View l} {sub : Path l} {local_ : Path a.tree} {cell : NativeCuts.Slice ℝ} {lw : NativeCutPatches.Width l} {rw : NativeCutPatches.Width r} :
      Tracks a sub local_ → Tracks (@View.left l r cell.width a) (.left cell lw rw sub) local_
  | unaryRight {b : View r} {sub : Path r} {local_ : Path b.tree} {cell : NativeCuts.Slice ℝ} {lw : NativeCutPatches.Width l} {rw : NativeCutPatches.Width r} :
      Tracks b sub local_ → Tracks (@View.right l r cell.width b) (.right cell lw rw sub) local_
  | forkLeft {a : View l} {b : View r} {sub : Path l} {local_ : Path a.tree} {cell : NativeCuts.Slice ℝ} {lw : NativeCutPatches.Width l} {rw : NativeCutPatches.Width r} :
      Tracks a sub local_ → Tracks (.fork a b) (.left cell lw rw sub)
        (.left cell (index a.tree).width (index b.tree).width local_)
  | forkRight {a : View l} {b : View r} {sub : Path r} {local_ : Path b.tree} {cell : NativeCuts.Slice ℝ} {lw : NativeCutPatches.Width l} {rw : NativeCutPatches.Width r} :
      Tracks b sub local_ → Tracks (.fork a b) (.right cell lw rw sub)
        (.right cell (index a.tree).width (index b.tree).width local_)

theorem Tracks.actual {tree : View g} {native : Path g} {local_ : Path tree.tree} (run : Tracks tree native local_) :
    tree.site local_.site=native.site ∧ ∀x,local_.cuts x=native.cuts (tree.site x) := by
  induction run with
  | leaf => exact ⟨rfl,fun _ => rfl⟩
  | unaryLeft _ ih => exact ⟨congrArg Site.left ih.1,ih.2⟩
  | unaryRight _ ih => exact ⟨congrArg Site.right ih.1,ih.2⟩
  | forkLeft _ ih =>
    refine ⟨congrArg Site.left ih.1,?_⟩
    intro x;cases x with
    | left x => exact ih.2 x
    | right => rfl
  | forkRight _ ih =>
    refine ⟨congrArg Site.right ih.1,?_⟩
    intro x;cases x with
    | left => rfl
    | right x => exact ih.2 x

def Restricted (tree : View g) (lo : ℝ) (hi : Cut ℝ) (v : Visit g) :=
  ∃p,Tracks tree v.path p ∧ Occurs (index tree.tree) lo hi ⟨v.event,p⟩

private theorem expand {tree : View g} {v : Visit g} {lo hi a b} (first : (lowerCut lo).Included (lowerCut a))
    (last : b.Included hi) (sub : Restricted tree a b v) : Restricted tree lo hi v := by
  obtain ⟨p,tracks,plan,seen⟩ := sub
  exact ⟨p,tracks,.within first plan last,seen⟩

private theorem left {l r : MarkTree.Tree ℝ} (tree : View (.join l w r)) {cell : NativeCuts.Slice ℝ}
    (eq : cell.width=w) (lw : NativeCutPatches.Width l) (rw : NativeCutPatches.Width r) (v : Visit l)
    (bound : (lowerCut cell.lower).Included cell.rightCut)
    (restrict_ : ∀(view : View l), (∃x,view.site x=v.path.site)→Restricted view cell.lower cell.rightCut v) :
    ∀(x : Site tree.tree),tree.site x=eq ▸ Site.left v.path.site →
      Restricted tree cell.lower cell.rightCut (eq ▸ v.left cell lw rw) := by
  subst w
  cases tree with
  | left a =>
    intro x h
    obtain ⟨p,run,seen⟩ := restrict_ a ⟨x,Site.left.inj h⟩
    exact ⟨p,.unaryLeft run,seen⟩
  | right a => intro x h;cases h
  | fork a b =>
    intro x h;cases x with
    | right => cases h
    | left x =>
      obtain ⟨p,run,plan,seen⟩ := restrict_ a ⟨x,Site.left.inj h⟩
      refine ⟨_,.forkLeft run,.cell cell plan (.skip bound),?_⟩
      change _ ∈ (NativeCutPatches.run plan (index a.tree) v.event.serial ()).2.map _ ++ []
      exact List.mem_append_left _ (List.mem_map_of_mem (f:=Visit.left cell (index a.tree).width (index b.tree).width) seen)

private theorem right {l r : MarkTree.Tree ℝ} (tree : View (.join l w r)) {cell : NativeCuts.Slice ℝ}
    (eq : cell.width=w) (lw : NativeCutPatches.Width l) (rw : NativeCutPatches.Width r) (v : Visit r)
    (bound : (lowerCut cell.lower).Included cell.rightCut)
    (restrict_ : ∀(view : View r), (∃x,view.site x=v.path.site)→Restricted view cell.lower cell.rightCut v) :
    ∀(x : Site tree.tree),tree.site x=eq ▸ Site.right v.path.site →
      Restricted tree cell.lower cell.rightCut (eq ▸ v.right cell lw rw) := by
  subst w
  cases tree with
  | right b =>
    intro x h
    obtain ⟨p,run,seen⟩ := restrict_ b ⟨x,Site.right.inj h⟩
    exact ⟨p,.unaryRight run,seen⟩
  | left a => intro x h;cases h
  | fork a b =>
    intro x h;cases x with
    | left => cases h
    | right x =>
      obtain ⟨p,run,plan,seen⟩ := restrict_ b ⟨x,Site.right.inj h⟩
      refine ⟨_,.forkRight run,.cell cell (.skip bound) plan,?_⟩
      change _ ∈ [] ++ (NativeCutPatches.run plan (index b.tree) (v.event.serial+0) ()).2.map _
      exact List.mem_append_right _ (List.mem_map_of_mem (f:=Visit.right cell (index a.tree).width (index b.tree).width) seen)

theorem restrict {lo : ℝ} {hi : Cut ℝ} {g : MarkTree.Tree ℝ} (plan : Plan σ g lo hi) (idx : Index g)
    (serial : Nat) (s : σ) (tree : View g) (v : Visit g) (seen : v∈(NativeCutPatches.run plan idx serial s).2)
    (registered : ∃x,tree.site x=v.path.site) : Restricted tree lo hi v := by
  induction plan generalizing serial s with
  | skip => cases seen
  | choose bound f ih => exact ih s idx serial s tree v seen registered
  | @leaf b l h bound act =>
    cases tree with
    | leaf =>
      unfold NativeCutPatches.run at seen
      cases fire : act.pending s with
      | none => simp [fire] at seen
      | some f =>
        simp only [fire] at seen
        split at seen
        · rename_i within_
          obtain rfl := List.mem_singleton.mp seen
          refine ⟨_,.leaf b h,.leaf b bound ⟨fun _ => some f,fun _ _ => ()⟩,?_⟩
          simp only [NativeCutPatches.run,within_,ite_true]
          exact List.mem_singleton_self _
        · cases seen
  | @cell l r cell before after il ir =>
    cases idx with
    | node lw rw li ri =>
      simp only [NativeCutPatches.run] at seen
      obtain ⟨x,placed⟩ := registered
      rcases List.mem_append.mp seen with a|b
      · obtain ⟨u,fire,rfl⟩ := List.mem_map.mp a
        exact left tree rfl lw rw u before.bounds (il li serial s · u fire) x placed
      · obtain ⟨u,fire,rfl⟩ := List.mem_map.mp b
        exact right tree rfl lw rw u after.bounds (ir ri _ _ · u fire) x placed
  | within first sub last ih => exact expand first last (ih idx serial s tree v seen registered)
  | next sub sep tail ib ia =>
    change v∈_++_ at seen
    rcases List.mem_append.mp seen with h|h
    · exact expand (Cut.inc_refl _) (sep.inc_trans tail.bounds) (ib idx serial s tree v h registered)
    · exact expand (sub.bounds.inc_trans sep) (Cut.inc_refl _) (ia idx _ _ tree v h registered)

theorem selected {g : MarkTree.Tree ℝ} {p : NativeClockMachine.Parent k}
    (pos : NativeSoftBodyActiveFrames.Position g (.vertex b))
    (inside : NativeSoftBodyObservedPath.Embeds pos p) (key : ℝ) (event : ProxyCalendar.Fire)
    (picked : NativeColdObservation.selected p key=some event.key)
    (body : View g) (x : Site body.tree) (registered : body.site x=pos.native.embed (.vertex b)) :
    let fired : Visit g := ⟨event,NativeCappedPatchedPaths.leaf pos.toPosition p.hi⟩
    ∃lo hi,Restricted body lo hi fired := by
  obtain ⟨lo,hi,plan,used⟩ := NativeSoftBodyObservedPath.observed pos inside event (NativeColdObservation.positioned p key picked)
  exact ⟨lo,hi,restrict plan _ _ () body _ used ⟨x,registered.trans (NativeCappedPatchedPaths.leaf_site pos.toPosition p.hi).symm⟩⟩

end UndirectedSSSP.NativeSoftBodyRestrictedObservation
