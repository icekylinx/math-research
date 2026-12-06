import NativeSoftBodyBranchSlots
import NativeSoftBodyMatchedChronology

/-! The live face word at a compressed light separator is the matched
physical parent-cell stamp. On its first change, the earlier cap is included
in the cut at every native ticket beneath that original child. -/

namespace UndirectedSSSP.NativeSoftBodyChildStamps
open NativeSoftBodyBranchSlots (Band prepare split)
open NativeSoftBodyMatchedChronology (Edge stamp Advances)
open NativeGroupCuts (Group)
open NativeVirtualTree (View)
open NativeCutPatches (Path Index)
open NativeCutTable (Face)
open NativeGroupLookup (box)
open NativeSoftBodyFusedRegions (lift)
open NativeCappedFrameQuery (Located)
open MarkTree (Site)
local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock

def holds : {g : MarkTree.Tree ℝ}→Group g→Site g→Prop
  | _,.first,.left _ | _,.last,.right _ => True
  | _,.left a,.left x | _,.right a,.right x => holds a x
  | _,_,_ => False

def child : {g : MarkTree.Tree ℝ}→Group g→MarkTree.Tree ℝ
  | .join l _ _,.first => l
  | .join _ _ r,.last => r
  | _,.left a | _,.right a => child a

def edge : {g : MarkTree.Tree ℝ}→(a : Group g)→Edge g (child a)
  | _,.first => .first
  | _,.last => .last
  | _,.left a => .left (edge a)
  | _,.right a => .right (edge a)

theorem lifted (v : View g) (a : Group v.tree) (x : Site v.tree) (owned : holds a x) : holds (lift v a) (v.site x) := by
  induction v with
  | leaf => cases a
  | left v ih | right v ih => exact ih a x owned
  | fork v u iv iu =>
    cases a with
    | first | last => cases x <;> exact owned
    | left a => cases x with | left x => exact iv a x owned | right x => exact False.elim owned
    | right a => cases x with | right x => exact iu a x owned | left x => exact False.elim owned

theorem read (get : Nat→Option Face) (idx : Index g) (p : Path g) (base : Nat) (live : Located get p base)
    (a : Group g) (owns : holds a p.site) :
    ∃f,get (box a idx base).middle=some f ∧ stamp (edge a) p=some f := by
  induction a generalizing base with
  | first =>
    cases idx with
    | node lw rw u v =>
      cases p with
      | left c x y q => exact ⟨_,by simpa only [box,NativeCutTable.extent_exact] using live.1,rfl⟩
      | right => exact False.elim owns
  | last =>
    cases idx with
    | node lw rw u v =>
      cases p with
      | right c x y q => exact ⟨_,by simpa only [box,NativeCutTable.extent_exact] using live.1,rfl⟩
      | left => exact False.elim owns
  | left a ih =>
    cases idx with
    | node lw rw u v =>
      cases p with
      | right => exact False.elim owns
      | left c x y q => exact ih u q (base+1) live.2 owns
  | right a ih =>
    cases idx with
    | node lw rw u v =>
      cases p with
      | left => exact False.elim owns
      | right c x y q =>
        obtain ⟨f,seen,stamped⟩ := ih v q _ live.2 owns
        refine ⟨f,?_,?_⟩
        · simpa only [box,NativeCutTable.extent_exact] using seen
        · exact stamped

def word (slots : Array (Option Band)) (get : Nat→Option Face) (i : Nat) :=
  (slots[i]?.join).bind (fun b=>get b.middle)

theorem observed (v : View g) (physical : NativeColdGeometry.View A none g) (p : Path g) (frames : Array Face)
    (live : NativeCappedFrameQuery.Live frames physical p 0) (a : Group v.tree)
    (x : Site v.tree) (atSite : v.site x=p.site) (owns : holds a x) :
    let idx := NativeCutPatches.index g
    let get := NativeCappedFrameQuery.word (NativeCappedFrameOwners.build physical idx) frames
    ∃f,word (prepare v idx) get (split a)=some f ∧ stamp (edge (lift v a)) p=some f := by
  let idx := NativeCutPatches.index g
  let get := NativeCappedFrameQuery.word (NativeCappedFrameOwners.build physical idx) frames
  have full := lifted v a x owns
  rw [atSite] at full
  have located := NativeCappedFrameQuery.located (NativeCappedFrameOwners.build physical idx) frames physical p 0 0
    (NativeCappedFrameOwners.valid physical idx) live
  obtain ⟨f,saved,yes⟩ := read get idx p 0 located (lift v a) full
  refine ⟨f,?_,yes⟩
  change word (prepare v idx) get (split a)=some f
  simpa only [word,NativeSoftBodyBranchSlots.physical,Option.join_some,Option.bind_some,NativeSoftBodyBranchSlots.strip] using saved

theorem exited (p q : Path g) (advance : Advances p q) (a : Group g) (face : Face)
    (old : stamp (edge a) p=some face) (lost : stamp (edge a) q≠some face) :
    ∀x,face.earlier.Included (q.cuts ((edge a).embed x)) :=
  (advance (edge a) face old).resolve_left lost

end UndirectedSSSP.NativeSoftBodyChildStamps
