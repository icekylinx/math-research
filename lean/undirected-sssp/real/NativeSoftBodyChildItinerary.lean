import NativeSoftBodyChildStamps

/-! Read only the matched light ancestors of the fired physical callback.
The precompiled separator list and its face reads have logarithmic length
even when the physical clock tree is very unbalanced. -/

noncomputable section
namespace UndirectedSSSP.NativeSoftBodyChildItinerary
open NativeSoftBodyLightDirectory (Table Edge route build)
open NativeSoftBodyChildStamps (holds word)
open NativeSoftBodyBranchSlots (Band split)
open NativeCutPatches (Index)
open NativeGroupCuts (Group)
open NativeSoftBodyFusedOccurrence (At)
open NativeSoftBodyFusedRegions (lift)
open NativeCutTable (Face)
open NativePassiveDeltas (ordinal leaves)
open MarkTree (Site)

def itinerary : {g : MarkTree.Tree ℝ}→Index g→Site g→List (Group g)
  | _,.leaf _,.vertex _ => []
  | _,.node lw rw a _,.left x =>
    let child := (itinerary a x).map Group.left
    if rw.count≤lw.count then child else .first::child
  | _,.node lw rw _ b,.right x =>
    let child := (itinerary b x).map Group.right
    if rw.count≤lw.count then .last::child else child

theorem owned (idx : Index g) (x : Site g) (a : Group g) (hit : a∈itinerary idx x) : holds a x := by
  induction idx with
  | leaf => cases x;simp [itinerary] at hit
  | node lw rw u v iu iv =>
    cases x with
    | left x =>
      by_cases h : rw.count≤lw.count
      · simp only [itinerary,h,ite_true,List.mem_map] at hit
        obtain ⟨b,seen,rfl⟩ := hit;exact iu x b seen
      · simp only [itinerary,h,ite_false,List.mem_cons,List.mem_map] at hit
        rcases hit with rfl|⟨b,seen,rfl⟩
        · trivial
        · exact iu x b seen
    | right x =>
      by_cases h : rw.count≤lw.count
      · simp only [itinerary,h,ite_true,List.mem_cons,List.mem_map] at hit
        rcases hit with rfl|⟨b,seen,rfl⟩
        · trivial
        · exact iv x b seen
      · simp only [itinerary,h,ite_false,List.mem_map] at hit
        obtain ⟨b,seen,rfl⟩ := hit;exact iv x b seen

theorem numbered {idx : Index g} (tree : Table idx) (x : Site g) (lo d : Nat) :
    (route tree x lo d).map Edge.separator=(itinerary idx x).map (fun a=>lo+split a) := by
  induction tree generalizing lo d with
  | leaf => cases x;rfl
  | @node l r w lw rw a b k ta tb ia ib =>
    have width : lw.count = leaves l := lw.exact_count
    cases x with
    | left x =>
      by_cases h : rw.count≤leaves l <;>
        simp only [route,itinerary,width,h,ite_true,ite_false,List.map_cons,List.map_map,Function.comp_def,split,ia]
    | right x =>
      by_cases h : rw.count≤leaves l <;>
        simp only [route,itinerary,width,h,ite_true,ite_false,List.map_cons,List.map_map,Function.comp_def,split,ib,Nat.add_assoc]

structure Visit where
  edge : Edge
  face : Option Face

def observe (edges : List Edge) (index : Array (Option Band)) (get : Nat→Option Face) :=
  edges.map fun e=> (⟨e,word index get e.separator⟩ : Visit)

def read (page : Array (List Edge)) (index : Array (Option Band)) (get : Nat→Option Face) (local_ : Nat) :=
  observe (page[local_]?.getD []) index get

theorem visits (idx : Index g) (x : Site g) (index : Array (Option Band)) (get : Nat→Option Face) :
    (read (NativeSoftBodyLightAddresses.prepare idx 0) index get (ordinal x)).length≤(leaves g).log2 := by
  simpa only [read,observe,List.length_map] using NativeSoftBodyLightAddresses.depth idx 0 x

variable {v : NativeVirtualTree.View g} {p : NativeWarmPaths.Spine v.tree}
variable {physical : NativeColdGeometry.View A none g}

def onFrame (edges : List Edge) (index : Array (Option Band)) (owners : Array Nat) (a : At v p physical) :=
  let frames := (NativeSoftBodyFusedTraversal.terminal a.slot a.window.hi).frames
  observe edges index (NativeCappedFrameQuery.word owners frames)

def current (page : Array (List Edge)) (index : Array (Option Band)) (owners : Array Nat) (a : At v p physical) :=
  let frames := (NativeSoftBodyFusedTraversal.terminal a.slot a.window.hi).frames
  read page index (NativeCappedFrameQuery.word owners frames) (ordinal a.localSite)

theorem genuine (a : At v p physical) :
    let idx := NativeCutPatches.index g
    let vi := NativeCutPatches.index v.tree
    let page := NativeSoftBodyLightAddresses.prepare vi 0
    let index := NativeSoftBodyBranchSlots.prepare v idx
    let owners := NativeCappedFrameOwners.build physical idx
    let path := NativeCappedPatchedPaths.leaf a.slot.pos a.window.hi
    ∀m∈current page index owners a,∃k∈itinerary vi a.localSite,∃f,
      m.edge.separator=split k ∧ m.face=some f ∧
        NativeSoftBodyMatchedChronology.stamp (NativeSoftBodyChildStamps.edge (lift v k)) path=some f := by
  intro idx vi page index owners path m observed
  let tree := build vi 0
  let frames := (NativeSoftBodyFusedTraversal.terminal a.slot a.window.hi).frames
  let get := NativeCappedFrameQuery.word owners frames
  change m∈(page[ordinal a.localSite]?.getD []).map (fun e=>(⟨e,word index get e.separator⟩ : Visit)) at observed
  obtain ⟨e,present,rfl⟩ := List.mem_map.mp observed
  have all : e∈route tree a.localSite 0 0 := by simpa only [page,NativeSoftBodyLightAddresses.prepared,Option.getD_some,tree] using present
  have serial := List.mem_map_of_mem (f := Edge.separator) all
  rw [numbered] at serial
  obtain ⟨k,seen,same⟩ := List.mem_map.mp serial
  have eq : split k=e.separator := by simpa only [Nat.zero_add] using same
  have at_ : v.site a.localSite=path.site := a.belongs.trans (NativeCappedPatchedPaths.leaf_site a.slot.pos a.window.hi).symm
  have live := NativeSoftBodyFusedTraversal.observed a.slot a.fit a.space a.window.hi
  obtain ⟨f,read_,stamp⟩ := NativeSoftBodyChildStamps.observed v physical path frames live k a.localSite at_ (owned vi _ k seen)
  refine ⟨k,seen,f,eq.symm,?_,stamp⟩
  change word index get e.separator=some f
  rw [←eq]
  exact read_

end UndirectedSSSP.NativeSoftBodyChildItinerary
