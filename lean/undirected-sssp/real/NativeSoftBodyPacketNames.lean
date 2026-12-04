import NativeSoftBodyPacketSites

/-! Omitting padding and unnamed virtual tickets from the actual
physical packet traversal yields exactly the selected input subsequence
in allocation order. -/
noncomputable section
namespace UndirectedSSSP.NativeSoftBodyPacketNames
open NativeCappedForest (ClockTree)
open NativeRegularExtremes (Frame)
open NativePhysicalExtremes (Position site)
open NativeScopedPlacements (anchor)
open NativeSoftBodyPacketSites (Packet container tick last)
open NativeSoftBodyPortKeys (group select rear)
open NativeSoftBodyPassivePorts (banked)
open NativePassiveFrames (assemble)
open OrderedCuts (rank)
open MarkTree (Site)

def scanned {t : ClockTree} (f : Frame t) (a : Packet t) (name : Site f.tree→Option A) : List A := by
  classical
  exact ((NativeOldFibers.leaves f.tree).filter (fun z => decide ((container f a).Holds z))).filterMap name

def requested (ν : ℝ) (t : ClockTree) (virt : Site t→Bool) (xs : List (Position t))
    (packet : Packet t) (name : Site (assemble ν t virt xs).tree→Option A) :=
  (select virt (tick packet,last packet) xs).filterMap (fun p => name (site (assemble ν t virt xs) p))

theorem actual (ν : ℝ) (t : ClockTree) (virt : Site t→Bool) (xs : List (Position t)) (packet : Packet t)
    (name : Site (assemble ν t virt xs).tree→Option A) (unique : (xs.map anchor).Nodup)
    (allNamed : ∀z a,name z=some a→∃p∈xs,site (assemble ν t virt xs) p=z ∧ virt (anchor p)=false) :
    scanned (assemble ν t virt xs) packet name=requested ν t virt xs packet name := by
  classical
  let f := assemble ν t virt xs
  let key := (tick packet,last packet)
  let input := select virt key xs
  let held : Site f.tree→Bool := fun z => decide ((container f packet).Holds z)
  let tagged : Site f.tree→Bool := fun z => (name z).isSome
  let physical := ((NativeOldFibers.leaves f.tree).filter held).filter tagged
  let packed := (input.map (site f)).filter tagged
  have pay (p) (inP : p∈input) : banked p=true := by
    have same := of_decide_eq_true (List.mem_filter.mp inP).2
    exact (NativeSoftBodyPacketSites.bits packet p (congrArg Prod.fst same)).1
  have ord : (input.map (fun p => rank (site f p))).Pairwise (·<·) := by
    rw [show input.map (fun p => rank (site f p))=List.range' (NativeSoftBodyPacketRanks.start ν t virt xs key) input.length
      from NativeSoftBodyPacketRanks.actual ν t virt xs key unique pay]
    exact List.pairwise_lt_range' _ (by decide)
  have porder : physical.Pairwise (fun a b => rank a<rank b) := ((NativeOldFibers.leaves_ordered f.tree).filter held).filter tagged
  have iorder : packed.Pairwise (fun a b => rank a<rank b) := by
    apply List.Pairwise.filter
    apply List.pairwise_map.mpr
    exact List.pairwise_map.mp ord
  have names (z : Site f.tree) : z∈physical ↔ z∈packed := by
    simp only [physical,packed,List.mem_filter,List.mem_map]
    constructor
    · rintro ⟨⟨_,atGroup⟩,visible⟩
      obtain ⟨a,found⟩ := Option.isSome_iff_exists.mp visible
      obtain ⟨p,listed,rfl,real⟩ := allNamed z a found
      have atTick := (NativeSoftBodyPacketSites.contains packet f p).mp (of_decide_eq_true atGroup)
      have atRear := (NativeSoftBodyPacketSites.bits packet p atTick).2
      have which : group virt p=key := by simp [key,group,atTick,atRear,real]
      exact ⟨⟨p,List.mem_filter.mpr ⟨listed,decide_eq_true which⟩,rfl⟩,visible⟩
    · rintro ⟨⟨p,listed,rfl⟩,tag⟩
      have same := of_decide_eq_true (List.mem_filter.mp listed).2
      exact ⟨⟨NativeOldFibers.leaves_mem _,decide_eq_true ((NativeSoftBodyPacketSites.contains packet f p).mpr
        (congrArg Prod.fst same))⟩,tag⟩
  have pal : physical.Nodup := by
    apply porder.imp
    rintro a b h rfl
    exact lt_irrefl _ h
  have ial : packed.Nodup := by
    apply iorder.imp
    rintro a b h rfl
    exact lt_irrefl _ h
  have eq := List.Perm.eq_of_pairwise (fun _ _ _ _ h k => (lt_asymm h k).elim) porder iorder
    ((List.perm_ext_iff_of_nodup pal ial).mpr names)
  have prune (l : List (Site f.tree)) : (l.filter tagged).filterMap name=l.filterMap name := by
    induction l with
    | nil => rfl
    | cons x xs ih => cases atX : name x <;> simp [tagged,atX] at ih ⊢ <;> exact ih
  calc
    scanned f packet name=physical.filterMap name := (prune _).symm
    _=packed.filterMap name := congrArg (List.filterMap name) eq
    _=requested ν t virt xs packet name := (prune _).trans (by simp [requested,input,key,f,List.filterMap_map])

end UndirectedSSSP.NativeSoftBodyPacketNames
