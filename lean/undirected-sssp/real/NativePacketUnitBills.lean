import NativeGraftPacketHosts

/-! Every boundary between registered real handles inside a physical packet carries the
host's exact unit. The smaller virtual block of a rear packet contributes no named edge. -/
noncomputable section
namespace UndirectedSSSP.NativePacketUnitBills
open NativeCappedForest (ClockTree)
open MarkTree (Site)
open NativePhysicalExtremes (Position site)
open NativePhysicalReserveTable (subtree embed)
open NativeSoftBodyPacketSites (Packet container)
open NativeGraftPacketHosts (host)
open NativeAdjacentBoundaries (edges)
open NativePassiveFrames (assemble)
open NativeScopedPlacements (anchor)
variable {A : Type*}

private theorem block (w : ℝ) (d : Nat) (label : Site (NativeFiberRefinement.packet w d) → Option A)
    (e) (member : e∈edges _ label) : e.1=w := by
  induction d with
  | zero => cases member
  | succ d ih =>
    rcases List.mem_append.mp member with head|right
    · rcases List.mem_append.mp head with left|seam
      · exact ih _ left
      · obtain ⟨_,_,rfl⟩ := List.mem_map.mp seam
        rfl
    · exact ih _ right

private theorem silent (t : ClockTree) (label : Site t→Option A) (empty : ∀z,label z=none) :
    edges t label=[] := by
  apply List.length_eq_zero_iff.mp
  rw [NativeAdjacentBoundaries.count]
  have off : NativeReserveMetricBounds.names t label=[] := by
    simp only [NativeReserveMetricBounds.names,NativeSoftBodySubtreeTape.mapped,List.filterMap_map,
      List.filterMap_eq_nil_iff]
    intro z _
    exact empty z
  simp [off]

def Witness {t : ClockTree} (ν : ℝ) (virt : Site t→Bool) (xs : List (Position t))
    (label : Site (assemble ν t virt xs).tree→Option A) :=
  ∀z a,label z=some a→∃x : Position t,site (assemble ν t virt xs) x=z ∧ virt (anchor x)=false

theorem price (ν : ℝ) {t : ClockTree} (packet : Packet t) (virt : Site t→Bool)
    (xs : List (Position t)) (label : Site (assemble ν t virt xs).tree→Option A)
    (issued : Witness ν virt xs label) (e)
    (mem : e∈edges (subtree (container (assemble ν t virt xs) packet))
      (label ∘ embed (container (assemble ν t virt xs) packet))) : e.1=(host packet).height := by
  induction packet with
  | first => exact block _ _ _ e mem
  | @last l r w =>
    rcases List.mem_append.mp mem with head|right
    · rcases List.mem_append.mp head with left|seam
      · have empty (z) : label (.right (.right (.left z)))=none := by
          cases h : label (.right (.right (.left z))) with
          | none => rfl
          | some a =>
            obtain ⟨p,at_,vr⟩ := issued _ a h
            cases p with
            | first => cases at_
            | left _ | right _ => cases Site.right.inj at_
            | last x =>
              have eq := Site.right.inj (Site.right.inj at_)
              change virt x=false at vr
              simp [NativePassiveGroups.bank,NativePassivePackets.group,vr] at eq
        exact False.elim (List.not_mem_nil ((silent _ _ empty) ▸ (show e∈edges _ (fun z => label (.right (.right (.left z)))) from left)))
      · obtain ⟨_,_,rfl⟩ := List.mem_map.mp seam
        rfl
    · exact block _ _ _ e right
  | @left l r w packet ih =>
    apply ih _ _ (fun z => label (.right (.left (.left z)))) _ mem
    intro z a hz
    obtain ⟨p,at_,vr⟩ := issued _ a hz
    cases p with
    | first => cases at_
    | last => cases Site.right.inj at_
    | right => cases Site.left.inj (Site.right.inj at_)
    | left p => exact ⟨p,Site.left.inj (Site.left.inj (Site.right.inj at_)),vr⟩
  | @right l r w packet ih =>
    apply ih _ _ (fun z => label (.right (.left (.right z)))) _ mem
    intro z a hz
    obtain ⟨p,at_,vr⟩ := issued _ a hz
    cases p with
    | first => cases at_
    | last => cases Site.right.inj at_
    | left => cases Site.left.inj (Site.right.inj at_)
    | right p => exact ⟨p,Site.right.inj (Site.left.inj (Site.right.inj at_)),vr⟩

open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (Parameters)
open NativeMemoryJobs (Forest)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s}
    (q : mask.Quotient) (p : Parameters) (D : Forest q.addresses.size) (δ η ν : ℝ) (np : 0<ν)
local notation "T" => NativeRoles.table (NativeGroupedSolve.geometry q p)
local notation "X" => NativeMemoryJobs.family q p D δ η ν np
local notation "frame" => NativeMemoryJobs.frames q p D δ η ν

theorem actual (i : Fin D.count) (packet : Packet (NativeLaneAnchors.tree ν (NativeMemoryJobs.oldTrees q p D δ i.val)))
    (e) (member : e∈edges (subtree (container ((frame) i.val) packet))
      (NativeFiberJobs.handle X T i ∘ embed (container ((frame) i.val) packet))) : e.1=(host packet).height := by
  apply price ν packet _ _ _ _ e member
  intro z a found
  obtain ⟨x,_,on_,real⟩ := NativeSoftBodyMemoryPackets.issued q p D δ η ν np i z a found
  exact ⟨x,on_,real⟩

end UndirectedSSSP.NativePacketUnitBills
