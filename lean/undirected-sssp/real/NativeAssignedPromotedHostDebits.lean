import NativeAssignedPromotedSourceCover

/-! Debit the actual mixed-price packet of an assigned/promoted job to
the subtree holding its entire registered roster. A positive moved packet
has at most the two extrema of this physical owner, independent of the
number of callback copies at either tick. -/
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1600000
namespace UndirectedSSSP.NativeAssignedPromotedHostDebits
open scoped NNReal
open NativeCappedForest (ClockTree)
open NativePhysicalExtremes (Position)
open NativePromotedMemoryPlan (side placed laneNode)
open NativePlateauHosts (promote)
open NativeSoftBodyPacketSites (Packet tick)
open NativeGraftPacketHosts (host unlane)
open AffordablePlacement (Container)

private theorem packet_at {T : Nat→ClockTree} {j i : Nat} (home : j=i) (ν : ℝ)
    (x : Position (T j)) (k : Fin 16) (pkt : Packet (NativeLaneAnchors.tree ν (T i)))
    (seat : (NativeLaneAnchors.lift ν (placed x) k).tick=tick pkt) :
    (side x).isSome=true ∧ home ▸ promote x.container = unlane ν (T i) (host pkt) ∧
      (0<x.container.height → (host pkt).height=x.container.height) := by
  cases home
  obtain ⟨mode,eq⟩ := NativeAssignedPacketHosts.at_packet ν x k pkt seat
  refine ⟨mode,?_,?_⟩
  · rw [eq,NativeAssignedPacketHosts.unlane_node]
  · intro pos
    rw [eq,NativeAssignedPacketHosts.price _ (by rwa [NativePlateauHosts.retained]),NativePlateauHosts.retained]

private theorem move_host {T U : Nat→ClockTree} (map : ∀i,Container (T i)→Container (U i))
    {i j} (eq : j=i) (c : Container (T j)) (d : Container (U j)) (v : Container (U i))
    (local_ : d=map j c) (known : eq ▸ d=v) : map i (eq ▸ c)=v := by cases eq; exact local_.symm.trans known

private theorem move_height {T : Nat→ClockTree} {i j} (h : j=i) (c : Container (T j)) :
    (h ▸ c : Container (T i)).height=c.height := by cases h; rfl

open ExecutableFrontend (InputEdges SourceMask)
open NativeGraftedClocks (Forest)
open NativeGraftedNames (Directory)
open NativeMemoryGraft (Fees)
open NativeMemoryJobs (Handle capacity)
open NativeCertificateRestrictions (Node)
open NativeRetimeMixedService (Offer adjacent buckets)
open NativeGraftInnerSources (Shape old)
variable {n m : Nat} {s : Fin n} {es : InputEdges n m ℝ≥0} {mask : SourceMask es s} {q : mask.Quotient}
  {limit : Nat} {ε : ℝ≥0} {f : Forest (NativeGraftPhysicalRouter.canonical q limit ε)}
  {d : Directory _ f} {fees : Fees q ε} (out : NativeMemoryGraft.Output f d fees)
  (eps : 0<ε) (C : Nat) (cp : 0<C) (δ : ℝ≥0) (η : ℝ)
local notation "bank" => NativeGraftPhysicalRouter.canonical q limit ε
local notation "D" => out.forest eps
local notation "fresh" => NativePreplacementGraft.build C cp out eps
local notation "clocks" => NativePreplacementGraft.trees out C cp
local notation "fit" => NativePreplacementGraft.fits C cp out eps
local notation "copy" => NativePreplacementRoster.copy q D clocks fit (fresh).shapes (fresh).positive
local notation "P" => NativeRadialCompiler.parameters q.addresses.size
local notation "T" => NativeRoles.table (NativeGroupedSolve.geometry q P)
local notation "src" => (0 : Fin (capacity q fresh))
local notation "valid" => NativeAssignedCalibratedJobs.roots out eps C cp
local notation "large" => NativeAssignedCalibratedJobs.guard_ok q.addresses.size
local notation "micro" => NativeMemoryRegistration.micro q
local notation "np" => NativeMemoryRegistration.micro_positive q
local notation "first" => NativeAssignedRegularExecution.family q P fresh δ src valid δ.coe_nonneg large (fun _ => 0) (fun _ => 0)
local notation "frame" => NativeAssignedPromotedJobs.frames q P fresh δ src valid δ.coe_nonneg large η micro
local notation "Y" => NativeAssignedPromotedJobs.family q P fresh δ src valid δ.coe_nonneg large η micro np
local notation "tag" => NativeFiberJobs.handle Y T
local notation "start" => NativeAssignedPromotedJobs.start q P fresh δ src valid δ.coe_nonneg large
local notation "raw" => NativeAssignedPromotedJobs.sparse q P fresh δ src valid δ.coe_nonneg large η
local notation "own" => NativeAssignedPromotedOwners.Owns q P fresh δ src valid δ.coe_nonneg large η
local notation "mapped" => NativeAssignedPromotedOwners.host q P fresh δ src valid δ.coe_nonneg large
local notation "phases" => NativeAssignedPromotedOwners.ticks q P fresh δ src valid δ.coe_nonneg large η micro
local notation "base" => NativeAssignedPromotedSourceBills.quote out eps C cp
local notation "state" => NativeGraftCombinedRoster.state bank
local notation "origin" => NativeMemoryCertificateOrigins.origin out eps
variable (i : Fin f.roots.size)
  (pkt : Packet (NativeLaneAnchors.tree (NativeMemoryRegistration.micro q)
    ((NativeAssignedRegularExecution.family q (NativeRadialCompiler.parameters q.addresses.size)
      (NativePreplacementGraft.build C cp out eps) δ 0 (NativeAssignedCalibratedJobs.roots out eps C cp)
      δ.coe_nonneg (NativeAssignedCalibratedJobs.guard_ok q.addresses.size) (fun _ => 0) (fun _ => 0)).trees i.val)))
local notation "rows" => NativeAssignedPromotedSourceBills.selected out eps C cp δ src valid δ.coe_nonneg large η micro i.val (tick pkt)
local notation "roster" => NativeMemoryJobs.orderedRoster q P fresh

theorem seat (a : Handle q fresh) (present : a∈rows) :
    a∈roster ∧ ∃ same : (start a).tree=i.val, (side (raw a).position).isSome=true ∧
      same ▸ promote (raw a).position.container = unlane micro ((first).trees i.val) (host pkt) ∧
      (0<(raw a).position.container.height → (host pkt).height=(raw a).position.container.height) := by
  obtain ⟨entry,hit⟩ := List.mem_filter.mp present
  have listed := (NativeMemoryJobs.orderedRoster_members q P fresh a).mpr
    ((NativeMemoryJobs.physicalRoster_perm q P fresh).mem_iff.mp (List.mem_filter.mp entry).1)
  have atTick := of_decide_eq_true hit
  have root : (start a).tree=i.val := atTick.1
  have where_ := atTick.2
  change (NativeLaneAnchors.lift micro (NativePromotedMemoryPlan.target _).position _).tick=tick pkt at where_
  rw [NativePromotedMemoryPlan.target_position] at where_
  exact ⟨listed,root,packet_at root micro (raw a).position _ pkt where_⟩

private theorem cast_height {t u : ClockTree} (e : t=u) (c : Container t) : (e ▸ c : Container u).height=c.height := by cases e; rfl

theorem shared (c : Container ((fresh).trees i.val)) (positive : 0<c.height)
    (a : Handle q fresh) (present : a∈rows) (owns : own i.val c a) :
    (host pkt).height=c.height ∧ ∀x∈rows, own i.val c x := by
  obtain ⟨_,root,_,atA,price⟩ := seat out eps C cp δ η i pkt a present
  obtain ⟨_,same,stored⟩ := owns
  have common := atA.symm.trans stored
  have unit : (mapped i.val c).height=c.height :=
    (cast_height _ _).trans (NativePlateauFrameHosts.price _ c)
  have height : (raw a).position.container.height=c.height :=
    (NativePlateauHosts.retained _).symm.trans
      ((move_height same _).symm.trans ((congrArg Container.height stored).trans unit))
  refine ⟨(price (height ▸ positive)).trans height,?_⟩
  intro x listed
  obtain ⟨_,root,on,where_,_⟩ := seat out eps C cp δ η i pkt x listed
  exact ⟨on,root,where_.trans common⟩

variable (offers : List (Offer (OriginalRows.graph (HardeningPipeline.edges q.numerical))
  (NativeCappedMemory.anchors q (NativeRadialCompiler.parameters q.addresses.size) (NativePreplacementGraft.build C cp out eps))))
local notation "fare" => fun x y => (adjacent base (buckets offers) x y).amount
local notation "cost" => NativeMixedFrameBoundaries.packetCost fare (frame i.val) (tag i) pkt

theorem charged :
    (∀ a∈rows, (raw a).position.container.height≤0) ∨
    (∃ c : Container ((fresh).trees i.val), c.height=(host pkt).height ∧
      (phases i.val c).card≤2 ∧ (∀a∈rows,own i.val c a) ∧
      (NativeAssignedPromotedSourceCover.Single out eps C cp δ η i c ∨
        ∃ r, ∃ t : Shape q, (state).trees.get r=some t ∧ ∃ u : Node t,
          (∀a∈rows,old q (origin (copy a))∈u.tree.leaves) ∧
          cost≤(2*(u.tree.links.map (fun e => (e.id:ℝ))).sum)/(host pkt).height)) := by
  by_cases occupied : ∃ a∈rows, 0<(raw a).position.container.height
  swap
  · exact .inl fun a h => le_of_not_gt (fun live => occupied ⟨a,h,live⟩)
  obtain ⟨a,member,positive⟩ := occupied
  obtain ⟨listed,eq,mode,located,amount⟩ := seat out eps C cp δ η i pkt a member
  obtain ⟨d,fee,_,h,original⟩ :=
    NativeAssignedPromotedOwners.origin q P fresh δ src valid δ.coe_nonneg large η a positive mode
  let c : Container ((fresh).trees i.val) := eq ▸ d
  have local_ : promote (raw a).position.container=mapped (start a).tree d := original
  have known := move_host mapped eq d _ _ local_ located
  have price : c.height=(raw a).position.container.height := (move_height eq d).trans fee
  have occupiedBy (a : Handle q fresh) (yes : a∈rows) : own i.val c a := by
    obtain ⟨_,root,on,found,_⟩ := seat out eps C cp δ η i pkt a yes
    exact ⟨on,root,found.trans known.symm⟩
  refine .inr ⟨c,price.trans (amount positive).symm,
    NativeAssignedPromotedOwners.multiplicity q P fresh δ src valid δ.coe_nonneg large η micro i.val c,occupiedBy,?_⟩
  rcases NativeAssignedPromotedSourceCover.actual_cover out eps C cp δ η i c (price ▸ positive) with one | ⟨o,unit,covered⟩
  · exact .inl one
  · have occurrence := covered a listed (occupiedBy a member)
    obtain ⟨r,t,stored,u,support,_,_⟩ := NativePreplacementHostBills.funded bank eps C cp o ((unit.trans price) ▸ positive) ⟨_,occurrence⟩
    have all (x : Handle q fresh) (inRows : x∈rows) : old q (origin (copy x))∈u.tree.leaves :=
      support _ (covered x (seat out eps C cp δ η i pkt x inRows).1 (occupiedBy x inRows))
    exact .inr ⟨r,t,stored,u,all,NativeAssignedPromotedSourceBills.bounded out eps C cp δ src valid δ.coe_nonneg large η micro np offers i pkt r t stored u all⟩

private theorem narrow {t : ClockTree} (good : CompleteNativeGrid.PositiveWidths t) (c : Container t)
    (flat : c.height≤0) (x y : MarkTree.Site t) (hx : c.Holds x) (hy : c.Holds y) : x=y := by
  induction t with
  | vertex => cases x; cases y; rfl
  | join l w r il ir =>
    cases c with
    | here => exact False.elim ((not_lt_of_ge flat) good.1)
    | left c =>
      cases x with
      | right => exact False.elim hx
      | left x => cases y with
        | right => exact False.elim hy
        | left y => exact congrArg MarkTree.Site.left (il good.2.1 c flat x y hx hy)
    | right c =>
      cases x with
      | left => exact False.elim hx
      | right x => cases y with
        | left => exact False.elim hy
        | right y => exact congrArg MarkTree.Site.right (ir good.2.2 c flat x y hx hy)

private theorem same_at {trees : Nat→ClockTree} (i : Nat) (positive : CompleteNativeGrid.PositiveWidths (trees i))
    (c : Container (trees i)) (flat : c.height≤0) (x y : OrderedCuts.Location trees)
    (one : NativeAssignedPromotedPortHolds.AtRoot i c x) (two : NativeAssignedPromotedPortHolds.AtRoot i c y) :
    OrderedCuts.original x=OrderedCuts.original y := by
  obtain ⟨j,x⟩ := x
  obtain ⟨k,y⟩ := y
  obtain ⟨left,hx⟩ := one
  obtain ⟨right,hy⟩ := two
  change j=i at left
  change k=i at right
  subst j
  subst k
  exact congrArg (fun z : MarkTree.Site (trees i) => (i,OrderedCuts.rank z)) (narrow positive c flat x y hx hy)

private theorem flat_at {trees : Nat→ClockTree} {i j : Nat} (same : j=i) (p : Position (trees j))
    (c : Container (trees i)) (eq : same ▸ promote p.container=c) (low : p.container.height≤0) : c.height≤0 := by
  cases same
  change promote p.container=c at eq
  rw [←eq,NativePlateauHosts.retained]
  exact low

private theorem free_span {A : Type} (price : A→A→ℝ≥0) (xs : List A)
    (free : ∀a∈xs,∀b∈xs,price a b=0) : NativeReserveMetricBounds.span price xs=0 := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases xs with
    | nil => rfl
    | cons b xs =>
      change price a b+NativeReserveMetricBounds.span price (b::xs)=0
      rw [free a List.mem_cons_self b (List.mem_cons_of_mem _ List.mem_cons_self),zero_add]
      exact ih (fun x hx y hy => free x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy))

theorem zero_price
    (same : ∀a∈rows,∀b∈rows, let pts := NativeCappedMemory.anchors q P fresh
      pts.site a=pts.site b ∧ pts.offset a=pts.offset b) : cost=0 := by
  rw [NativeAssignedPromotedPackets.exact_packet q P fresh δ src valid δ.coe_nonneg large η micro np fare i pkt]
  let node := NativeSoftBodyPacketSites.container (frame i.val) pkt
  let xs := NativeReserveMetricBounds.names (NativePhysicalReserveTable.subtree node) (tag i ∘ NativePhysicalReserveTable.embed node)
  have list : xs=rows := NativeAssignedPromotedRoster.names q P fresh δ src valid δ.coe_nonneg large η micro np i pkt
  change (NativeReserveMetricBounds.span fare xs:ℝ)/(host pkt).height=0
  rw [list]
  have free (a : Handle q fresh) (ha : a∈rows) (b : Handle q fresh) (hb : b∈rows) : fare a b=0 := by
    obtain ⟨hs,ho⟩ := same a ha b hb
    exact le_antisymm ((NativeRetimeMixedService.cheaper base (buckets offers) a b).trans_eq
      (NativeAssignedPromotedSourceBills.stationary out eps C cp a b hs ho)) bot_le
  have z := free_span fare rows free
  change (NativeReserveMetricBounds.span fare rows:ℝ)/(host pkt).height=0
  rw [z]
  simp

/-- Each physical packet either pays exactly zero or charges its recovered
subtree at the observed positive width. Both callback expansion cases are
settled by a genuine stationary route between equal graph coordinates. -/
theorem settled :
    cost=0 ∨ ∃ c : Container ((fresh).trees i.val), c.height=(host pkt).height ∧
      (phases i.val c).card≤2 ∧ (∀a∈rows,own i.val c a) ∧
      ∃ r, ∃ t : Shape q, (state).trees.get r=some t ∧ ∃ u : Node t,
        (∀a∈rows,old q (origin (copy a))∈u.tree.leaves) ∧
        cost≤(2*(u.tree.links.map (fun e => (e.id:ℝ))).sum)/(host pkt).height := by
  rcases charged out eps C cp δ η i pkt offers with flat | ⟨c,fee,count,all,one | paid⟩
  · apply Or.inl
    apply zero_price out eps C cp δ η i pkt offers
    intro a ha b hb
    obtain ⟨ra,ea,_,atA,_⟩ := seat out eps C cp δ η i pkt a ha
    obtain ⟨rb,eb,_,atB,_⟩ := seat out eps C cp δ η i pkt b hb
    let k := unlane micro ((first).trees i.val) (host pkt)
    have cheap := flat_at ea (raw a).position k atA (flat a ha)
    have eq := same_at i.val ((first).widths i) k cheap (start a) (start b)
      (NativeAssignedPromotedPortHolds.recorded _ k _ _ (raw a).source ea atA)
      (NativeAssignedPromotedPortHolds.recorded _ k _ _ (raw b).source eb atB)
    exact NativeAssignedPromotedSourceCover.same_start out eps C cp δ a b ra rb eq
  · exact .inl (zero_price out eps C cp δ η i pkt offers (fun a ha b hb =>
      NativeAssignedPromotedSourceCover.single_coordinates out eps C cp δ η i c one a b
        (seat out eps C cp δ η i pkt a ha).1 (seat out eps C cp δ η i pkt b hb).1 (all a ha) (all b hb)))
  · exact .inr ⟨c,fee,count,all,paid⟩

end UndirectedSSSP.NativeAssignedPromotedHostDebits
