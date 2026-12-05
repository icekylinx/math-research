import NativeAssignedPromotedHostDebits

/-! Sum actual packet debits by one physical preplacement container. There
are at most two entries in its compiled packet list; both use the same
subtree and the same denominator even if their cohorts contain many copies. -/
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1800000
namespace UndirectedSSSP.NativeAssignedPromotedPacketAccounts
open scoped NNReal BigOperators
open NativeCappedForest (ClockTree)
open NativeSoftBodyPacketSites (Packet tick bound)
open NativeGroupCuts (Group)
open NativeMixedFrameBoundaries (packets packetCost)
open AffordablePlacement (Container span)

theorem distinct (t : ClockTree) : Function.Injective (tick (t:=t)) := by
  intro x y eq
  induction x with
  | @first l r w =>
    cases y with
    | first => rfl
    | last | left | right => simp only [tick,span] at eq; omega
  | @last l r w =>
    cases y with
    | last => rfl
    | first => simp only [tick,span] at eq; omega
    | left p | right p => have := bound p; simp only [tick,span] at eq; omega
  | @left l r w p ih =>
    cases y with
    | first => simp only [tick] at eq; omega
    | last | right => have := bound p; simp only [tick,span] at eq; omega
    | left z => exact congrArg Group.left (ih (Nat.add_right_cancel eq))
  | @right l r w p ih =>
    cases y with
    | first => simp only [tick] at eq; omega
    | last => have := bound p; simp only [tick,span] at eq; omega
    | left z => have := bound z; simp only [tick] at eq; omega
    | right z => exact congrArg Group.right (ih (Nat.add_right_cancel (Nat.add_right_cancel eq)))

theorem listed_once (t : ClockTree) : (packets t).Nodup := by
  induction t with
  | vertex => exact List.nodup_nil
  | join l w r il ir =>
    have left : ((packets l).map (Group.left (r:=r) (w:=w))).Nodup :=
      il.map (fun _ _ h => Group.left.inj h)
    have right : ((packets r).map (Group.right (l:=l) (w:=w))).Nodup :=
      ir.map (fun _ _ h => Group.right.inj h)
    simp only [packets,List.nodup_cons,List.mem_cons,List.mem_append,List.mem_map,List.nodup_append] at *
    exact ⟨by simp,by simp,left,right,by rintro _ ⟨_,_,rfl⟩ _ ⟨_,_,rfl⟩ h; cases h⟩

open ExecutableFrontend (InputEdges SourceMask)
open NativeGraftedClocks (Forest)
open NativeGraftedNames (Directory)
open NativeMemoryGraft (Fees)
open NativeMemoryJobs (Handle capacity)
open NativeCertificateRestrictions (Node)
open NativeRetimeMixedService (Offer adjacent buckets)
open NativeGraftInnerSources (Shape old)
open NativeGraftPacketHosts (host)
variable {n m : Nat} {s : Fin n} {es : InputEdges n m ℝ≥0} {mask : SourceMask es s} {q : mask.Quotient}
  {limit : Nat} {ε : ℝ≥0} {f : Forest (NativeGraftPhysicalRouter.canonical q limit ε)}
  {d : Directory _ f} {fees : Fees q ε} (out : NativeMemoryGraft.Output f d fees)
  (eps : 0<ε) (C : Nat) (cp : 0<C) (δ : ℝ≥0) (η : ℝ) (i : Fin f.roots.size)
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
local notation "lanes" => NativeLaneAnchors.tree micro ((first).trees i.val)
local notation "frame" => NativeAssignedPromotedJobs.frames q P fresh δ src valid δ.coe_nonneg large η micro
local notation "Y" => NativeAssignedPromotedJobs.family q P fresh δ src valid δ.coe_nonneg large η micro np
local notation "tag" => NativeFiberJobs.handle Y T
local notation "own" => NativeAssignedPromotedOwners.Owns q P fresh δ src valid δ.coe_nonneg large η
local notation "phases" => NativeAssignedPromotedOwners.ticks q P fresh δ src valid δ.coe_nonneg large η micro
local notation "base" => NativeAssignedPromotedSourceBills.quote out eps C cp
local notation "state" => NativeGraftCombinedRoster.state bank
local notation "origin" => NativeMemoryCertificateOrigins.origin out eps
local notation "rows" => fun pkt : Packet lanes =>
  NativeAssignedPromotedSourceBills.selected out eps C cp δ src valid δ.coe_nonneg large η micro i.val (tick pkt)
variable (c : Container ((NativePreplacementGraft.build C cp out eps).trees i.val))

def entries : List (Packet lanes) := by
  classical
  exact (packets lanes).filter fun pkt => ∃a∈rows pkt, own i.val c a

local notation "group" => entries out eps C cp δ η i c

theorem unique : (group).Nodup := (listed_once lanes).filter _

theorem multiplicity : (group).length≤2 := by
  classical
  let xs := (group).toFinset
  have subset : xs.image tick ⊆ phases i.val c := by
    intro k inside
    obtain ⟨pkt,member,rfl⟩ := Finset.mem_image.mp inside
    obtain ⟨a,selected,owns⟩ := of_decide_eq_true (List.mem_filter.mp (List.mem_toFinset.mp member)).2
    have listed := (NativeAssignedPromotedHostDebits.seat out eps C cp δ η i pkt a selected).1
    have atTick := (of_decide_eq_true (List.mem_filter.mp selected).2).2
    apply List.mem_toFinset.mpr
    exact List.mem_map.mpr ⟨a,List.mem_filter.mpr ⟨listed,decide_eq_true owns⟩,atTick⟩
  have cap := (Finset.card_le_card subset).trans (NativeAssignedPromotedOwners.multiplicity q P fresh δ src valid δ.coe_nonneg large η micro i.val c)
  rw [Finset.card_image_of_injective _ (distinct lanes)] at cap
  exact (List.toFinset_card_of_nodup (unique out eps C cp δ η i c)).symm.le.trans cap

variable (offers : List (Offer (OriginalRows.graph (HardeningPipeline.edges q.numerical))
  (NativeCappedMemory.anchors q (NativeRadialCompiler.parameters q.addresses.size) (NativePreplacementGraft.build C cp out eps))))
local notation "fare" => fun x y => (adjacent base (buckets offers) x y).amount
local notation "cost" => packetCost fare (frame i.val) (tag i)

private theorem sum_le {A : Type*} (xs : List A) (cost_ : A→ℝ) (cap : ℝ)
    (h : ∀a∈xs,cost_ a≤cap) : (xs.map cost_).sum≤xs.length*cap := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    rw [add_comm ((xs.length:ℝ)*cap) cap]
    exact add_le_add (h x List.mem_cons_self) (ih (fun a ha => h a (List.mem_cons_of_mem _ ha)))

private theorem owners (positive : 0<c.height) {p : Packet lanes} (yes : p∈group) :
    (host p).height=c.height ∧ ∀a∈rows p,own i.val c a := by
  classical
  obtain ⟨a,atA,owns⟩ := of_decide_eq_true (List.mem_filter.mp yes).2
  exact NativeAssignedPromotedHostDebits.shared out eps C cp δ η i p c positive a atA owns

private theorem free (positive : 0<c.height)
    (one : NativeAssignedPromotedSourceCover.Single out eps C cp δ η i c) : ((group).map cost).sum=0 := by
  apply List.sum_eq_zero fun x hx => ?_
  obtain ⟨pkt,yes,rfl⟩ := List.mem_map.mp hx
  apply NativeAssignedPromotedHostDebits.zero_price out eps C cp δ η i pkt offers
  intro a ra b rb
  have all := (owners out eps C cp δ η i c positive yes).2
  exact NativeAssignedPromotedSourceCover.single_coordinates out eps C cp δ η i c one a b
    (NativeAssignedPromotedHostDebits.seat out eps C cp δ η i pkt a ra).1
    (NativeAssignedPromotedHostDebits.seat out eps C cp δ η i pkt b rb).1 (all a ra) (all b rb)

private theorem covered (positive : 0<c.height) {r : Fin (NativeGraftCombinedNames.Count q)} {t : Shape q}
    (registered : (state).trees.get r=some t) (u : Node t)
    (inside : ∀p∈group,∀a∈rows p,old q (origin (copy a))∈u.tree.leaves) :
    ((group).map cost).sum≤4*(u.tree.links.map (fun e => (e.id:ℝ))).sum/c.height := by
  let mass := (u.tree.links.map (fun e => (e.id:ℝ))).sum
  have bound (p : Packet lanes) (yes : p∈group) : cost p≤2*mass/c.height := by
    have paid := NativeAssignedPromotedSourceBills.bounded out eps C cp δ src valid δ.coe_nonneg large η micro np offers i p r t registered u (inside p yes)
    rwa [(owners out eps C cp δ η i c positive yes).1] at paid
  have nonneg : 0≤mass := List.sum_nonneg (fun x h => by obtain ⟨e,_,rfl⟩ := List.mem_map.mp h; exact e.id.coe_nonneg)
  have count : ((group).length:ℝ)≤2 := by exact_mod_cast multiplicity out eps C cp δ η i c
  exact (sum_le group cost _ bound).trans ((mul_le_mul_of_nonneg_right count (by positivity : 0≤2*mass/c.height)).trans_eq (by dsimp only [mass]; ring))

/-- All nonzero payments of this owner are charged together to four
traversals of one actual source subtree, normalized at its observed unit. -/
theorem funded (positive : 0<c.height) :
    ((group).map cost).sum=0 ∨ ∃ r, ∃ t : Shape q, (state).trees.get r=some t ∧ ∃ u : Node t,
      (∀ pkt∈group,∀a∈rows pkt,old q (origin (copy a))∈u.tree.leaves) ∧
      ((group).map cost).sum≤4*(u.tree.links.map (fun e => (e.id:ℝ))).sum/c.height := by
  classical
  by_cases populated : ∃ p, p∈group
  swap
  · left
    have empty := List.eq_nil_iff_forall_not_mem.mpr (fun p h => populated ⟨p,h⟩)
    rw [empty]; rfl
  have all {p : Packet lanes} (h : p∈group) := owners out eps C cp δ η i c positive h
  rcases NativeAssignedPromotedSourceCover.actual_cover out eps C cp δ η i c positive with one | ⟨o,price,contains⟩
  · exact .inl (free out eps C cp δ η i c offers positive one)
  · obtain ⟨pkt,yes⟩ := populated
    obtain ⟨a,atA,owns⟩ := of_decide_eq_true (List.mem_filter.mp yes).2
    have active := contains a (NativeAssignedPromotedHostDebits.seat out eps C cp δ η i pkt a atA).1 owns
    obtain ⟨r,t,stored,u,support,_,_⟩ := NativePreplacementHostBills.funded bank eps C cp o (price ▸ positive) ⟨_,active⟩
    have inside (p : Packet lanes) (real : p∈group) (x : Handle q fresh) (hit : x∈rows p) :
        old q (origin (copy x))∈u.tree.leaves :=
      support _ (contains x (NativeAssignedPromotedHostDebits.seat out eps C cp δ η i p x hit).1 ((all real).2 x hit))
    exact .inr ⟨r,t,stored,u,inside,covered out eps C cp δ η i c offers positive stored u inside⟩

local notation "roots" => NativeCatalogBoundaries.trees (NativeShadowMerge.records q limit)
local notation "treeOf" => NativeGraftCombinedForest.tree bank
local notation "available" => NativePreplacementClocks.hosts C cp
local notation "sourceAt" => fun a => (NativeMemoryCertificateOrigins.raw out eps (copy a)).getD
  (NativeMemoryCertificateOrigins.defaultVertex (q:=q))

/-- Both extremes of a charged physical container are paid by the same
host issued by the native calibration, in its actual denomination. -/
theorem issued (positive : 0<c.height) :
    ((group).map cost).sum=0 ∨
    ∃ t∈roots, ∃ h∈available (treeOf t), h.level.now.tape.unit=c.height ∧
      (∀p∈group,∀a∈rows p,old q (origin (copy a))∈h.source.tree.leaves) ∧
      ((group).map cost).sum≤4*NativePreplacementClocks.ratio h := by
  classical
  rcases NativeAssignedPromotedSourceCover.actual_cover out eps C cp δ η i c positive with one | ⟨o,price,contains⟩
  · exact .inl (free out eps C cp δ η i c offers positive one)
  by_cases populated : ∃p,p∈group
  swap
  · left
    have empty := List.eq_nil_iff_forall_not_mem.mpr (fun p h => populated ⟨p,h⟩)
    rw [empty]; rfl
  have inside (p : Packet lanes) (yes : p∈group) (a : Handle q fresh) (hit : a∈rows p) :
      o.original eps (sourceAt a) := contains a
        (NativeAssignedPromotedHostDebits.seat out eps C cp δ η i p a hit).1
        ((owners out eps C cp δ η i c positive yes).2 a hit)
  obtain ⟨pkt,yes⟩ := populated
  obtain ⟨a,hit,_⟩ := of_decide_eq_true (List.mem_filter.mp yes).2
  obtain ⟨t,listed,h,stock,unit,all⟩ := NativePreplacementHostBills.issued bank eps C cp o
    (price ▸ positive) ⟨_,inside pkt yes a hit⟩
  have width := unit.trans price
  obtain ⟨r,registered⟩ := NativePreplacementHostBills.stored bank eps t listed
  have names (p : Packet lanes) (mem : p∈group) (a : Handle q fresh) (hit : a∈rows p) :
      old q (origin (copy a))∈h.source.tree.leaves := all _ (inside p mem a hit)
  have paid := covered out eps C cp δ η i c offers positive registered h.source names
  exact .inr ⟨t,listed,h,stock,width,names,paid.trans_eq (by
    unfold NativePreplacementClocks.ratio NativePreplacementClocks.weight
    rw [width]
    ring)⟩

end UndirectedSSSP.NativeAssignedPromotedPacketAccounts
