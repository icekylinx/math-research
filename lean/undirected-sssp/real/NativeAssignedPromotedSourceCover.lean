import NativeAssignedPromotedPortHolds
import NativePreplacementPortCopies
import NativePreplacementHostBills

/-! Resolve the source of each actual assigned/promoted handle at the old
callback that its first-pass seat came from. All live handles of the same
physical container share one source owner or one original callback packet. -/
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1500000
namespace UndirectedSSSP.NativeAssignedPromotedSourceCover
open scoped NNReal
open NativeCappedForest (ClockTree)
open NativeRetimePayment (Fits forward)
open NativePreplacementForkSupport (Owner)
open NativeWideDefining (Vertex)
open AffordablePlacement (Container)
open NativeAssignedPromotedPortHolds (AtRoot)
open OrderedCuts (Location rank)
open MarkTree (Site)

private theorem before {T U : Nat→ClockTree} {V : Type*} (fit : ∀i,Fits (T i) (U i))
    (get : ∀i,Site (T i)→Option V) (x : Location T) (i : Nat) (c : Container (U i)) (v : V)
    (found : get x.tree x.site=some v) (on : AtRoot i c (NativeForestRetime.move fit x)) :
    ∃ u : Site (T i), get i u=some v ∧ c.Holds (forward (fit i) u) := by
  obtain ⟨j,y⟩ := x
  obtain ⟨eq,holds⟩ := on
  change j=i at eq
  subst i
  exact ⟨y,found,holds⟩

open ExecutableFrontend (InputEdges SourceMask)
open NativeShadowSeeds (seed back)
open NativeMemoryGraft (Piece Fees install)
open NativeGraftedNames (Book Directory)
open NativeGraftedClocks (Forest)
open NativeMemoryJobs (Handle capacity)
open NativeBufferedHostOwners (Tagged erase)
open NativeZeroGraft (plain item put)
open NativePreplacementGraft (clock shell patch)
open NativeMemoryCopies (drop)
variable {n m : Nat} {s : Fin n} {es : InputEdges n m ℝ≥0} {mask : SourceMask es s} {q : mask.Quotient}
  {limit : Nat} {ε : ℝ≥0} {f : Forest (NativeGraftPhysicalRouter.canonical q limit ε)}
  {d : Directory _ f} {fees : Fees q ε} (out : NativeMemoryGraft.Output f d fees) (eps : 0<ε) (C : Nat) (cp : 0<C)
local notation "bank" => NativeGraftPhysicalRouter.canonical q limit ε
local notation "old" => out.forest eps
local notation "fresh" => NativePreplacementGraft.build C cp out eps
local notation "clocks" => NativePreplacementGraft.trees out C cp
local notation "fit" => NativePreplacementGraft.fits C cp out eps
local notation "copy" => NativePreplacementRoster.copy q old clocks fit (fresh).shapes (fresh).positive
local notation "loc" => NativeMemoryCertificateOrigins.location out eps
local notation "read" => NativeMemoryCertificateOrigins.raw out eps
local notation "P" => NativeRadialCompiler.parameters q.addresses.size
local notation "field" => NativeBufferedScaleSlots.slots bank C cp
local notation "dir" => NativeInnerScaleSlots.directory bank C cp
local notation "units" => patch bank dir
local notation "shape" => shell bank field
local notation "actual" => NativeBufferedHostOwners.run q limit
local notation "roster" => NativeMemoryJobs.orderedRoster q P fresh
local notation "zero" => (0 : Fin (capacity q fresh))
local notation "valid" => NativeAssignedCalibratedJobs.roots out eps C cp
local notation "large" => NativeAssignedCalibratedJobs.guard_ok q.addresses.size

private theorem transport {slot : Option (Piece fees bank)} {tree : ClockTree} (one : Book bank)
    (t : Tagged (NativeGraftSourceProgram.oldCount q)) (raw : erase t=one.root.raw)
    (listed : one.root.raw∈NativeBufferedForest.run q limit) (got : slot=some (install fees one))
    (eq : tree=clock bank (install fees one) field dir t)
    (fitted : Fits (NativeMemoryGraft.optTree slot) tree) (c : Container tree) (v : Vertex q)
    (u : Site (NativeMemoryGraft.optTree slot)) (found : NativeMemoryGraft.optSource slot u=some v)
    (on : c.Holds (forward fitted u)) :
    ∃ x : Site (plain one.root.shell), NativeShadowGroups.embed q v ∈ (item one.root.shell x).raw.leaves ∧
      NativePreplacementPortOwners.Held bank eps C cp fees one t raw listed (eq ▸ c) x v := by
  subst slot
  subst tree
  exact NativePreplacementPortCopies.physical bank eps C cp fees one t raw listed c u v found on

variable (δ : ℝ≥0) (η : ℝ)
local notation "owns" => NativeAssignedPromotedOwners.Owns q P fresh δ zero valid δ.coe_nonneg large η
local notation "sourceAt" => fun a => (read (copy a)).getD (NativeMemoryCertificateOrigins.defaultVertex (q:=q))

theorem live (a : Handle q fresh) (listed : a∈roster) : NativeMemoryJobs.enabled q P old (copy a)=true := by
  have registered := (NativeMemoryJobs.physicalRoster_perm q P fresh).mem_iff.mpr
    ((NativeMemoryJobs.orderedRoster_members q P fresh a).mp listed)
  have orig := List.mem_map_of_mem (f:=copy) registered
  have eq : (NativeMemoryJobs.physicalRoster q P fresh).map copy=NativeMemoryJobs.physicalRoster q P old :=
    NativePreplacementRoster.copies q P old clocks fit (fresh).shapes (fresh).positive
  rw [eq] at orig
  exact ((NativeMemoryJobs.roster_exact q P old (copy a)).mp
    ((NativeMemoryJobs.physicalRoster_perm q P old).mem_iff.mp orig)).2

private theorem named (a : Handle q fresh) (listed : a∈roster) : read (copy a)=some (sourceAt a) := by
  obtain ⟨v,found,_⟩ := NativeMemoryCertificateOrigins.found out eps (copy a) (live out eps C cp a listed)
  simp only [found,Option.getD_some]

private theorem recovered (i : Fin f.roots.size) (c : Container ((fresh).trees i.val))
    (a : Handle q fresh) (listed : a∈roster) (isOwner : owns i.val c a) :
    ∃ u : Site ((old).trees i.val), NativeGraftOrigins.origin out eps i.val u=some (sourceAt a) ∧
      c.Holds (forward (fit i.val) u) := by
  have on := NativeAssignedPromotedPortHolds.actual q P fresh δ zero valid δ.coe_nonneg large η i.val c a isOwner
  have moved : NativeMarkedFiberJobs.location (fresh).count (fresh).names (fresh).fallback (drop a) =
      NativeForestRetime.move fit (loc (copy a)) := NativeForestRetime.located fit (old).names (old).count (old).fallback (drop a)
  rw [moved] at on
  exact before fit (NativeGraftOrigins.origin out eps) (loc (copy a)) i.val c _ (named out eps C cp a listed) on

def Single (i : Fin f.roots.size) (c : Container ((fresh).trees i.val)) : Prop :=
    let one := NativeGraftedNames.book f.roots[i]
    ∃ t∈actual, ∃ raw : erase t=one.root.raw, ∃ u : Site (put units (shape t) none),
      c.height=(NativeMemoryGraft.row fees one (rank u)).price ∧
      ∀ a∈roster, owns i.val c a →
        ∃ x : Site (plain one.root.shell), NativeShadowGroups.embed q (sourceAt a)∈(item one.root.shell x).raw.leaves ∧
          forward (NativePreplacementGraft.inner_fit bank C cp (install fees one) eps t raw (f.member i))
            (one.root.site x (sourceAt a))=u

/-- The common mounted root equation and the physical slot behind every
ordered occurrence of this owner. -/
theorem mounted (i : Fin f.roots.size) (c : Container ((fresh).trees i.val)) :
    let one := NativeGraftedNames.book f.roots[i]
    ∃t∈actual,∃raw : erase t=one.root.raw,
      ∃eq : (fresh).trees i.val=clock bank (install fees one) field dir t,
        ∀a∈roster,owns i.val c a→
          ∃x : Site (plain one.root.shell),NativeShadowGroups.embed q (sourceAt a)∈(item one.root.shell x).raw.leaves ∧
            NativePreplacementPortOwners.Held bank eps C cp fees one t raw (f.member i) (eq ▸ c) x (sourceAt a) := by
  let one := NativeGraftedNames.book f.roots[i]
  obtain ⟨t,member,raw,e⟩ := NativePreplacementGraft.root_clock C cp out i
  have eq : (fresh).trees i.val=clock bank (install fees one) field dir t := e
  refine ⟨t,member,raw,eq,?_⟩
  intro a listed atC
  obtain ⟨u,found,held⟩ := recovered out eps C cp δ η i c a listed atC
  exact transport eps C cp one t raw (f.member i) (out.get i) eq (fit i.val) c _ u found held

/-- The owner is fixed before the roster is scanned. In the callback case,
each copy of that owner is traced to one common leaf of the pre-packet tree. -/
theorem actual_cover (i : Fin f.roots.size) (c : Container ((fresh).trees i.val)) (positive : 0<c.height) :
    Single out eps C cp δ η i c ∨
    (∃ o : Owner bank C cp, o.unit=c.height ∧ ∀ a∈roster, owns i.val c a → o.original eps (sourceAt a)) := by
  let one := NativeGraftedNames.book f.roots[i]
  obtain ⟨t,member,raw,eq,each⟩ := mounted out eps C cp δ η i c
  let v : Container (clock bank (install fees one) field dir t) := eq ▸ c
  have height {T U : ClockTree} (h : T=U) (d : Container T) : (h ▸ d : Container U).height=d.height := by cases h; rfl
  have amount : v.height=c.height := height eq c
  rcases NativePreplacementForkSupport.registered bank C cp eps fees one t raw member (f.member i) v (amount ▸ positive)
    with ⟨u,price,support⟩ | ⟨o,price,support⟩
  · refine .inl ⟨t,member,raw,u,amount.symm.trans price,?_⟩
    intro a listed on
    obtain ⟨x,ins,paid⟩ := each a listed on
    exact ⟨x,ins,support x _ paid⟩
  · refine .inr ⟨o,price.trans amount,?_⟩
    intro a listed on
    obtain ⟨x,ins,paid⟩ := each a listed on
    exact support x _ ins paid

def Coincident (i : Fin f.roots.size) (c : Container ((fresh).trees i.val)) : Prop :=
    let one := NativeGraftedNames.book f.roots[i]
    ∃ t∈actual, ∃ raw : erase t=one.root.raw, ∃ u : Site (put units (shape t) none),
      ∀ a∈roster, owns i.val c a →
        ∃ x : Site (plain one.root.shell), NativeShadowGroups.embed q (sourceAt a)∈(item one.root.shell x).raw.leaves ∧
          forward (NativePreplacementGraft.inner_fit bank C cp (install fees one) eps t raw (f.member i))
            (one.root.site x (sourceAt a))=u

theorem coincident_coordinates (i : Fin f.roots.size) (c : Container ((fresh).trees i.val))
    (single : Coincident out eps C cp δ η i c) (a b : Handle q fresh) (ra : a∈roster) (rb : b∈roster)
    (oa : owns i.val c a) (ob : owns i.val c b) :
    let pts := NativeCappedMemory.anchors q P fresh
    pts.site a=pts.site b ∧ pts.offset a=pts.offset b := by
  obtain ⟨t,_,raw,u,all⟩ := single
  obtain ⟨x,hx,atX⟩ := all a ra oa
  obtain ⟨y,hy,atY⟩ := all b rb ob
  let one := NativeGraftedNames.book f.roots[i]
  let fitted := NativePreplacementGraft.inner_fit bank C cp (install fees one) eps t raw (f.member i)
  have inj : Function.Injective (forward fitted) := fun l r h =>
    (NativeRetimePayment.inverse fitted l).symm.trans
      ((congrArg (NativeRetimePayment.backward fitted) h).trans (NativeRetimePayment.inverse fitted r))
  have equal := inj (atX.trans atY.symm)
  obtain ⟨site,offset⟩ := NativeGraftMicroCoordinates.sites one.root eps (f.member i) _ _ x y hx hy equal
  have src := NativeMemoryCertificateOrigins.projection out eps (copy a) (live out eps C cp a ra)
  have dst := NativeMemoryCertificateOrigins.projection out eps (copy b) (live out eps C cp b rb)
  exact ⟨src.1.symm.trans (site.trans dst.1),src.2.symm.trans (offset.trans dst.2)⟩

theorem single_coordinates (i : Fin f.roots.size) (c : Container ((fresh).trees i.val))
    (single : Single out eps C cp δ η i c) (a b : Handle q fresh) (ra : a∈roster) (rb : b∈roster)
    (oa : owns i.val c a) (ob : owns i.val c b) :
    let pts := NativeCappedMemory.anchors q P fresh
    pts.site a=pts.site b ∧ pts.offset a=pts.offset b := by
  obtain ⟨t,held,raw,u,_,all⟩:=single
  exact coincident_coordinates out eps C cp δ η i c ⟨t,held,raw,u,all⟩ a b ra rb oa ob

theorem same_start (a b : Handle q fresh) (ra : a∈roster) (rb : b∈roster)
    (same : let start := NativeAssignedPromotedJobs.start q P fresh δ zero valid δ.coe_nonneg large
      OrderedCuts.original (start a)=OrderedCuts.original (start b)) :
    let pts := NativeCappedMemory.anchors q P fresh
    pts.site a=pts.site b ∧ pts.offset a=pts.offset b := by
  let prior := NativeMarkedFiberJobs.location (fresh).count (fresh).names (fresh).fallback
  have active (x : Handle q fresh) (h : x∈roster) :
      NativeMarkedFiberJobs.live (fresh).count (fresh).names (drop x)=true :=
    (Bool.and_eq_true_iff.mp ((NativeMemoryJobs.roster_exact q P fresh x).mp
      ((NativeMemoryJobs.orderedRoster_members q P fresh x).mp h)).2).1
  have ids : OrderedCuts.original (prior (drop a))=OrderedCuts.original (prior (drop b)) := by
    apply NativeAssignedRegularCoverage.original_keys q P fresh δ zero valid δ.coe_nonneg large (drop a) (drop b)
      (active a ra) (active b rb)
    dsimp only at same
    unfold NativeAssignedPromotedJobs.start at same
    rw [NativeAssignedRegularExecution.installed q P fresh δ zero valid δ.coe_nonneg large
      (fun _ => 0) (fun _ => 0)] at same
    exact same
  have orig (x : Handle q fresh) : OrderedCuts.original (prior (drop x))=OrderedCuts.original (loc (copy x)) := by
    have moved : prior (drop x)=NativeForestRetime.move fit (loc (copy x)) :=
      NativeForestRetime.located fit (old).names (old).count (old).fallback (drop x)
    exact (congrArg OrderedCuts.original moved).trans (NativeForestRetime.numbered fit _)
  have atLeaf := NativeMarkedFiberJobs.key_inj (old).trees ((orig a).symm.trans (ids.trans (orig b)))
  have id := congrArg (fun z : Location (old).trees => NativeShadowGroups.embed q
    ((NativeGraftOrigins.origin out eps z.tree z.site).getD (NativeMemoryCertificateOrigins.defaultVertex (q:=q)))) atLeaf
  have src := NativeMemoryCertificateOrigins.projection out eps (copy a) (live out eps C cp a ra)
  have dst := NativeMemoryCertificateOrigins.projection out eps (copy b) (live out eps C cp b rb)
  exact ⟨src.1.symm.trans ((congrArg (NativePlanningLegs.points q).site id).trans dst.1),
    src.2.symm.trans ((congrArg (NativePlanningLegs.points q).offset id).trans dst.2)⟩

end UndirectedSSSP.NativeAssignedPromotedSourceCover
