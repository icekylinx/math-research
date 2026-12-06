import NativeAssignedCombinedLedger

/-! Every unpaid adjacency is nevertheless covered by the actual combined
certificate of its root. Its fallback quote is bounded by an indexed
two-name restriction of that certificate, in either source order. -/
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 620000
namespace UndirectedSSSP.NativeAssignedFallbackSource
open scoped NNReal
open NativeMergeHierarchy (Tree Link State Valid)
open NativeCertificateRestrictions (Node)

private theorem pair {A : Type*} (ls : List A) (a b : A) (p : ls.Perm [a,b]) :
    ls=[a,b] ∨ ls=[b,a] := by
  cases ls with
  | nil => have h := p.length_eq;simp at h
  | cons k ks =>
    rcases List.mem_cons.mp (p.mem_iff.mp List.mem_cons_self) with rfl|kb
    · exact .inl (congrArg (List.cons k) p.cons_inv.eq_singleton)
    · obtain rfl := List.mem_singleton.mp kb
      have h : (k::ks).Perm [k,a] := p.trans (List.Perm.swap ..)
      exact .inr (congrArg (List.cons k) h.cons_inv.eq_singleton)

theorem diameter {n : Nat} {I W : Type*} (s : State n I W) (v : Valid s) (fee : Link n I W→ℝ≥0)
    (root : Fin n) (t : Tree n I W) (stored : s.trees.get root=some t) (u : Node t) (x y : Fin n)
    (hx : x∈u.tree.leaves) (hy : y∈u.tree.leaves) :
    (NativeCertificateMetricCache.query s v fee x y:ℝ)≤2*(u.tree.links.map (fun e => (fee e:ℝ))).sum := by
  let keep := fun _ : Fin n => true
  let xs := NativeCertificateCachedBills.selected s t id [x,y] keep u
  have perm : xs.Perm [x,y] := by
    simpa [keep,hx,hy] using NativeCertificateCachedBills.selected_perm s v fee t id [x,y] keep u
  have funds : NativeCertificateCachedBills.bill s v fee id xs≤_ :=
    NativeCertificateCachedBills.local_budget s v fee root t stored id [x,y] keep u
  rcases pair xs x y perm with eq|eq
  · simpa [eq,NativeCertificateCachedBills.bill] using funds
  · rw [NativeCertificateMetricLaws.symmetric s v fee x y]
    simpa [eq,NativeCertificateCachedBills.bill] using funds

open ExecutableFrontend (InputEdges SourceMask)
open NativeGraftedClocks (Forest)
open NativeGraftedNames (Directory)
open NativeMemoryGraft (Fees)
open NativeMemoryJobs (Handle capacity)
open NativeReserveMetricBounds (names)
open NativeAssignedOuterPurchases (word)
open NativeRetimeMixedService (adjacent buckets)
open NativeGraftInnerSources (Shape old)
open MarkTree (Site)
variable {n m : Nat} {s : Fin n} {es : InputEdges n m ℝ≥0} {mask : SourceMask es s} {q : mask.Quotient}
  {limit : Nat} {ε : ℝ≥0}
  {f : Forest (NativeGraftPhysicalRouter.canonical q limit ε)} {d : Directory _ f} {fees : Fees q ε}
  (out : NativeMemoryGraft.Output f d fees) (eps : 0<ε) (C : Nat) (cp : 0<C)
local notation "D" => out.forest eps
local notation "fresh" => NativePreplacementGraft.build C cp out eps
local notation "P" => NativeRadialCompiler.parameters q.addresses.size
local notation "T" => NativeRoles.table (NativeGroupedSolve.geometry q P)
local notation "clocks" => NativePreplacementGraft.trees out C cp
local notation "fit" => NativePreplacementGraft.fits C cp out eps
local notation "copy" => NativePreplacementRoster.copy q D clocks fit (fresh).shapes (fresh).positive
local notation "bank" => NativeGraftPhysicalRouter.canonical q limit ε
local notation "state" => NativeGraftCombinedRoster.state bank
local notation "origin" => NativeMemoryCertificateOrigins.origin out eps
local notation "base" => NativeAssignedPromotedSourceBills.quote out eps C cp
local notation "H" => Handle q fresh
variable (δ : ℝ≥0) (η : ℝ)
local notation "micro" => NativeMemoryRegistration.micro q
local notation "np" => NativeMemoryRegistration.micro_positive q
local notation "good" => NativeAssignedCalibratedJobs.roots out eps C cp
local notation "large" => NativeAssignedCalibratedJobs.guard_ok q.addresses.size
local notation "seed" => (0 : Fin (capacity q fresh))
local notation "Y" => NativeAssignedPromotedJobs.family q P fresh δ seed good δ.coe_nonneg large η micro np
local notation "label" => NativeFiberJobs.handle Y T
local notation "store" => NativeAssignedPhysicalOffers.inventory out eps C cp δ η
local notation "paid" => adjacent base (buckets store)
local notation "live" => NativeMemoryJobs.enabled q P D
local notation "home" => NativeMemoryCertificateOrigins.location out eps

private theorem occurs {A : Type} (t : NativeCappedForest.ClockTree) (name : Site t→Option A) (a : A)
    (member : a∈names t name) : ∃x,name x=some a := by
  induction t with
  | vertex b =>
    refine ⟨.vertex b,?_⟩
    symm
    simpa [names,NativeColdLeaves.listed] using member
  | join l w r il ir =>
    simp only [names,NativeColdLeaves.listed,List.filterMap_append,List.mem_append] at member
    rcases member with left|right
    · obtain ⟨x,h⟩ := il _ left;exact ⟨.left x,h⟩
    · obtain ⟨x,h⟩ := ir _ right;exact ⟨.right x,h⟩

variable (i : Fin f.roots.size)
private theorem source (a : H) (found : a∈names ((Y).trees i.val) (label i)) :
    live (copy a)=true ∧ (home (copy a)).tree=i.val := by
  obtain ⟨site,read⟩ := occurs _ _ a found
  obtain ⟨_,active,real,placed⟩ := (NativeFiberJobs.handle_iff Y T i site a).mp read
  have ticket : a.role∈NativeRoles.tickets T :=
    (NativeRoles.ticket_iff T a.role.site a.role.role).mpr (List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp real).2)
  have reg := (NativeMemoryJobs.physicalRoster_perm q P fresh).mem_iff.mpr
    ((NativeMemoryJobs.roster_exact q P fresh a).mpr ⟨ticket,active⟩)
  have cpReg := List.mem_map_of_mem (f:=copy) reg
  have equal : (NativeMemoryJobs.physicalRoster q P fresh).map copy=NativeMemoryJobs.physicalRoster q P D :=
    NativePreplacementRoster.copies q P D clocks fit (fresh).shapes (fresh).positive
  rw [equal] at cpReg
  have certified := ((NativeMemoryJobs.roster_exact q P D (copy a)).mp
    ((NativeMemoryJobs.physicalRoster_perm q P D).mem_iff.mp cpReg)).2
  have atRoot : (NativeAssignedPromotedJobs.start q P fresh δ seed good δ.coe_nonneg large a).tree=i.val :=
    congrArg Prod.fst placed
  have a1 := NativeAssignedPromotedJobs.original_root q P fresh δ seed good δ.coe_nonneg large a
  have a2 := NativePreplacementRoster.old_home q D clocks fit (fresh).shapes (fresh).positive a
  exact ⟨certified,(a1.trans a2).symm.trans atRoot⟩

def cached (x y : H) := (NativeMemoryPhysicalRoutes.quotes q P D (copy x) (copy y)).amount

def endpoint (x : H) := old q (origin (copy x))

theorem located :
    ∃ r,∃ t : Shape q,(state).trees.get r=some t ∧ ∀e∈word out eps C cp δ η i,
      ((paid e.2.1 e.2.2).amount:ℝ)≤(cached out eps C cp e.2.1 e.2.2:ℝ) ∧
      cached out eps C cp e.2.1 e.2.2=NativeGraftCombinedMetric.query bank eps
        (endpoint out eps C cp e.2.1) (endpoint out eps C cp e.2.2) ∧
      endpoint out eps C cp e.2.1∈t.leaves ∧ endpoint out eps C cp e.2.2∈t.leaves := by
  obtain ⟨r,t,stored,inside⟩ := NativeRetimeComponentGeometry.component out eps i
  refine ⟨r,t,stored,?_⟩
  intro e hit
  let x := e.2.1
  let y := e.2.2
  have ordered := List.mem_map_of_mem (f:=Prod.snd) hit
  change e.2∈(NativeAdjacentBoundaries.edges ((Y).trees i.val) (label i)).map Prod.snd at ordered
  rw [NativeAdjacentBoundaries.partition] at ordered
  obtain ⟨left,right⟩ := List.of_mem_zip ordered
  obtain ⟨vx,hx⟩ := source out eps C cp δ η i x left
  obtain ⟨vy,hy⟩ := source out eps C cp δ η i y (List.mem_of_mem_tail right)
  have ox := inside (copy x) vx hx
  have oy := inside (copy y) vy hy
  let fallback := NativeMemoryPhysicalRoutes.fallback q P D
  have oldPrice : (NativeMemoryPhysicalRoutes.quotes q P D (copy x) (copy y)).amount=NativeGraftCombinedMetric.query bank eps
      (old q (origin (copy x))) (old q (origin (copy y))) := by
    change (NativeGraftPhysicalRouter.run q P D fallback limit ε (copy x) (copy y)).amount=_
    rw [NativeGraftPhysicalRouter.installed _ _ _ _ limit ε eps]
    exact NativeGraftPhysicalRouter.select q P D bank eps fallback _ _
      (NativeMemoryCertificateLocal.decoded out eps _ vx) (NativeMemoryCertificateLocal.decoded out eps _ vy)
      (NativeMemoryCertificateLocal.fits out eps _ vx) (NativeMemoryCertificateLocal.fits out eps _ vy) stored ox oy
  refine ⟨?_,oldPrice,ox,oy⟩
  exact_mod_cast (NativeRetimeMixedService.cheaper base (buckets store) x y).trans (NativeAssignedPromotedSourceBills.quote_le out eps C cp x y)

theorem component :
    ∃r,∃t : Shape q,(state).trees.get r=some t ∧
      ∀e∈word out eps C cp δ η i,((paid e.2.1 e.2.2).amount:ℝ)≤2*(t.links.map (fun z => (z.id:ℝ))).sum := by
  obtain ⟨r,t,stored,inside⟩ := NativeRetimeComponentGeometry.component out eps i
  refine ⟨r,t,stored,?_⟩
  intro e hit
  let x := e.2.1
  let y := e.2.2
  have ordered := List.mem_map_of_mem (f:=Prod.snd) hit
  change e.2∈(NativeAdjacentBoundaries.edges ((Y).trees i.val) (label i)).map Prod.snd at ordered
  rw [NativeAdjacentBoundaries.partition] at ordered
  obtain ⟨left,right⟩ := List.of_mem_zip ordered
  obtain ⟨vx,hx⟩ := source out eps C cp δ η i x left
  obtain ⟨vy,hy⟩ := source out eps C cp δ η i y (List.mem_of_mem_tail right)
  have ox := inside (copy x) vx hx
  have oy := inside (copy y) vy hy
  let fallback := NativeMemoryPhysicalRoutes.fallback q P D
  have oldPrice : (NativeMemoryPhysicalRoutes.quotes q P D (copy x) (copy y)).amount=NativeGraftCombinedMetric.query bank eps
      (old q (origin (copy x))) (old q (origin (copy y))) := by
    change (NativeGraftPhysicalRouter.run q P D fallback limit ε (copy x) (copy y)).amount=_
    rw [NativeGraftPhysicalRouter.installed _ _ _ _ limit ε eps]
    exact NativeGraftPhysicalRouter.select q P D bank eps fallback _ _
      (NativeMemoryCertificateLocal.decoded out eps _ vx) (NativeMemoryCertificateLocal.decoded out eps _ vy)
      (NativeMemoryCertificateLocal.fits out eps _ vx) (NativeMemoryCertificateLocal.fits out eps _ vy) stored ox oy
  have less := (NativeRetimeMixedService.cheaper base (buckets store) x y).trans ((NativeAssignedPromotedSourceBills.quote_le out eps C cp x y).trans_eq oldPrice)
  exact (show ((paid x y).amount:ℝ)≤_ by exact_mod_cast less).trans
    (diameter state (NativeGraftCombinedRoster.valid bank eps) (fun z => z.id) r t stored .root _ _ ox oy)

end UndirectedSSSP.NativeAssignedFallbackSource
