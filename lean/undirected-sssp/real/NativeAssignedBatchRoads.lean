import NativeAssignedAtomMinimum
import NativeAssignedPromotedSourceBills

/-! Price the real requested occurrence array using one batch of original
atom bids. A nonempty answer carries the selected input leg in the correct
orientation. The exterior alternative and the stationary physical base
are still eligible at each occurrence. -/
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1600000
namespace UndirectedSSSP.NativeAssignedBatchRoads
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeGraftedClocks (Forest)
open NativeGraftedNames (Directory)
open NativeMemoryGraft (Fees)
open NativeMemoryJobs (Handle capacity)
open NativeCertificateRouter (Quote)
open NativeClockGaps (Anchors)
open OriginalOutput (Graph)

def compete {A V J : Type*} {G : Graph V ℝ≥0 J} {pts : Anchors A V} {x y : A}
    (old : Quote G pts x y) (offer : Option (Quote G pts x y)) : Quote G pts x y :=
  match offer with
  | none => old
  | some alt => if alt.amount<old.amount then alt else old

def charge (current : ℝ≥0) : Option ℝ≥0→ℝ≥0
  | none => current
  | some posted => min current posted

theorem price {A V J : Type*} {G : Graph V ℝ≥0 J} {pts : Anchors A V} {x y : A}
    (old : Quote G pts x y) (offer : Option (Quote G pts x y)) :
    (compete old offer).amount=charge old.amount (offer.map (fun q => q.amount)) := by
  cases offer with
  | none => rfl
  | some alt =>
    by_cases h : alt.amount<old.amount
    · simp [compete,h,charge,min_eq_right h.le]
    · simp [compete,h,charge,min_eq_left (le_of_not_gt h)]

variable {n m : Nat} {s : Fin n} {es : InputEdges n m ℝ≥0} {mask : SourceMask es s} {q : mask.Quotient}
  {limit : Nat} {ε : ℝ≥0} {f : Forest (NativeGraftPhysicalRouter.canonical q limit ε)}
  {d : Directory _ f} {fees : Fees q ε} (out : NativeMemoryGraft.Output f d fees) (eps : 0<ε) (C : Nat) (cp : 0<C)
local notation "D" => out.forest eps
local notation "fresh" => NativePreplacementGraft.build C cp out eps
local notation "P" => NativeRadialCompiler.parameters q.addresses.size
local notation "clocks" => NativePreplacementGraft.trees out C cp
local notation "fit" => NativePreplacementGraft.fits C cp out eps
local notation "copy" => NativePreplacementRoster.copy q D clocks fit (fresh).shapes (fresh).positive
local notation "H" => Handle q fresh
local notation "G" => OriginalRows.graph (HardeningPipeline.edges q.numerical)
local notation "oldPts" => NativeCappedMemory.anchors q P D
local notation "pts" => NativeCappedMemory.anchors q P fresh
local notation "base" => NativeAssignedPromotedSourceBills.quote out eps C cp
local notation "ext" => NativePhysicalOuterOffers.readQuote out eps

def prior (x : H×H) : Handle q D×Handle q D := (copy x.1,copy x.2)
private def rehost {A B V J : Type*} {g : Graph V ℝ≥0 J} {one : Anchors A V} {two : Anchors B V}
    {a b : A} {x y : B} (old : Quote g one a b)
    (move : ∀l : NativeClockGaps.Leg g one a b,∃r : NativeClockGaps.Leg g two x y,r.cost=l.cost) :
    Quote g two x y :=
  ⟨old.amount,by obtain ⟨l,read⟩ := old.realized;obtain ⟨r,same⟩ := move l;exact ⟨r,same.trans read⟩⟩

abbrev lift (x y : H) (old : Quote G oldPts (copy x) (copy y)) : Quote G pts x y :=
  rehost old (fun l => ⟨⟨l.horizontal,l.path,l.vertical,l.shift⟩,rfl⟩)

theorem lift_price (x y : H) (old : Quote G oldPts (copy x) (copy y)) :
    (lift out eps C cp x y old).amount=old.amount := by
  cases old
  rfl

def atPair {x y : Handle q D×Handle q D} (same : x=y)
    (old : Quote G oldPts x.1 x.2) : Quote G oldPts y.1 y.2 := same ▸ old

variable {k : Nat} (pairs : Vector
  (NativeMemoryJobs.Handle q (NativePreplacementGraft.build C cp out eps) ×
   NativeMemoryJobs.Handle q (NativePreplacementGraft.build C cp out eps)) k)

def roads : (i : Fin k)→Quote G pts (pairs.get i).1 (pairs.get i).2 :=
  let atom := NativeAssignedAtomMinimum.read out eps (pairs.map (prior out eps C cp))
  let outside := ext
  fun i =>
    let p := pairs.get i
    let first := compete (base p.1 p.2) ((outside (copy p.1) (copy p.2)).map (lift out eps C cp p.1 p.2))
    let second := (atom i).map (fun r => lift out eps C cp p.1 p.2
      (atPair out eps (show (pairs.map (prior out eps C cp)).get i=prior out eps C cp p from Vector.getElem_map ..) r))
    compete first second

private theorem lifted_amount {a b : Handle q D×Handle q D} (same : a=b) (r : Quote G oldPts a.1 a.2) :
    (atPair out eps same r).amount=r.amount := by
  cases same
  rfl

def exteriorCost (p : H×H) : ℝ≥0 :=
  charge (base p.1 p.2).amount ((ext (copy p.1) (copy p.2)).map (fun r => r.amount))

theorem numeric (i : Fin k) :
    (roads out eps C cp pairs i).amount=charge (exteriorCost out eps C cp (pairs.get i))
      ((NativeAssignedAtomMinimum.read out eps (pairs.map (prior out eps C cp)) i).map (fun r => r.amount)) := by
  unfold roads
  rw [price,price]
  simp only [Option.map_map,Function.comp_def,lift_price,exteriorCost]
  apply congrArg (charge _)
  apply congrArg (fun fn => (NativeAssignedAtomMinimum.read out eps (pairs.map (prior out eps C cp)) i).map fn)
  funext r
  exact (lift_price out eps C cp _ _ _).trans (lifted_amount out eps _ r)

theorem same_price {l : Nat} (other : Vector (H×H) l) (i : Fin k) (j : Fin l)
    (same : pairs.get i=other.get j) :
    (roads out eps C cp pairs i).amount=(roads out eps C cp other j).amount := by
  rw [numeric out eps C cp pairs i,numeric out eps C cp other j,same]
  apply congrArg
  apply NativeAssignedAtomMinimum.repeated
  exact (show (pairs.map (prior out eps C cp)).get i=prior out eps C cp (pairs.get i) from Vector.getElem_map ..).trans
    ((congrArg (prior out eps C cp) same).trans (show (other.map (prior out eps C cp)).get j=prior out eps C cp (other.get j) from Vector.getElem_map ..).symm)

private theorem below (x : ℝ≥0) (v : Option ℝ≥0) : charge x v≤x := by
  cases v with
  | none => exact le_rfl
  | some y => exact min_le_left _ _

theorem outer_bid (i : Fin k) (r : Quote G oldPts (copy (pairs.get i).1) (copy (pairs.get i).2))
    (hit : ext (copy (pairs.get i).1) (copy (pairs.get i).2)=some r) :
    (roads out eps C cp pairs i).amount≤r.amount := by
  rw [numeric]
  apply (below _ _).trans
  unfold exteriorCost
  rw [hit]
  exact min_le_right _ _

theorem atom_bid (i : Fin k) (a : NativeRetimeMixedService.Offer
      (NativeSelectedPaths.graph q.numerical) (NativePlanningLegs.points q))
    (onLeft : NativeMemoryJobs.enabled q P D (copy (pairs.get i).1)=true)
    (onRight : NativeMemoryJobs.enabled q P D (copy (pairs.get i).2)=true)
    (held : a∈NativeAssignedAtomMinimum.stock eps (NativeGraftPhysicalRouter.canonical q limit ε))
    (src : a.src=NativeMemoryCertificateOrigins.origin out eps (copy (pairs.get i).1))
    (dst : a.dst=NativeMemoryCertificateOrigins.origin out eps (copy (pairs.get i).2)) :
    (roads out eps C cp pairs i).amount≤a.road.amount := by
  have restored_ : (pairs.map (prior out eps C cp)).get i=prior out eps C cp (pairs.get i) := Vector.getElem_map ..
  have atKey : NativeAssignedAtomMinimum.key a=(NativeAssignedAtomMinimum.queries out eps (pairs.map (prior out eps C cp))).get i := by
    let keyOf := fun p : Handle q D×Handle q D =>
      (NativeMemoryCertificateOrigins.origin out eps p.1,NativeMemoryCertificateOrigins.origin out eps p.2)
    have query : (NativeAssignedAtomMinimum.queries out eps (pairs.map (prior out eps C cp))).get i=
        keyOf ((pairs.map (prior out eps C cp)).get i) := Vector.getElem_map ..
    rw [query,restored_]
    exact Prod.ext src dst
  obtain ⟨v,hit,less⟩ := NativeAssignedAtomMinimum.bid out eps (pairs.map (prior out eps C cp)) i
    (by simpa only [restored_,prior] using onLeft) (by simpa only [restored_,prior] using onRight) a held atKey
  rw [numeric,hit,Option.map_some]
  exact (min_le_right _ _).trans less

/-- A proof-level price for comparing different occurrences. The runtime
calls roads on the concatenated vector of all real requests. -/
def reference (x y : H) : Quote G pts x y := roads out eps C cp #v[(x,y)] 0

theorem agrees (i : Fin k) : (roads out eps C cp pairs i).amount=
    (reference out eps C cp (pairs.get i).1 (pairs.get i).2).amount :=
  same_price out eps C cp pairs #v[((pairs.get i).1,(pairs.get i).2)] i 0 (by cases pairs.get i;rfl)

private theorem zero_charge (offer : Option ℝ≥0) : charge 0 offer=0 := by
  cases offer <;> simp [charge]

theorem stationary (a : H) : (reference out eps C cp a a).amount=0 := by
  rw [reference,numeric]
  change charge (charge (base a a).amount _) _=0
  rw [NativeAssignedPromotedSourceBills.stationary out eps C cp a a rfl rfl,zero_charge,zero_charge]

end UndirectedSSSP.NativeAssignedBatchRoads
