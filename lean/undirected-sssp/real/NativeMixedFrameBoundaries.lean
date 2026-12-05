import NativeMixedJobBoundaries
import NativeMixedPacketCharges

/-! Exact partition of the registered mixed bill among the front/rear
packets and the three connecting joins at each original binary fork.
A silent child emits no seam. Each join retains its own unit. -/
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1600000
namespace UndirectedSSSP.NativeMixedFrameBoundaries
open scoped NNReal
open NativeCappedForest (ClockTree)
open NativeRegularExtremes (Frame)
open NativeSoftBodyPacketSites (Packet container)
open NativePhysicalReserveTable (subtree embed)
open NativeAdjacentBoundaries (edges boundary)
open NativeReserveMetricBounds (names)
open NativeAdjacentAllowance (bill)
open MarkTree (Site)
variable {A : Type} (price : A→A→ℝ≥0)

def packets : (t : ClockTree)→List (Packet t)
  | .vertex _ => []
  | .join l _ r => .first :: .last :: ((packets l).map .left ++ (packets r).map .right)

def packetCost {t : ClockTree} (f : Frame t) (name : Site f.tree→Option A) (p : Packet t) : ℝ :=
  bill price (subtree (container f p)) (name ∘ embed (container f p))

def seam {l r : ClockTree} (w : ℝ) (name : Site (.join l w r)→Option A) : ℝ :=
  ((boundary (names l (name ∘ Site.left)) (names r (name ∘ Site.right))).map (fun e => (price e.1 e.2:ℝ)/w)).sum

private theorem join {l r : ClockTree} (w : ℝ) (name : Site (.join l w r)→Option A) :
    bill price (.join l w r) name=bill price l (name ∘ Site.left)+seam price w name+bill price r (name ∘ Site.right) := by
  simp only [bill,edges,seam,List.map_append,List.sum_append,List.map_map,Function.comp_def]

def bridges : {t : ClockTree}→(f : Frame t)→(Site f.tree→Option A)→ℝ
  | _,.leaf _,_ => 0
  | _,.fork w _ _ a b,name =>
    seam price w name + seam price w (name ∘ Site.right) + seam price w (name ∘ Site.right ∘ Site.left) +
      bridges a (name ∘ Site.right ∘ Site.left ∘ Site.left) +
      bridges b (name ∘ Site.right ∘ Site.left ∘ Site.right)

theorem split {t : ClockTree} (f : Frame t) (name : Site f.tree→Option A) :
    bill price f.tree name=bridges price f name+((packets t).map (packetCost price f name)).sum := by
  induction f with
  | leaf => simp [bill,Frame.tree,edges,bridges,packets]
  | @fork l r w first last a b il ir =>
    let low := name ∘ Site.right ∘ Site.left ∘ Site.left
    let high := name ∘ Site.right ∘ Site.left ∘ Site.right
    have ls : ∀p : Packet l,packetCost price (.fork w first last a b) name (.left p)=packetCost price a low p := fun _ => rfl
    have rs : ∀p : Packet r,packetCost price (.fork w first last a b) name (.right p)=packetCost price b high p := fun _ => rfl
    change bill price (.join first.tree w (.join (.join a.tree w b.tree) w last.tree)) name=_
    dsimp only [Frame.tree] at name
    rw [join price w name,join price w (name ∘ Site.right),join price w ((name ∘ Site.right) ∘ Site.left)]
    simp only [packets,List.map_cons,List.map_append,List.sum_cons,List.sum_append,List.map_map,Function.comp_def,ls,rs]
    erw [il (fun x => name x.left.left.right),ir (fun x => name x.right.left.right)]
    let L := (List.map (packetCost price a low) (packets l)).sum
    let R := (List.map (packetCost price b high) (packets r)).sum
    let fl := bill price first.tree (name ∘ Site.left)
    let bl := bill price last.tree (name ∘ Site.right ∘ Site.right)
    let s₁ := seam price w name
    let s₂ := seam price w (name ∘ Site.right)
    let s₃ := seam price w (name ∘ Site.right ∘ Site.left)
    let l₁ := bridges price a low
    let r₁ := bridges price b high
    change fl+s₁+(l₁+L+s₃+(r₁+R)+s₂+bl)=(s₁+s₂+s₃+l₁+r₁)+(fl+(bl+(L+R)))
    ring

open ExecutableFrontend (InputEdges SourceMask)
open NativeMemoryJobs (Forest Handle capacity)
open NativeGroupedSolve (Parameters geometry)
open NativeRetimeMixedService (Offer adjacent buckets)
open NativeMemoryRegistration (micro)
variable {n m : Nat} {s : Fin n} {es : InputEdges n m ℝ≥0} {mask : SourceMask es s}
  (q : mask.Quotient) (p : Parameters) (D : Forest q.addresses.size) (δ η : ℝ) (slot : Fin (capacity q D))
variable (offers : List (Offer (OriginalRows.graph (HardeningPipeline.edges q.numerical)) (NativeCappedMemory.anchors q p D)))
local notation "X" => NativeMemoryJobs.family q p D δ η (micro q) (NativeMemoryRegistration.micro_positive q)
local notation "frame" => NativeMemoryJobs.frames q p D δ η (micro q)
local notation "name" => NativeFiberJobs.handle X (NativeRoles.table (geometry q p))
local notation "fare" => fun x y => (adjacent (NativeMemoryPhysicalRoutes.quotes q p D) (buckets offers) x y).amount
local notation "J" => NativeCopiedForest.Job q.addresses.size (2*capacity q D) D.count
local notation "js" => (NativeMemoryRegistration.raw q p D δ η slot).jobs

def bridgeBill (i : Fin D.count) := bridges fare (frame i.val) (name i)
def packetBill (i : Fin D.count) := ((packets _).map (packetCost fare (frame i.val) (name i))).sum

theorem job (j : J) (listed : j∈js) :
    NativeMixedForestBudget.bill q p D δ η slot offers j=
      bridgeBill q p D δ η offers j.root+packetBill q p D δ η offers j.root := by
  rw [NativeMixedJobBoundaries.bill q p D δ η slot offers j listed]
  obtain ⟨i,_,read⟩ := List.mem_filterMap.mp listed
  obtain ⟨sites,h,rfl⟩ := (NativeFiberJobs.shape ..).mp read
  exact split fare (frame i.val) (name i)

theorem total :
    ((js).map (NativeMixedForestBudget.bill q p D δ η slot offers)).sum=
      ((js).map (fun j => bridgeBill q p D δ η offers j.root)).sum+
      ((js).map (fun j => packetBill q p D δ η offers j.root)).sum := by
  have same : (js).map (NativeMixedForestBudget.bill q p D δ η slot offers)=(js).map
      (fun j => bridgeBill q p D δ η offers j.root+packetBill q p D δ η offers j.root) :=
    List.map_congr_left fun j h => job q p D δ η slot offers j h
  rw [same]
  exact List.sum_map_add ..

theorem charged (compare : DecidableLE ℝ) :
    (NativeMixedForestBudget.failed q p D δ η slot offers compare:ℝ)≤
      70*((js).map (fun j => (OrderedCuts.rank.lpack j.original.tree:ℝ))).sum+
        48*(((js).map (fun j => bridgeBill q p D δ η offers j.root)).sum+
          ((js).map (fun j => packetBill q p D δ η offers j.root)).sum) := by
  rw [←total q p D δ η slot offers]
  exact NativeMixedForestBudget.charged q p D δ η slot offers compare

end UndirectedSSSP.NativeMixedFrameBoundaries
