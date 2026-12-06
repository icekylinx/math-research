import NativeDiscoveryReanchor
import NativeCertificateRouter
import NativeMemoryCertificateOrigins
import NativeShadowChildren

/-! Exterior transitions in the buffered source order follow the actual
short discovery walk. The two endpoint shoulders stay in their own
original child certificates. The complete subsequence pays at most
eight parent masses plus twice the cutoff per child. -/
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 2000000
namespace UndirectedSSSP.NativeGraftMixedBoundaries
open scoped NNReal BigOperators
open ExecutableFrontend (InputEdges SourceMask)
open NativeShadowSeeds (seed back)
open NativeVariableCenters (Prepared)
open NativeAtomBank (Bank)
open NativeGraftedClocks (Forest)
open NativeGraftedNames (Directory)
open NativeMemoryGraft (Fees)
open NativeMergeHierarchy (Link)
open NativeClockGaps (Leg)
open NativeGroupProjection (address)
open NativeFinishResult (Result)
open NativeClockGaps (Anchors)
open OriginalOutput (Graph)
variable {N K d : Nat} {V J : Type*} {G : Graph V ℝ≥0 J} {pts : Anchors (Fin N) V}
  {within : Fin d→Fin N→Prop} {arc : Fin d→Fin d→Prop} {mass cutoff : ℝ} {reserve : Fin d→ℝ}

private theorem subsum {n m : Nat} (f : Fin m→Fin n) (injective : Function.Injective f)
    (cost : Fin n→ℝ) (nn : ∀i,0≤cost i) : (∑i,cost (f i))≤∑j,cost j := by
  calc
    _ = ∑j∈(Finset.univ.image f),cost j := (Finset.sum_image (fun _ _ _ _ same => injective same)).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun j _ _ => nn j)

private def extend {A V J : Type*} {graph : Graph V ℝ≥0 J} {points : Anchors A V} {x y : A}
    (p : Leg graph points x y) (u : ℝ≥0) (lower : p.cost≤(u:ℝ)) : Leg graph points x y where
  horizontal := p.horizontal
  path := p.path
  vertical := ⟨(u:ℝ)-(p.horizontal:ℝ),by
    have hv := p.vertical.coe_nonneg
    change (p.horizontal:ℝ)+(p.vertical:ℝ)≤(u:ℝ) at lower
    linarith⟩
  shift := by
    have actual := p.shift
    change _≤(u:ℝ)-(p.horizontal:ℝ)
    change (p.horizontal:ℝ)+(p.vertical:ℝ)≤(u:ℝ) at lower
    linarith

def fare (f : Result G pts d within arc mass cutoff reserve) (a b : Fin (d-1+1)) : ℝ :=
  f.clock.reserve.get a+(f.stamps.get a-f.stamps.get b)+f.clock.reserve.get b

theorem reanchor (f : Result G pts d within arc mass cutoff reserve) (nn : ∀i,0≤reserve i)
    (disjoint : (∑j,reserve j)≤mass) (keep : Fin (K+1)→Fin (d-1+1)) (asc : StrictMono keep)
    (names : Vector (Fin N) (K+1))
    (links : ∀i,∃leg : Leg G pts (names.get i) (f.clock.anchor.get (keep i)),leg.cost≤f.clock.reserve.get (keep i)) :
    ∃paths : ∀i : Fin K,Leg G pts (names.get i.castSucc) (names.get i.succ),
      (∀i,(paths i).cost=fare f (keep i.castSucc) (keep i.succ)) ∧
      (∑i,(paths i).cost)≤8*mass+2*cutoff*d := by
  let price (i : Fin (K+1)) : ℝ≥0 := ⟨f.clock.reserve.get (keep i),f.clock.nonnegative _⟩
  let link (i : Fin (K+1)) := extend (Classical.choose (links i)) (price i) (Classical.choose_spec (links i))
  have exact_ (i : Fin (K+1)) : (link i).cost=(price i:ℝ) := by
    change ((Classical.choose (links i)).horizontal:ℝ)+((price i:ℝ)-((Classical.choose (links i)).horizontal:ℝ))=_
    ring
  let spare : Vector ℝ (K+1) := Vector.replicate _ 0
  have posted (i : Fin (K+1)) : 0≤spare.get i := by simp [spare,Vector.get]
  have actual := NativeDiscoveryReanchor.bounded f.clock f.stamps.get f.quoted keep asc.monotone
    names link price exact_ spare posted f.budget
  have injective : Function.Injective (fun j : Fin (K+1) => (f.order.get (keep j)).1) := by
    intro x y eq
    apply asc.injective
    apply Fin.ext
    simpa only [f.ordinal] using congrArg (fun j => f.rank.get j) eq
  have each (i : Fin (K+1)) : (price i:ℝ)≤reserve (f.order.get (keep i)).1 :=
    (f.charged _).le
  have arms := (Finset.sum_le_sum (s:=Finset.univ) (fun i _ => each i)).trans
    ((subsum _ injective reserve nn).trans disjoint)
  refine ⟨NativeDiscoveryReanchor.leg f.clock f.stamps.get f.quoted keep asc.monotone names link,?_,?_⟩
  · exact NativeDiscoveryReanchor.priced f.clock f.stamps.get f.quoted keep asc.monotone names link price exact_
  change (∑i : Fin K,(NativeDiscoveryReanchor.leg f.clock f.stamps.get f.quoted keep asc.monotone names link i).cost)≤
    6*mass+2*cutoff*d+2*(∑i,(price i:ℝ)) at actual
  linarith only [arms,actual]

variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s} {q : mask.Quotient}
  {limit : Nat} {ε : ℝ≥0} {prep : Prepared q (seed q limit) (back q limit)}
  {cap : NativeAtomCapIndex.Compiled q limit} {b : Bank q limit prep cap ε}
  {f : Forest b} {d : Directory b f} {fees : Fees q ε}
  (out : NativeMemoryGraft.Output f d fees) (eps : 0<ε)
local notation "P" => NativeRadialCompiler.parameters q.addresses.size
local notation "D" => out.forest eps
local notation "H" => NativeMemoryJobs.Handle q D
local notation "origin" => NativeMemoryCertificateOrigins.origin out eps
local notation "G" => NativeSelectedPaths.graph q.numerical
local notation "pts" => NativePlanningLegs.points q
local notation "physical" => NativeCappedMemory.anchors q P D
local notation "rows" => NativeShadowMerge.records q limit
variable (idx : NativeRosterDirectory.Compiled (NativeShadowMerge.records q limit))
  (a : NativeGroupKeys.Member (NativeShadowMerge.records q limit))
  (l r : NativeRecordLegs.Outer q) (e : NativeGraftCombinedForest.Edge q)
  (fork : a.val.tree=.join l e r)
local notation "layout" => NativeRosterFinish.directory rows idx a l r e fork
local notation "clock" => NativeShadowFinish.build q limit idx a l r e fork
local notation "count" => (idx.data.get (address rows a)).size
local notation "Q" => NativeShadowFinish.price q limit e.height
local notation "cert" => (NativeCatalogTours.localData q limit a).cert

theorem quoted {k : Nat} (keep : Fin (k+1)→Fin (count-1+1)) (asc : StrictMono keep) (names : Vector H (k+1))
    (enabled : ∀i,NativeMemoryJobs.enabled q P D (names.get i)=true)
    (held : ∀i,origin (names.get i)∈((layout).children ((clock).order.get (keep i)).1).tree.leaves) :
    ∃paths : ∀i : Fin k,Leg G physical (names.get i.castSucc) (names.get i.succ),
      (∀i,(paths i).cost=fare (clock) (keep i.castSucc) (keep i.succ)) ∧
      (∑i,(paths i).cost)≤8*(cert).mass+2*(Q:ℝ)*count := by
  let origins := names.map origin
  have named (i : Fin (k+1)) : origins.get i=origin (names.get i) := Vector.getElem_map ..
  let reserve := NativeShadowFinish.reserve q limit idx a l r e fork
  have separate := NativeRosterFinish.budgets rows idx a l r e fork (cert) _ (NativeCatalogTours.localData q limit a).priced
  change (∑j,4*reserve j)≤4*(cert).mass at separate
  rw [←Finset.mul_sum] at separate
  have total : (∑j,reserve j)≤(cert).mass := by linarith only [separate]
  have funded (i : Fin count) : 0≤reserve i := (((layout).children i).certificate (cert)).mass_nonnegative
  obtain ⟨walk,readback,paid⟩ := reanchor (clock) funded total keep asc origins (fun i => by
    rw [named]
    exact NativeShadowFinish.access q limit idx a l r e fork (keep i) _ (held i))
  let moved (i : Fin k) : Leg G pts (origin (names.get i.castSucc)) (origin (names.get i.succ)) :=
    (named i.castSucc) ▸ (named i.succ) ▸ walk i
  let paths (i : Fin k) : Leg G physical (names.get i.castSucc) (names.get i.succ) :=
    NativeMemoryCertificateOrigins.lower out eps (enabled _) (enabled _)
      ⟨(moved i).horizontal,(moved i).path,(moved i).vertical,(moved i).shift⟩
  have transport {x y x' y' : Fin (NativeGraftSourceProgram.oldCount q)} (a : x=x') (b : y=y') (leg : Leg G pts x y) :
      (a ▸ b ▸ leg : Leg G pts x' y').cost=leg.cost := by cases a;cases b;rfl
  refine ⟨paths,?_⟩
  have amount (i : Fin k) : (paths i).cost=(walk i).cost := transport (named _) (named _) _
  exact ⟨fun i => (amount i).trans (readback i),by simpa only [amount] using paid⟩

theorem budget {k : Nat} (keep : Fin (k+1)→Fin (count-1+1)) (asc : StrictMono keep) (names : Vector H (k+1))
    (enabled : ∀i,NativeMemoryJobs.enabled q P D (names.get i)=true)
    (held : ∀i,origin (names.get i)∈((layout).children ((clock).order.get (keep i)).1).tree.leaves) :
    ∃paths : ∀i : Fin k,Leg G physical (names.get i.castSucc) (names.get i.succ),
      (∑i,(paths i).cost)≤8*(cert).mass+2*(Q:ℝ)*count := by
  obtain ⟨paths,_,paid⟩ := quoted out eps idx a l r e fork keep asc names enabled held
  exact ⟨paths,paid⟩

def packet {k : Nat} (keep : Fin (k+1)→Fin (count-1+1)) (asc : StrictMono keep) (names : Vector H (k+1))
    (enabled : ∀i,NativeMemoryJobs.enabled q P D (names.get i)=true)
    (held : ∀i,origin (names.get i)∈((layout).children ((clock).order.get (keep i)).1).tree.leaves) (i : Fin k) :
    NativeCertificateRouter.Quote G physical (names.get i.castSucc) (names.get i.succ) where
  amount := (fare (clock) (keep i.castSucc) (keep i.succ)).toNNReal
  realized := by
    obtain ⟨paths,prices,_⟩ := quoted out eps idx a l r e fork keep asc names enabled held
    exact ⟨paths i,by rw [←prices,Real.coe_toNNReal _ (NativeCertificateTrace.nonneg _)]⟩

end UndirectedSSSP.NativeGraftMixedBoundaries
