import NativeDiscoveryOccurrences
import NativeDiscoveryMetric

/-! The numerical rows retain physical preorder with repetitions.
Filtering the shared list for a child gives exactly the tails fed to
that child's register scan, including all qualifying parallel rows. -/
noncomputable section
set_option quotPrecheck false
namespace UndirectedSSSP.NativeDiscoveryTailLists
open scoped NNReal
open NativeGroupProjection (address)
open NativeRosterDirectory (Parent)
open NativeMergeHierarchy (Link Tree)
open NativeCertificateRestrictions (Node)
open NativeDiscoveryDirectory (Cache outgoing roots payload)
open NativePricedDiscovery (Arc)
variable {A E X : Type*}

theorem project (source keep : A→Bool) (pick : A→Option E) (id : E→X) (old : A→X)
    (inside : ∀a,source a=true → keep a=true) (same : ∀a e,pick a=some e → id e=old a) (xs : List A) :
    (((xs.filter source).filterMap pick).map id)=(((xs.filter keep).filter (fun a => source a && (pick a).isSome)).map old) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases seen : source a with
    | false => cases yes : keep a <;> simp [seen,yes,ih]
    | true =>
      have yes := inside a seen
      cases take : pick a with
      | none => simp [seen,yes,take,ih]
      | some e => simp [seen,yes,take,same a e take,ih]

variable {n v w b : Nat} {I D : Type*} [LinearOrder D]
variable (rs : List (Link n I (Fin b))) (embed : Fin v→Fin n) (height : Fin (b+1)→D)
  (planning : Vector (ShadowCompiler.Row (Fin v) D) w) (price : Fin w→ℝ≥0) (fee : Link n I Nat→ℝ≥0)
variable (cache : Cache rs embed height planning price fee)
local notation "idx" => cache.ready.idx
local notation "state" => NativeIntegerRouting.state rs
local notation "pre" => (NativePhysicalPreorder.run state).sites
local notation "rows" => outgoing rs embed height planning price fee cache
local notation "seed" => roots rs embed height planning price fee cache
local notation "raw" => NativeSharedPlanning.Retained rs embed height planning
local notation "pool" => (NativeSparseGroupGraph.run rs embed height planning).attach
local notation "origin" => fun a : raw => NativeFinishSelected.tail rs embed planning a.val
variable (p : Parent rs)
local notation "kid" => ((idx).kids p).get
local notation "d" => ((idx).data.get p).size
local notation "placed" => payload rs embed height planning price fee cache p

def accept (i : Fin d) (a : raw) := decide (address rs a.val.tail=address rs (kid i)) && (placed a).isSome

theorem children (i : Fin d) (t : Tree n I Nat) (u : Node t) (member : u.tree=(kid i).val.tree) :
    ((rows p).get i).map Arc.tail=(NativeCertificateCachedBills.selected state t origin pool
      (accept rs embed height planning price fee cache p i) u).map origin := by
  unfold outgoing
  rw [show (Vector.ofFn _).get i=_ from Vector.getElem_ofFn i.isLt,cache.ready.retained,NativeSharedPlanning.route_at]
  let xs := NativeCertificateCachedBills.shared state origin pool
  have shared : (pre).flatMap cache.ready.data.points.get=xs := by rw [cache.ready.data.placed];rfl
  rw [shared]
  apply project (fun a : raw => decide (address rs a.val.tail=address rs (kid i)))
    (fun a => decide (NativeFinishSelected.tail rs embed planning a.val∈u.tree.leaves)) placed Arc.tail origin _ _ xs
  · intro a found
    have eq := NativeGroupProjection.address_injective rs (of_decide_eq_true found)
    rw [member,←eq]
    exact decide_eq_true (NativeSparseGroupGraph.retained rs embed height planning a.val a.property).2.2.2.1
  · intro a e h
    obtain ⟨target,_,rfl⟩ := Option.map_eq_some_iff.mp h
    exact congrArg Prod.fst (cache.tagged a.val.id)

def first (i : Fin d) := NativeBufferedForest.initial rs idx ⟨p,i⟩

theorem starts (t : Tree n I Nat) (u : Node t) (inside : ∀i,first rs embed height planning price fee cache p i∈u.tree.leaves) :
    (seed p).map Arc.tail=(NativeCertificateCachedBills.selected state t (first rs embed height planning price fee cache p)
      (List.finRange d) (fun _ => true) u).map (first rs embed height planning price fee cache p) := by
  let f := first rs embed height planning price fee cache p
  have head : (seed p).map Arc.tail=(NativeRootDispatch.read (fun x => ((idx).data.get x).size) cache.ready.seeds p).map f := by
    simp only [roots,List.map_map,Function.comp_def,cache.names,f]
    rfl
  rw [head,cache.ready.located,NativeRootDispatch.read_at]
  have eq : (pre).flatMap (fun x => (List.finRange d).filter (fun i => decide (f i=x)))=
      NativeCertificateCachedBills.shared state f (List.finRange d) := by
    apply List.flatMap_congr
    intro x _
    simp [NativeCertificateCopies.buckets,BusinessIndex.bucketed_at]
  change ((pre).flatMap (fun x => (List.finRange d).filter (fun i => decide (f i=x)))).map f=_
  rw [eq]
  simp only [NativeCertificateCachedBills.selected,List.filter_true]
  rw [List.filter_eq_self.mpr (fun i _ => decide_eq_true (inside i))]

end UndirectedSSSP.NativeDiscoveryTailLists
