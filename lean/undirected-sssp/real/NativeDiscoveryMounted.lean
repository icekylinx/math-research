import NativeDiscoveryPackets
import NativeDiscoveryReserves
import NativeDiscoveryPeriod
import NativeDiscoveryTables

/-! Mount the actual finite parent's dense finish table, local reserve
lookups and exact original-graph gap legs. Each planning charge is
obtained from its retained input occurrence and its actual catalog
boundary. The total uses only the subtree's stored bridge sum. -/
noncomputable section
set_option quotPrecheck false
namespace UndirectedSSSP.NativeDiscoveryMounted
open scoped NNReal BigOperators
open NativeMergeHierarchy (Tree Link)
open NativeGroupProjection (address)
open NativeGroupKeys (Member)
open NativeClockGaps (Anchors Leg)
open NativeDiscoveryLocalBills (mass)
open NativeDiscoveryDirectory (Cache)
open NativeLocalGatePass (Price)
variable {n v w b : Nat} {I V J : Type*} {G : OriginalOutput.Graph V ℝ≥0 J} {pts : Anchors (Fin n) V}
variable (rs : List (Link n I (Fin b))) (embed : Fin v→Fin n) (height : Fin (b+1)→Price)
  (planning : Vector (ShadowCompiler.Row (Fin v) Price) w) (price : Fin w→ℝ≥0) (fee : Link n I Nat→ℝ≥0)
variable (cache : Cache rs embed height planning price fee)
local notation "idx" => cache.ready.idx
local notation "st" => NativeIntegerRouting.state rs
local notation "cat" => NativeCatalogBoundaries.catalog rs
local notation "rows" => NativeDiscoveryDirectory.outgoing rs embed height planning price fee cache
local notation "seed" => NativeDiscoveryDirectory.roots rs embed height planning price fee cache
local notation "exe" => NativeDiscoveryDirectory.run rs embed height planning price fee cache
variable (a : Member rs) (l r : Tree n I Nat) (e : Link n I Nat) (stored : a.val.tree=.join l e r)
local notation "p" => address rs a
local notation "d" => ((idx).data.get p).size
local notation "kids" => ((idx).kids p).get
local notation "dir" => NativeRosterFinish.directory rs idx a l r e stored
local notation "positive" => NativeRosterFinish.size_positive rs idx a l r e stored
local notation "base" => cache.label ⟨p,⟨0,positive⟩⟩
local notation "home" => fun x => x∈a.val.tree.leaves
local notation "out" => exe p base
local notation "pre" => (NativePhysicalPreorder.run st).sites
local notation "count" => d-1

def funds (i : Fin d) : ℝ≥0 :=
  let sums := NativeDiscoveryReserves.table fee (NativeCatalogBoundaries.trees rs) ((cat).slots+1)
  (sums.get (address rs (kids i))).getD 0

theorem funded (i : Fin d) : funds rs embed height planning price fee cache a i=mass fee (kids i).val.tree := by
  let u := kids i
  have bounded := ((cat).bounded u.val u.property).trans (Nat.lt_succ_self _)
  have atU := NativeDiscoveryReserves.read fee (NativeCatalogBoundaries.trees rs) ((cat).slots+1) u.val u.property bounded
  change ((NativeDiscoveryReserves.table fee _ _).get ⟨u.val.node,bounded⟩).getD 0=_
  rw [atU,Option.getD_some]

theorem inside : home base := by
  apply ((dir).children ⟨0,positive⟩).subset
  rw [(dir).child_tree,cache.names]
  exact (NativeCertificateOrder.start _).property

theorem traced
    (legs : NativeCertificateOrder.Edges (NativeIntegerRouting.state rs) G pts)
    (priced : ∀r t (read : (NativeIntegerRouting.state rs).trees.get r=some t) e (used : e∈t.links),(legs r t read e used).cost≤(fee e:ℝ))
    (physical : ∀i,∃edge : Leg G pts (embed (planning.get i).tail) (embed (planning.get i).head),edge.cost=(price i:ℝ)) :
    NativeDiscoveryRoutes.At (G:=G) (pts:=pts) base out base := by
  have baseOK := inside rs embed height planning price fee cache a l r e stored
  apply NativeDiscoveryRoutes.trace (rows p) cache.dist home (NativeDiscoveryLocalRoutes.quote rs embed height planning price fee cache a legs priced)
    _ base _ NativePricedDiscovery.empty base base (seed p) _ baseOK baseOK ⟨trivial,NativeDiscoveryRoutes.still _⟩
  · intro i x h
    exact (NativeDiscoveryLocalRoutes.row rs embed height planning price fee cache a l r e stored physical i x h).1
  · intro x h
    exact (NativeDiscoveryLocalRoutes.start (G:=G) (pts:=pts) rs embed height planning price fee cache a l r e stored x h).1

theorem size (full : (pre).Perm (List.finRange n)) : (out).marks.length=count+1 := by
  have written := NativeDiscoveryTables.local_count rs embed height planning price fee cache full p base
  have pos := positive
  omega

local notation "res" => funds rs embed height planning price fee cache a

def packet (legs : NativeCertificateOrder.Edges (NativeIntegerRouting.state rs) G pts)
    (priced : ∀r t (found : (NativeIntegerRouting.state rs).trees.get r=some t) e (used : e∈t.links),(legs r t found e used).cost≤(fee e:ℝ))
    (physical : ∀i,∃edge : Leg G pts (embed (planning.get i).tail) (embed (planning.get i).head),edge.cost=(price i:ℝ))
    (full : (NativePhysicalPreorder.run (NativeIntegerRouting.state rs)).sites.Perm (List.finRange n)) : NativeGapRelease.Children G pts (d-1) :=
  NativeDiscoveryPackets.packet (out).marks (size rs embed height planning price fee cache a l r e stored full) res
    (NativeDiscoveryRoutes.adjacent (traced rs embed height planning price fee cache a l r e stored legs priced physical).1)

theorem actual_bill (legs : NativeCertificateOrder.Edges (NativeIntegerRouting.state rs) G pts)
    (priced : ∀r t (found : (NativeIntegerRouting.state rs).trees.get r=some t) e (used : e∈t.links),(legs r t found e used).cost≤(fee e:ℝ))
    (physical : ∀i,∃edge : Leg G pts (embed (planning.get i).tail) (embed (planning.get i).head),edge.cost=(price i:ℝ))
    (full : (NativePhysicalPreorder.run (NativeIntegerRouting.state rs)).sites.Perm (List.finRange n))
    (Q : ℝ≥0) (rowPrice : ∀i,(planning.get i).cost=(price i:Price))
    (boundary : ∀i : Fin d,height (NativeCatalogBoundaries.cut rs (kids i))=(Q:Price)) :
    (∑i,((packet rs embed height planning price fee cache a l r e stored legs priced physical full).between i).cost)≤
      8*(mass fee a.val.tree:ℝ)+2*(Q:ℝ)*d := by
  have cheap (i : Fin d) (arc) (used : arc∈(rows p).get i) : arc.price≤Q := by
    obtain ⟨source,atI,_,_,_,paid⟩ := NativeDiscoveryOccurrences.matched rs embed height planning price fee cache p i arc used
    have receipt := NativeSparseGroupGraph.retained rs embed height planning source.val source.property
    have less := receipt.1
    rw [rowPrice,←receipt.2.1,atI,boundary] at less
    exact paid ▸ (WithTop.coe_lt_coe.mp less).le
  have bound := NativeDiscoveryPeriod.actual rs embed height planning price fee cache a l r e stored Q cheap base (inside rs embed height planning price fee cache a l r e stored)
  have len := size rs embed height planning price fee cache a l r e stored full
  have track := traced rs embed height planning price fee cache a l r e stored legs priced physical
  have registered := NativeDiscoveryPackets.budget (out).marks len res (NativeDiscoveryRoutes.adjacent track.1) (out).clock (NativeDiscoveryPackets.latest len track)
  exact registered.trans (by exact_mod_cast bound)

end UndirectedSSSP.NativeDiscoveryMounted
