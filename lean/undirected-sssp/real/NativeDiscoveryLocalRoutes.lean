import NativeDiscoveryOccurrences
import NativeDiscoveryRoutes
import NativeDiscoveryMetric

/-! The actual clock-register program uses the shared certificate
query only inside one stored parent. Its physical witnesses follow
either that certificate or the original retained planning occurrence.
Every finished child is marked at a site it actually contains. -/
noncomputable section
set_option quotPrecheck false
namespace UndirectedSSSP.NativeDiscoveryLocalRoutes
open scoped NNReal
open NativeGroupProjection (address)
open NativeRosterDirectory (Parent)
open NativeMergeHierarchy (Tree Link)
open NativeGroupKeys (Member)
open NativePricedDiscovery (Arc)
open NativeDiscoveryDirectory (Cache outgoing roots run)
open NativeClockGaps (Leg Anchors)
variable {n v w b : Nat} {I D V J : Type*} [LinearOrder D]
variable (rs : List (Link n I (Fin b))) (embed : Fin v→Fin n) (height : Fin (b+1)→D)
  (planning : Vector (ShadowCompiler.Row (Fin v) D) w) (price : Fin w→ℝ≥0) (fee : Link n I Nat→ℝ≥0)
variable (cache : Cache rs embed height planning price fee)
local notation "st" => NativeIntegerRouting.state rs
local notation "good" => NativeIntegerRouting.good rs
local notation "idx" => cache.ready.idx
local notation "rows" => outgoing rs embed height planning price fee cache
local notation "seed" => roots rs embed height planning price fee cache
local notation "execute" => run rs embed height planning price fee cache
variable {G : OriginalOutput.Graph V ℝ≥0 J} {pts : Anchors (Fin n) V}
variable (a : Member rs) (l r : Tree n I Nat) (e : Link n I Nat) (read : a.val.tree=.join l e r)
local notation "p" => address rs a
local notation "D_" => NativeRosterFinish.directory rs idx a l r e read
local notation "kid" => ((idx).kids p).get
local notation "d" => ((idx).data.get p).size
local notation "here" => fun x => x∈a.val.tree.leaves
local notation "scope" => NativeDiscoveryRoutes.Legal (G:=G) (pts:=pts) here
local notation "home" => NativeFinishCertificate.home (D_).children

theorem row
  (physical : ∀i,∃edge : Leg G pts (embed (planning.get i).tail) (embed (planning.get i).head),edge.cost=(price i:ℝ))
    (i : Fin d) (arc : Arc d (Fin n)) (used : arc∈(rows p).get i) :
    scope arc ∧ home i arc.tail ∧ home arc.target arc.head := by
  obtain ⟨u,from_,to_,left,right,actual⟩ := NativeDiscoveryOccurrences.matched rs embed height planning price fee cache p i arc used
  have hit := NativeSparseGroupGraph.retained rs embed height planning u.val u.property
  have hx : home i arc.tail := by
    unfold NativeFinishCertificate.home
    rw [(D_).child_tree]
    change arc.tail∈(kid i).val.tree.leaves
    rw [←from_,left]
    exact hit.2.2.2.1
  have hy : home arc.target arc.head := by
    unfold NativeFinishCertificate.home
    rw [(D_).child_tree]
    change arc.head∈(kid arc.target).val.tree.leaves
    rw [←to_,right]
    exact hit.2.2.2.2.1
  refine ⟨⟨((D_).children i).subset hx,((D_).children arc.target).subset hy,?_⟩,hx,hy⟩
  rw [left,right,actual]
  exact physical _

theorem start (arc : Arc d (Fin n)) (used : arc∈seed p) : scope arc ∧ home arc.target arc.head := by
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp used
  have yes : cache.label ⟨p,i⟩∈((D_).children i).tree.leaves := by
    rw [(D_).child_tree,cache.names]
    exact (NativeCertificateOrder.start _).property
  have support := ((D_).children i).subset yes
  exact ⟨⟨support,support,⟨NativeCertificateTrace.stationary _,by simp⟩⟩,yes⟩

theorem quote
  (legs : NativeCertificateOrder.Edges st G pts)
  (funded : ∀r t (read : (st).trees.get r=some t) e (used : e∈t.links),(legs r t read e used).cost≤(fee e:ℝ))
    (x y : Fin n) (hx : here x) (hy : here y) : ∃leg : Leg G pts x y,leg.cost=(cache.dist x y:ℝ) := by
  obtain ⟨t,root,inside⟩ := List.mem_flatMap.mp (NativeGroupKeys.at_cut rs a)
  obtain ⟨u,stored⟩ := (NativeMergeHierarchy.mem_forest _ _).mp root
  obtain ⟨cut,eq⟩ := NativeCertificateOrder.cut_node _ t _ inside
  rw [←eq] at hx hy
  rw [cache.metric]
  exact NativeCertificateMetricCache.realized st good fee legs funded u t stored x y (cut.subset hx) (cut.subset hy)

include read in
theorem adjacent
  (legs : NativeCertificateOrder.Edges st G pts)
  (funded : ∀r t (read : (st).trees.get r=some t) e (used : e∈t.links),(legs r t read e used).cost≤(fee e:ℝ))
  (physical : ∀i,∃edge : Leg G pts (embed (planning.get i).tail) (embed (planning.get i).head),edge.cost=(price i:ℝ))
    (base : Fin n) (hasBase : here base) (first second : NativeDiscoveryRoutes.Mark d (Fin n))
    (next : (first,second)∈(execute p base).marks.zip (execute p base).marks.tail) :
    ∃leg : Leg G pts first.2.1 second.2.1,leg.cost=(first.2.2:ℝ)-(second.2.2:ℝ) := by
  have local_ := fun i q h => (row rs embed height planning price fee cache a l r e read physical i q h).1
  have offered := fun q h => (start (G:=G) (pts:=pts) rs embed height planning price fee cache a l r e read q h).1
  have evidence := NativeDiscoveryRoutes.actual (rows p) cache.dist here (quote rs embed height planning price fee cache a legs funded)
    local_ base (seed p) offered hasBase
  exact NativeDiscoveryRoutes.adjacent evidence first second next

theorem placed
  (physical : ∀i,∃edge : Leg G pts (embed (planning.get i).tail) (embed (planning.get i).head),edge.cost=(price i:ℝ))
    (base : Fin n) : NativeDiscoveryOrder.Placed home (execute p base) :=
  (NativeDiscoveryOrder.marked (rows p) cache.dist home
    (fun i q h => (row rs embed height planning price fee cache a l r e read physical i q h).2.2)
    base (seed p) (fun q h => (start (G:=G) (pts:=pts) rs embed height planning price fee cache a l r e read q h).2)).2

end UndirectedSSSP.NativeDiscoveryLocalRoutes
