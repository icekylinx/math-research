import NativeDiscoveryMounted
import NativeDiscoveryReanchor

/-! Expose the actual numbered DFS finish table below a registered
parent. A retained child supplies its own finite source leaf. The
physical bridge from any retained finish to any later finish has
exactly the difference stored at these two array slots. -/
noncomputable section
set_option quotPrecheck false
namespace UndirectedSSSP.NativeMountedPacketIntervals
open scoped NNReal BigOperators
open NativeClockGaps (Anchors Leg)
open NativeMergeHierarchy (Tree Link)
open NativeGroupKeys (Member)
open NativeGroupProjection (address)
open NativeDiscoveryDirectory (Cache)
open NativeLocalGatePass (Price)
variable {n v w b : Nat} {I V J : Type*} {G : OriginalOutput.Graph V ℝ≥0 J} {pts : Anchors (Fin n) V}
variable (rs : List (Link n I (Fin b))) (embed : Fin v→Fin n) (height : Fin (b+1)→Price)
  (planning : Vector (ShadowCompiler.Row (Fin v) Price) w) (price : Fin w→ℝ≥0) (fee : Link n I Nat→ℝ≥0)
variable (cache : Cache rs embed height planning price fee)
variable (a : Member rs) (l r : Tree n I Nat) (e : Link n I Nat) (stored : a.val.tree=.join l e r)
local notation "idx" => cache.ready.idx
local notation "p" => address rs a
local notation "d" => ((idx).data.get p).size
local notation "D_" => NativeRosterFinish.directory rs idx a l r e stored
local notation "kids" => ((idx).kids p).get
local notation "start" => cache.label ⟨p,⟨0,NativeRosterFinish.size_positive rs idx a l r e stored⟩⟩
local notation "out" => NativeDiscoveryDirectory.run rs embed height planning price fee cache p start
variable (full : (NativePhysicalPreorder.run (NativeIntegerRouting.state rs)).sites.Perm (List.finRange n))
local notation "fit" => NativeDiscoveryMounted.size rs embed height planning price fee cache a l r e stored full

def marks := NativeDiscoveryPackets.data (out).marks fit
local notation "table" => marks rs embed height planning price fee cache a l r e stored full
def stamp (i : Fin (d-1+1)) : ℝ := ((table).get i).2.2
local notation "time_" => stamp rs embed height planning price fee cache a l r e stored full

variable (legs : NativeCertificateOrder.Edges (NativeIntegerRouting.state rs) G pts)
    (priced : ∀r t (found : (NativeIntegerRouting.state rs).trees.get r=some t) e (used : e∈t.links),(legs r t found e used).cost≤(fee e:ℝ))
    (physical : ∀i,∃edge : Leg G pts (embed (planning.get i).tail) (embed (planning.get i).head),edge.cost=(price i:ℝ))
local notation "P" => NativeDiscoveryMounted.packet rs embed height planning price fee cache a l r e stored legs priced physical full
include full stored in
theorem timed (i : Fin (d-1)) : ((P).between i).cost=time_ i.castSucc-time_ i.succ :=
  NativeDiscoveryPackets.quote _ fit _ _ i

include full stored in
theorem named (i : Fin (d-1+1)) : (P).anchor.get i=((table).get i).2.1 :=
  Vector.getElem_map _ i.isLt

include full physical stored in
theorem inside (i : Fin (d-1+1)) : ((table).get i).2.1∈(kids ((table).get i).1).val.tree.leaves := by
  have used : (table).get i∈(out).marks := by
    unfold marks NativeDiscoveryPackets.data
    rw [NativeFinishTimeline.array_get]
    exact List.getElem_mem _
  have home := NativeDiscoveryLocalRoutes.placed rs embed height planning price fee cache a l r e stored physical start ((table).get i) used
  unfold NativeFinishCertificate.home at home
  rwa [(D_).child_tree] at home

include full stored in
theorem interval (i j : Fin (d-1+1)) (forward : i≤j) :
    ∃leg : Leg G pts ((P).anchor.get i) ((P).anchor.get j),leg.cost=time_ i-time_ j :=
  NativeDiscoveryReanchor.interval P time_ (timed rs embed height planning price fee cache a l r e stored full legs priced physical) i j forward

end UndirectedSSSP.NativeMountedPacketIntervals
