import NativeLargeCertificateMass

/-! The parent cursor spans the actual large subatom's defining forest.
All constituent bridges are genuine shell operations. Finite and infinite
gate clocks both pay their own resident bridge prices. -/
noncomputable section
namespace UndirectedSSSP.NativeLargeOuterReserve
open scoped NNReal
open OriginalSSSP (Edges)
open TruncatedPrim (Connected)
open NativeLargePivots (Stage)
open NativeLargeSubatoms (Node state)
open NativeLargeSubatomGraph (block graph)
open NativeLargeServiceLedger (Clock)
open NativeLargeServiceCaps (gate ceiling)
open NativeWideBlocks (index decode price)
open NativeLargeCertificateMass (mass)
open NativeClockGaps (Route)
set_option quotPrecheck false
set_option maxHeartbeats 1000000
variable {n m j : Nat} {es : Edges n m} {conn : Connected (OriginalLocal.tagged es)} {s : Fin n}
variable (p : Stage es conn s j) (pos : ∀i,0<(es.get i).weight)
variable (out : NativeSmallBranchInput.Result (NativeAuxiliaryForest.input p pos))
variable {r : Fin (4*n)} {t : Node n m} (found : (state p pos out).trees.get r=some t)
local notation "part" => block p pos out found
local notation "edges" => graph p pos out found
local notation "net" => OriginalSSSP.Graph es
local notation "home" => fun x : Fin (4*n) => (decode x).site
local notation "fee" => fun e : NativeMergeHierarchy.Link (4*n) (LocalCopies.Arc n m) Nat => price es e.id

def length (es : Edges n m) (t : Node n m) := mass (fun e => price es e.id) t

theorem roads (e) (hit : e∈t.links) : Nonempty (Route net (home e.tail) (home e.head) (fee e)) := by
  obtain ⟨a,selected,rfl⟩ := NativeLargeSubatoms.original p pos out found hit
  have inBank := ((NativeLargeSubatoms.selected p pos out a).mp selected).1
  change Nonempty (Route net (home (index a.tail)) (home (index a.head)) (price es a))
  simp only [NativeWideBlocks.decode_index]
  rcases NativeLargeGateGeometry.physical p pos out a inBank with ⟨zero,same⟩|⟨i,row,used,_⟩
  · rw [NativeWideBlocks.price,zero,same]
    exact ⟨.point _⟩
  · rw [NativeWideBlocks.price,row]
    exact ⟨.edge i _ used⟩

theorem bounded (clock : Clock (gate p pos out found) (ceiling edges)) (e) (hit : e∈t.links) :
    fee e≤2*clock.width := by
  obtain ⟨a,selected,eq⟩ := NativeLargeSubatoms.original p pos out found hit
  obtain ⟨left,right⟩ := NativeAtomAssembly.endpoints t ((NativeLargeSubatoms.valid p pos out).joined _ _ found) e hit
  subst e
  change index a.tail∈t.leaves at left
  change index a.head∈t.leaves at right
  have ⟨bank,picked⟩ := (NativeLargeSubatoms.selected p pos out a).mp selected
  let G := NativeLargeGateSeeds.input p pos out
  have below : (price es a:NativeLargeGateGeometry.Price)<max (ShadowCompiler.price G (index a.tail))
      (ShadowCompiler.price G (index a.head)) := picked.2.2
  rw [←NativeLargeGateSeeds.read,←NativeLargeGateSeeds.read,NativeLargeServiceCaps.common p pos out found left,
    NativeLargeServiceCaps.common p pos out found right,max_self] at below
  change price es a≤2*clock.width
  rcases clock.cover with ⟨g,atG,_,hi⟩|⟨_,top⟩|zero
  · rw [atG,WithTop.coe_lt_coe] at below
    exact below.le.trans hi.le
  · obtain ⟨i,named⟩ := List.mem_iff_get.mp ((NativeLargeInternalRows.resident p pos out found a).mpr ⟨bank,left,right⟩)
    have name : (NativeLargeSubatomGraph.originals p pos out (r:=r)).get i=a := named
    have same : ((edges).get i).weight=price es a := by rw [NativeLargeSubatomGraph.get,name]
    rw [←same,top]
    exact (NativeLargeServiceCaps.at_ceiling edges i).le.trans (le_mul_of_one_le_left' (by norm_num))
  · rw [zero] at below
    exact False.elim ((not_lt_of_ge (zero_le _)) below)

theorem volume (clock : Clock (gate p pos out found) (ceiling edges)) :
    length es t≤(2*clock.width)*(t.links.length:ℝ≥0) :=
  NativeLargeCertificateMass.volume fee t _ (bounded p pos out found clock)

theorem covers (x y : Fin (part).size) :
    let site := NativeLargeServiceLedger.originalSite p pos out found
    ∃w≤length es t,Nonempty (Route net (site x) (site y) w) :=
  NativeLargeCertificateMass.diameter net home fee t ((NativeLargeSubatoms.valid p pos out).joined _ _ found)
    (roads p pos out found) _ (NativeLargeServiceCaps.inside p pos out found x) _ (NativeLargeServiceCaps.inside p pos out found y)

theorem arrival {z : Fin n} (x y : Fin (part).size) {a b : ℝ≥0}
    (issued : OriginalOutput.OriginalWalk net z (NativeLargeServiceLedger.originalSite p pos out found x) a)
    (target : OriginalOutput.IsDistance net z (NativeLargeServiceLedger.originalSite p pos out found y) b) :
    b≤a+length es t := by
  obtain ⟨w,below,⟨route⟩⟩ := covers p pos out found x y
  exact (target.2 _ (issued.append route.walk)).trans (add_le_add_left below a)

end UndirectedSSSP.NativeLargeOuterReserve
