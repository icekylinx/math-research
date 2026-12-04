import NativeSubatomEventStream
import NativeSubatomEventVolume
import NativePhysicalPreorder

/-! The actual componentwise merge replay produces a joined certificate
forest. Immutable input ordinals retrieve the true price, rounded
level, physical endpoints, and exact edge length for each retained
link. The explicit certificate preorder is shared by all local nodes. -/
noncomputable section
namespace UndirectedSSSP.NativeSubatomPhysicalForest
open scoped NNReal
open OriginalSSSP (Edges)
open TruncatedPrim (Connected)
open NativeSubatomEventOrder (schedule)
open NativeSubatomMergeEdges (Point)
open NativeMergeHierarchy (Link Tree)
variable {n m : Nat} (es : Edges n m) (conn : Connected (OriginalLocal.tagged es)) (s : Fin n) (j : Nat)
set_option quotPrecheck false
abbrev Slot := Fin (schedule es conn s j).length
abbrev Row := Link (4*n+n) (Slot es conn s j) Nat
abbrev Branch := Tree (4*n+n) (Slot es conn s j) Nat
def source := (schedule es conn s j).toArray.toVector

def rows : List (Row es conn s j) :=
  let orig := source es conn s j
  List.ofFn fun i : Slot es conn s j => let e := (orig.get i).1
    ⟨e.tail,e.head,i,i.val⟩

theorem ordered : (rows es conn s j).Pairwise (fun a b => a.height≤b.height) := by
  apply List.pairwise_iff_getElem.mpr
  intro a b ha hb h
  simpa only [rows,List.getElem_ofFn] using h.le

def compiled := NativeMergeCost.build (rows es conn s j)
abbrev state := (compiled es conn s j).1
abbrev forest := NativeMergeHierarchy.forest (state es conn s j)
local notation "S" => state es conn s j
local notation "F" => forest es conn s j
local notation "src" => source es conn s j

theorem valid : NativeMergeHierarchy.Valid S := by
  change NativeMergeHierarchy.Valid (NativeMergeCost.build _).1
  rw [NativeMergeCost.exact]
  exact NativeMergeHierarchy.build_valid _

theorem partition : ((F).flatMap Tree.leaves).Perm (List.finRange (4*n+n)) := NativeForestVolume.all_names _ (valid es conn s j)

theorem joined (t : Branch es conn s j) (mem : t∈F) : t.Joined := by
  obtain ⟨r,h⟩ := (NativeMergeHierarchy.mem_forest ..).mp mem
  exact (valid es conn s j).joined r t h

theorem known {t : Branch es conn s j} (mem : t∈F) {e : Row es conn s j} (occurs : e∈t.links) :
    let r := ((src).get e.id).1
    e.tail=r.tail ∧ e.head=r.head ∧ e.height=e.id.val := by
  change t∈NativeMergeHierarchy.forest (NativeMergeCost.build (rows es conn s j)).1 at mem
  rw [NativeMergeCost.exact] at mem
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp (NativeMergeHierarchy.forest_link (ordered es conn s j) mem occurs)
  exact ⟨rfl,rfl,rfl⟩

def attachLeg (w : NativeSubatomMergeEdges.Event es conn s j)
    (used : w∈NativeSubatomMergeEdges.events es conn s j) (a b : Point n) (l : a=w.tail) (r : b=w.head) :
    NativeClockGaps.Leg (OriginalSSSP.Graph es) NativeSubatomPhysicalEdges.anchors a b :=
  ⟨NativeSubatomPhysicalEdges.length es conn s j w.id,by
    change NativeClockGaps.Route _ (NativeSubatomMergeEdges.site a) (NativeSubatomMergeEdges.site b) _
    rw [l,r]
    exact NativeSubatomPhysicalEdges.route es conn s j w used,0,by change |(0:ℝ)-0|≤0;norm_num⟩

def legs : NativeCertificateOrder.Edges S (OriginalSSSP.Graph es) NativeSubatomPhysicalEdges.anchors :=
  fun a _t read e occurs =>
    let h := known es conn s j ((NativeMergeHierarchy.mem_forest ..).mpr ⟨a,read⟩) occurs
    let w := (src).get e.id
    attachLeg es conn s j w.1 (NativeSubatomEventStream.source es conn s j w (List.get_mem _ e.id)).1 e.tail e.head h.1 h.2.1

theorem cost (a : Point n) (t : Branch es conn s j) (read : (S).trees.get a=some t) (e : Row es conn s j) (occurs : e∈t.links) :
    (legs es conn s j a t read e occurs).cost=(NativeSubatomPhysicalEdges.length es conn s j ((src).get e.id).1.id:ℝ) := by
  change (_:ℝ)+(0:ℝ≥0)=_
  simp
  rfl

theorem preorder : (NativePhysicalPreorder.run S).sites.Perm (List.finRange (4*n+n)) :=
  NativePhysicalPreorder.partition S (valid es conn s j) (legs es conn s j)

theorem paid : (compiled es conn s j).2≤8*(17*n+1+2*(n/NativeLocalPivots.limit n))+
    (4*n+n)*(Accounting.L (4*n+n)+3) := by
  apply (NativeMergeCost.parent_reads (rows es conn s j)).trans
  rw [rows,List.length_ofFn]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left 8 (NativeSubatomEventVolume.measured es conn s j)) _

end UndirectedSSSP.NativeSubatomPhysicalForest
