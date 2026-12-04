import NativeLargeRequests
import NativeNamedScale

/-! The actual large local macro test. An intra-owner row uses zero
correction. A surviving cross-owner row names its real dictionary
address and receives a physical pivot-to-pivot detour. The comparison
with twice the distortion is performed on each original ordinal. -/
noncomputable section
namespace UndirectedSSSP.NativeLargePrices
open scoped NNReal
open OriginalSSSP (Edges)
open NativeLargePivots (Stage)
open NativeLargeOwners (arms sites)
open NativeLargeRequests (Id raw originals reduced)
open TruncatedPrim (Connected)
open OriginalOutput (OriginalWalk)
variable {n m j : Nat} {es : Edges n m} {conn : Connected (OriginalLocal.tagged es)} {s : Fin n}
variable (p : Stage es conn s j) (pos : ∀i,0<(es.get i).weight)
abbrev Row := Fin (HostReferencePairs.runs (raw p)).length

def key := NativeParallelNames.names (raw p)

def found (i : Fin m) (live : p.keep.get i=true) (cross : (arms p (es.get i).left).owner≠(arms p (es.get i).right).owner) : Id p :=
  ((NativeLargeRequests.inverse p).get i).get (by obtain ⟨r,h,_⟩ := NativeLargeRequests.present p live cross; simp [h])

theorem found_at (i : Fin m) (live : p.keep.get i=true) (cross : (arms p (es.get i).left).owner≠(arms p (es.get i).right).owner) :
    (originals p).get (found p i live cross)=i := by
  obtain ⟨r,h,a⟩ := NativeLargeRequests.present p live cross
  exact (show found p i live cross=r from Option.get_of_mem _ h) ▸ a

structure Entry (p : Stage es conn s j) (pos : ∀i,0<(es.get i).weight) where
  address : Option (NativeNamedScale.Slot (reduced p pos))
  correction : ℝ≥0
  scaled : ℝ≥0

def entries : Vector (Entry p pos) m :=
  let slots := NativeLargeRequests.inverse p
  let owner := arms p
  let pairs := key p
  let names := NativeNamedScale.build (reduced p pos) j
  let live := p.keep
  Vector.ofFn (fun i =>
    let e := es.get i
    if h : live.get i=true then
      if cross : (owner e.left).owner≠(owner e.right).owner then
        let old := (slots.get i).get (by obtain ⟨r,h,_⟩ := NativeLargeRequests.present p h cross; simp [slots,h])
        let r := pairs old
        let q := NativeNamedScale.lookup names r
        ⟨some (names.names.get r),q.raw,q.twiceScaled⟩
      else ⟨none,0,0⟩
    else ⟨none,0,0⟩)

theorem get (i : Fin m) :
    (entries p pos).get i=
      if h : p.keep.get i=true then
        if cross : (arms p (es.get i).left).owner≠(arms p (es.get i).right).owner then
          let r := key p (found p i h cross)
          let bank := NativeNamedScale.build (reduced p pos) j
          let q := NativeNamedScale.lookup bank r
          ⟨some (bank.names.get r),q.raw,q.twiceScaled⟩
        else ⟨none,0,0⟩
      else ⟨none,0,0⟩ := Vector.getElem_ofFn _

theorem cost (i : Fin m) : ((entries p pos).get i).scaled=2^(j+1)*((entries p pos).get i).correction := by
  rw [get]; split
  · split
    · exact (NativeNamedScale.lookup_eq _ _).2
    · simp
  · simp

theorem same (i : Fin m) (own : (arms p (es.get i).left).owner=(arms p (es.get i).right).owner) :
    ((entries p pos).get i).correction=0 := by rw [get]; split <;> simp [own]

theorem route (i : Fin m) (live : p.keep.get i=true) :
    ∃ c,OriginalWalk (OriginalSSSP.Graph es) ((sites p).get (arms p (es.get i).left).owner)
      ((sites p).get (arms p (es.get i).right).owner) c ∧ c≤((entries p pos).get i).correction := by
  by_cases own : (arms p (es.get i).left).owner=(arms p (es.get i).right).owner
  · rw [own,same p pos i own]; exact ⟨0,.nil,le_rfl⟩
  · let old := found p i live own
    let r := key p old
    let bank := NativeNamedScale.build (reduced p pos) j
    obtain ⟨c,path,paid⟩ := NativeNamedScale.route bank r
    have phys := NativeLargeRequests.support p pos _ path
    have ren := (NativeParallelNames.named (raw p) old).1
    have ends := HostReferencePairs.same_ends (raw p) _ old ren
    have reducedRow : ((reduced p pos).edges.get r)=(raw p).get ((NativeParallelNames.best (raw p)).get r) := NativeParallelNames.row _ _
    have oldRow := NativeLargeRequests.endpoints p old
    have input : (originals p).get old=i := found_at p i live own
    rw [input] at oldRow
    rw [reducedRow] at phys
    rw [oldRow] at ends
    have alt : ((entries p pos).get i).correction=(NativeNamedScale.lookup bank r).raw := by
      rw [get,dite_eq_left live,dite_eq_left own]
    refine ⟨c,?_,alt.symm ▸ paid⟩
    rcases ends with ⟨a,b⟩|⟨a,b⟩
    · simpa only [r,key,a,b] using phys
    · simpa only [r,key,a,b] using ZeroContraction.reverse_walk phys

def radial :=
  let data := entries p pos
  let keep := p.keep
  Vector.ofFn (fun i => keep.get i && decide ((data.get i).scaled≤(es.get i).weight))

theorem eligible (i : Fin m) : (radial p pos).get i=true ↔
    p.keep.get i=true ∧ 2^(j+1)*((entries p pos).get i).correction≤(es.get i).weight := by
  rw [show (radial p pos).get i=(_ && _) from Vector.getElem_ofFn _]
  simp only [Bool.and_eq_true,decide_eq_true_eq,cost]

end UndirectedSSSP.NativeLargePrices
