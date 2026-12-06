import NativeLargeSubatomVolume

/-! All internal rows of an actual subatom have positive physical cost:
a zero inward-to-outward switch cannot return within a macro-free SCC.
The source directory is reused to retain precisely those rows whose
head belongs to the same subatom. -/
noncomputable section
namespace UndirectedSSSP.NativeLargeInternalRows
open scoped NNReal BigOperators
open OriginalSSSP (Edges)
open LocalCopies (Arc Copy Mesh Phase)
open NativeWideBlocks (decode index reset price)
open NativeLargePivots (Stage)
open NativeLargeGateGeometry (bank mac positions net)
open NativeLargeShellBank (grid)
open NativeLargeSubatoms (state directory batches Node)
open TruncatedPrim (Connected)
open NativeRadialEnvelope (Directed)
open Bottleneck (Path)
variable {n m j : Nat} {es : Edges n m} {conn : Connected (OriginalLocal.tagged es)} {s : Fin n}

def mode (c : Copy n) := match c.phase with | .inward => 0 | .outward => 1

private theorem scatter (g : Mesh n) (classifier : Fin m→Bool) (i : Fin m) {l r : Fin n} {a : Arc n m}
    (h : a∈LocalCopies.scatter g classifier i l r) :
    a.id=some i ∧ (classifier i=false → mode a.tail=mode a.head) := by
  obtain ⟨c,_,found⟩ := List.mem_filterMap.mp h
  cases adv : LocalCopies.advance g (classifier i) c r with
  | none => simp [adv] at found
  | some d =>
    simp only [adv,Option.map_some,Option.some.injEq] at found
    subst a
    refine ⟨rfl,fun rad => ?_⟩
    rw [rad] at adv
    have where_ := (NativeWideOrder.advance_spec g adv).2.2.2
    rw [where_]; rfl

theorem modes (g : Mesh n) (classifier : Fin m→Bool) {a : Arc n m}
    (built : a∈NativeWideBlocks.bank es g classifier) :
    (a.id=none ∧ mode a.tail=0 ∧ mode a.head=1) ∨ ∃i,a.id=some i ∧ (classifier i=false → mode a.tail=mode a.head) := by
  rcases List.mem_append.mp built with row|turn
  · obtain ⟨i,_,f⟩ := List.mem_flatMap.mp row
    exact .inr ⟨i,(List.mem_append.mp f).elim (scatter g classifier i) (scatter g classifier i)⟩
  · obtain ⟨x,_,member⟩ := List.mem_flatMap.mp turn
    obtain ⟨c,_,found⟩ := List.mem_filterMap.mp member
    split at found
    · rename_i live
      cases found
      exact .inl ⟨rfl,by simp [mode,live.1],rfl⟩
    · contradiction

variable (p : Stage es conn s j) (pos : ∀i,0<(es.get i).weight)
variable (out : NativeSmallBranchInput.Result (NativeAuxiliaryForest.input p pos))

private theorem underlying {a : Arc n m} (member : a∈bank p pos out) :
    a∈NativeWideBlocks.bank es (grid p pos out) (mac p pos out) := by
  change a∈NativeLargeShellBank.rows p pos out at member
  rw [NativeLargeShellBank.source_rows] at member
  exact (List.mem_filter.mp member).1

theorem monotone {x y : Fin (4*n)} (walk : Path (Directed (net p pos out)) x y) :
    mode (decode x)≤mode (decode y) := by
  induction walk with
  | nil => rfl
  | cons edge _ ih =>
    apply le_trans _ ih
    obtain ⟨l,known,rfl,rfl⟩ := edge
    obtain ⟨a,physical,rfl⟩ := List.mem_map.mp known
    obtain ⟨source,normal⟩ := List.mem_filter.mp physical
    change mode (decode (index a.tail))≤mode (decode (index a.head))
    rw [NativeWideBlocks.decode_index,NativeWideBlocks.decode_index]
    rcases modes (grid p pos out) (mac p pos out) (underlying p pos out source) with ⟨_,l,r⟩|⟨i,id,eq⟩
    · rw [l,r]; decide
    · exact (eq (by simpa [reset,id] using normal)).le

theorem numbered {a : Arc n m} (member : a∈bank p pos out)
    (same : (positions p pos out).get (index a.tail)=(positions p pos out).get (index a.head)) :
    ∃i,a.id=some i ∧ LocalArms.Uses es a.tail.site i a.head.site ∧ price es a=(es.get i).weight := by
  rcases NativeLargeGateGeometry.physical p pos out a member with ⟨zero,_⟩|⟨i,id,hop,_⟩
  · rw [NativeLargeGateGeometry.rank,NativeLargeGateGeometry.rank,Fin.rev_inj] at same
    have loop := ((NativeRadialSCC.exact_classes (net p pos out) (index a.tail) (index a.head)).mp same).2
    have back := monotone p pos out loop
    rw [NativeWideBlocks.decode_index,NativeWideBlocks.decode_index] at back
    rcases modes (grid p pos out) (mac p pos out) (underlying p pos out member) with ⟨_,l,r⟩|⟨i,other,_⟩
    · rw [l,r] at back; omega
    · rw [zero] at other; contradiction
  · exact ⟨i,id,hop,by simp [price,id]⟩

def owner := NativeAtomRouting.owner (directory p pos out)

theorem owns_iff {r : Fin (4*n)} {t : Node n m} (read : (state p pos out).trees.get r=some t) (x : Fin (4*n)) :
    owner p pos out x=r ↔ x∈t.leaves := by
  constructor
  · intro atRoot
    let dir := directory p pos out
    obtain ⟨i,idx,where_⟩ := dir.covers (NativeLargeSubatoms.valid p pos out) x
    have stored : NativeMergeHierarchy.owns (state p pos out) i.1 x := where_ ▸ dir.named i
    have owns := NativeAtomRouting.owns_at dir (NativeLargeSubatoms.valid p pos out) i.1 x stored
    obtain rfl : i.1=r := owns.symm.trans atRoot
    obtain ⟨u,entry,contained⟩ := stored
    exact Option.some.inj (entry.symm.trans read) ▸ contained
  · exact NativeAtomRouting.inside (directory p pos out) (NativeLargeSubatoms.valid p pos out) r t read x

def rows (r : Fin (4*n)) :=
  let names := owner p pos out
  ((batches p pos out).get r).filter (fun a => decide (names (index a.head)=r))

theorem resident {r : Fin (4*n)} {t : Node n m} (read : (state p pos out).trees.get r=some t) (a : Arc n m) :
    a∈rows p pos out r ↔ a∈bank p pos out ∧ index a.tail∈t.leaves ∧ index a.head∈t.leaves := by
  rw [rows,List.mem_filter,decide_eq_true_eq]
  rw [show a∈(batches p pos out).get r ↔ _ from NativeAtomRouting.listed _ _ _ r a]
  change (a∈bank p pos out ∧ owner p pos out (index a.tail)=r) ∧ owner p pos out (index a.head)=r ↔ _
  rw [owns_iff p pos out read,owns_iff p pos out read,and_assoc]

theorem row {r : Fin (4*n)} {t : Node n m} (read : (state p pos out).trees.get r=some t) {a : Arc n m}
    (member : a∈rows p pos out r) : ∃i,a.id=some i ∧ LocalArms.Uses es a.tail.site i a.head.site ∧
      price es a=(es.get i).weight := by
  obtain ⟨actual,from_,to_⟩ := (resident p pos out read a).mp member
  apply numbered p pos out actual
  apply (NativeLargeSubatomVolume.travels_in p pos out _).1
  exact (NativeLargeSubatoms.materialized p pos out _ _).mpr ⟨r,t,read,from_,to_⟩

theorem total : (∑r : Fin (4*n),(rows p pos out r).length)≤(bank p pos out).length := by
  rw [←NativeLargeSubatoms.row_volume]
  exact Finset.sum_le_sum (fun _ _ => List.length_filter_le ..)

end UndirectedSSSP.NativeLargeInternalRows
