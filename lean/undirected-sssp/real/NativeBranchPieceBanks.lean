import NativeBranchPieces
import NativeIntegerBuckets

/-! Each vertex occupies one real split-bank slot. Atom members are contiguous
within a piece; the atom representatives enter each width bucket in tree DFS
order. Initialization and execution of the genuine three-level bank are charged
to that piece's own size. -/
noncomputable section
namespace UndirectedSSSP.NativeBranchPieceBanks
open scoped NNReal
open NativeSmallBranchInput (Input rooted allowance)
open NativeBranchDispatch (atom Atom representative)
open NativeBranchPieces (piece Piece)
open NativeSplitRegisters (Price)
open MSTTreeBuilder (Named)
open Accounting (bits L)
variable {n m h : Nat} (P : Input n m h)
set_option quotPrecheck false
local notation "G" => NativeBranchCalendarGeometry.ofInput P
local notation "win" => (NativeBranchWindows.windows G).get

private def walk (t : Named n m) (rest : List (Fin n)) : List (Fin n) :=
  match t with
  | .vertex x => x::rest
  | .join l _ r => walk l (walk r rest)

private theorem visits (t : Named n m) (rest : List (Fin n)) : walk t rest=AutomaticMarkedMST.vertices t++rest := by
  induction t generalizing rest with
  | vertex => rfl
  | join l d r il ir => rw [walk,il,ir,AutomaticMarkedMST.vertices,List.append_assoc]

def treeOrder := walk (rooted P).tree []
theorem preorder : treeOrder P=AutomaticMarkedMST.vertices (rooted P).tree := by rw [treeOrder,visits,List.append_nil]

def reps :=
  let partition := NativeBareComponents.partition P.edges (NativeBranchDispatch.flags P)
  (treeOrder P).filter (fun x => decide (partition.2.roots.get (partition.2.owner.get x)=x))

private theorem rep_id (a : Atom P) : atom P (representative P a)=a := (NativeRadialSCC.valid _).root a

private theorem tree_unique : (treeOrder P).Nodup := by
  simpa only [treeOrder,visits,List.append_nil] using AutomaticMarkedMST.vertex_unique (rooted P).valid

private theorem rep_mem (x : Fin n) : x∈reps P ↔ representative P (atom P x)=x := by
  have hit : x∈treeOrder P := by
    rw [treeOrder,visits,List.append_nil,AutomaticMarkedMST.vertex_mem,(rooted P).allSites]
    exact Finset.mem_univ _
  change _∈(treeOrder P).filter (fun x => decide (representative P (atom P x)=x)) ↔ _
  simp [hit]

def width : Fin n→Fin (5*n+1) :=
  let ws := NativeBranchWindows.windows G
  fun x => ⟨min (ws.get x).lowRank (5*n),Nat.lt_succ_of_le (min_le_right _ _)⟩

theorem width_id (x : Fin n) : (width P x).val=(win x).lowRank := by
  change min _ _=_
  apply Nat.min_eq_left
  by_cases z : NativeBranchCalendarGeometry.radius G x=0
  · rw [NativeBranchWindows.empty G z];exact Nat.zero_le _
  · have pos := lt_of_le_of_ne zero_le (Ne.symm z)
    rw [NativeBranchWindows.numbered G pos]
    have limits := NativeBranchRanks.indices G x pos
    rw [NativeBranchRanks.table_size] at limits
    have bound := (NativeBranchRanks.length_places G x pos).1.trans ((Nat.le_succ _).trans limits)
    apply bound.trans (Nat.mul_le_mul_left 5 _)
    let a := NativeBranchComponents.comparisonAt G x
    let ls := (NativeBareComponents.groups (G).edges (NativeBranchComponents.flags G)).get a
    have nd : ls.Nodup := NativeBareComponents.unique ..
    exact (nd.length_le_of_subset (l₂:=List.finRange n) (fun y _ => List.mem_finRange y)).trans_eq List.length_finRange

def ordered := NativeIntegerBuckets.order (width P) (reps P)
def atoms :=
  let pieces := (NativeBareComponents.partition P.edges (NativeBranchPieces.flags P)).2.owner
  BusinessIndex.bucketed (fun x => some (pieces.get x)) (ordered P)
def contents :=
  let marks := NativeBranchDispatch.flags P
  let owners := (NativeBareComponents.partition P.edges marks).2.owner
  let members := BusinessIndex.bucketed (fun x => some (owners.get x)) (List.finRange n)
  (atoms P).map (fun batch => batch.flatMap (fun x => members.get (owners.get x)))

private theorem inBatch (a : Piece P) (x : Fin n) : x∈(atoms P).get a ↔
    representative P (atom P x)=x ∧ piece P x=a := by
  rw [atoms,BusinessIndex.bucketed_at,List.mem_filter]
  simp only [ordered,(NativeIntegerBuckets.perm (width P) (reps P)).mem_iff,rep_mem,decide_eq_true_eq,Option.some.injEq]

theorem read (a : Piece P) : (contents P).get a=((atoms P).get a).flatMap
    (fun x => (NativeBareComponents.groups P.edges (NativeBranchDispatch.flags P)).get (atom P x)) := Vector.getElem_map _ a.isLt

theorem cells (a : Piece P) : ((contents P).get a).Perm ((NativeBranchPieces.groups P).get a) := by
  have distinct : ((atoms P).get a).Nodup := by
    rw [atoms,BusinessIndex.bucketed_at]
    exact (((NativeIntegerBuckets.perm (width P) (reps P)).nodup_iff.mpr ((tree_unique P).filter _))).filter _
  have atomMem (u x : Fin n) : x∈(NativeBareComponents.groups P.edges (NativeBranchDispatch.flags P)).get (atom P u) ↔ atom P x=atom P u := NativeBareComponents.group_at ..
  have nodup : ((contents P).get a).Nodup := by
    rw [read,List.nodup_flatMap]
    refine ⟨fun x _ => NativeBareComponents.unique ..,?_⟩
    apply distinct.imp_of_mem
    intro u v hu hv different
    apply List.disjoint_left.mpr
    intro x xu xv
    have same := ((atomMem _ _).mp xu).symm.trans ((atomMem _ _).mp xv)
    exact different (((inBatch P a u).mp hu).1.symm.trans ((congrArg (representative P) same).trans ((inBatch P a v).mp hv).1))
  apply (List.perm_ext_iff_of_nodup nodup (NativeBareComponents.unique ..)).mpr
  intro x
  rw [read,List.mem_flatMap,NativeBranchPieces.member]
  constructor
  · rintro ⟨u,listed,present⟩
    exact (NativeBranchPieces.atomic P ((atomMem _ _).mp present)).trans ((inBatch P a u).mp listed).2
  · intro here
    let u := representative P (atom P x)
    have same : atom P u=atom P x := rep_id P _
    exact ⟨u,(inBatch P a u).mpr ⟨congrArg (representative P) same,(NativeBranchPieces.atomic P same).trans here⟩,(atomMem u x).mpr same.symm⟩

abbrev length (a : Piece P) := ((contents P).get a).length

theorem inhabited (a : Piece P) : 0<length P a := (NativeBranchPieces.nonempty P a).trans_le (cells P a).length_eq.ge

def indices : (a : Piece P) → Fin n → Fin (length P a) :=
  let table := NativeGroupedSlots.slots (contents P)
  fun a => NativeGroupedSlots.index table (length P a) (inhabited P a)

theorem index_read (a : Piece P) (i : Fin (length P a)) :
    indices P a (((contents P).get a).get i)=i := by
  apply NativeGroupedSlots.index_at _ _ (inhabited P a)
  apply NativeGroupedSlots.read
  · intro b
    exact (cells P b).nodup_iff.mpr (NativeBareComponents.unique ..)
  · intro b c x l r
    exact ((NativeBranchPieces.member P b x).mp ((cells P b).mem_iff.mp l)).symm.trans
      ((NativeBranchPieces.member P c x).mp ((cells P c).mem_iff.mp r))

theorem address (x : Fin n) : ((contents P).get (piece P x)).get (indices P (piece P x) x)=x := by
  let a := piece P x
  have member : x∈(contents P).get a := (cells P a).mem_iff.mpr ((NativeBranchPieces.member P a x).mpr rfl)
  obtain ⟨i,read⟩ := List.mem_iff_get.mp member
  calc
    _ = ((contents P).get a).get (indices P a (((contents P).get a).get i)) := congrArg _ (congrArg (indices P a) read.symm)
    _ = _ := congrArg _ (index_read P a i)
    _ = _ := read

def decrease : (x : Fin n) → ℝ → NativeSplitRuns.Command (bits (length P (piece P x))) :=
  let rank := indices P
  let owner := (NativeBareComponents.partition P.edges (NativeBranchPieces.flags P)).2.owner
  fun x price => .decrease (NativeSplitRuns.handle (rank (owner.get x) x)) price

def prices (a : Piece P) : Vector Price (length P a) :=
  let record := NativeSmallBranchMetrics.table P
  let seed := fun x => (record.get x).length
  let ys := (contents P).get a
  ⟨(ys.map (fun x => ((seed x:ℝ):Price))).toArray,by simp [ys]⟩

def init (a : Piece P) := NativeSplitSetup.build 3 (bits (length P a)) (NativeSplitRuns.padded (prices P a))

def execute (a : Piece P) (actions : List (NativeSplitRuns.Command (bits (length P a)))) :=
  NativeSplitRuns.run 3 _ (init P a).state.bank actions

theorem measure (actions : (a : Piece P) → List (NativeSplitRuns.Command (bits (length P a)))) :
    (∑a : Piece P,((init P a).work+(execute P a (actions a)).work)) ≤
      79*(∑a : Piece P,(actions a).length)+440*allowance n m h := by
  let k := bits (bits (h+4))
  have bound (a : Piece P) : L (length P a)≤k := by
    have vol : length P a≤max 1 h := ((cells P a).length_eq.le.trans (NativeBranchPieces.volume P a))
    have l := (Accounting.bits_le (Accounting.iter_pos 3 (length P a))).trans (Accounting.bits_le (Accounting.iter_pos 2 (length P a)))
    exact l.trans (LocalCosts.bits_mono (LocalCosts.bits_mono (show length P a+2≤h+4 by omega)))
  have pos (a : Piece P) : 0<length P a := (NativeBranchPieces.nonempty P a).trans_le (cells P a).length_eq.ge
  have each (a : Piece P) : (init P a).work+(execute P a (actions a)).work≤79*(actions a).length+440*(length P a*k) :=
    (NativeSplitSetup.total (prices P a) (pos a) (actions a)).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (bound a))) _)
  apply (Finset.sum_le_sum (fun a _ => each a)).trans
  rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,←Finset.sum_mul]
  apply Nat.add_le_add_left
  apply Nat.mul_le_mul_left
  have total : (∑a : Piece P,length P a)≤n :=
    (Finset.sum_congr rfl (fun a _ => (cells P a).length_eq)).le.trans (NativeBranchPieces.mass P)
  change _≤m+(n+1)*(1+k)
  exact ((Nat.mul_le_mul total (by omega : k≤1+k)).trans (Nat.mul_le_mul_right _ (Nat.le_succ n))).trans (Nat.le_add_left _ _)

end UndirectedSSSP.NativeBranchPieceBanks
