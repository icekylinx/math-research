import NativeLocalGatePass
import NativeDeletionVolume

/-! Section 6 local pivots on the actual two-pass tree, including the
branch points of its marked subtree. The compact dense vertex mask is
used both for physical corridor signatures and for ordinary word lifts.
Every surviving connected set of original tree rows has fewer than
the fourth power of the local logarithm vertices. -/
noncomputable section
namespace UndirectedSSSP.NativeLocalPivots

open scoped NNReal
open TreeMarks (Forest countMarks)
open PostorderMarks (labels groups edge flags)
open GlobalCost (totalMass branch sealHosts)
open ReferencePivots (nodes node_mem SmallMass)
open OriginalSSSP (Edges)
open TruncatedPrim (Connected Dart tail head)
open Bottleneck (Path)
variable {n m : Nat} (es : Edges n m) (conn : Connected (OriginalLocal.tagged es)) (s : Fin n)

def limit (n : Nat) := (Accounting.bits (n+2))^4
theorem limit_pos (n : Nat) : 0<limit n := Nat.pow_pos (Accounting.bits_pos _)

def shape := AutomaticMarkedMST.shape (NativeLocalGatePass.tree es conn s).tree .nil .nil
def marked := (branch (sealHosts (fun _ => 1) (limit n) (shape es conn s)).1).1
def pivots := nodes (marked es conn s) s
def bits := MSTTreeBuilder.flagIds n (pivots es conn s)

theorem flagged (v : Fin n) : (bits es conn s).get v=true ↔ v=s ∨ v∈flags (marked es conn s) :=
  (MSTTreeBuilder.flagged _ _).trans (node_mem _ _ _)

theorem pivot_source : (bits es conn s).get s=true := (flagged es conn s s).mpr (.inl rfl)

private theorem unit_size {A : Type*} (f : Forest A) : totalMass (fun _ => 1) f=f.size := by
  induction f <;> simp_all [totalMass,Forest.size]

theorem pivot_count : (pivots es conn s).length≤1+2*(n/limit n) := by
  let t := shape es conn s
  let sealed := (sealHosts (fun _ => 1) (limit n) t).1
  let branched := marked es conn s
  have amount : totalMass (fun _ => 1) t=n := (unit_size t).trans (AutomaticMarkedMST.shape_size _)
  have paid := GlobalCost.seal_mass (fun _ => 1) (limit n) t
  have small : countMarks sealed≤n/limit n := by
    apply (Nat.le_div_iff_mul_le (limit_pos n)).mpr
    rw [Nat.mul_comm]
    exact (Nat.le_add_right _ _).trans (paid.trans_eq amount)
  have saved := GlobalCost.branch_mass sealed
  have bound : countMarks branched≤2*countMarks sealed := (Nat.le_add_right _ _).trans saved
  have setEq : (nodes branched s).toFinset=insert s (flags branched).toFinset := by
    ext v
    simpa only [List.mem_toFinset, Finset.mem_insert] using node_mem branched s v
  change (nodes branched s).length≤_
  rw [←List.toFinset_card_of_nodup (ReferencePivots.nodes_nodup branched s),setEq]
  calc
    _ ≤ (flags branched).toFinset.card+1 := Finset.card_insert_le _ _
    _ ≤ (flags branched).length+1 := Nat.succ_le_succ (List.toFinset_card_le _)
    _ = countMarks branched+1 := by rw [PostorderMarks.flag_count]
    _ ≤ _ := by omega

theorem marked_shape : (marked es conn s).map Prod.fst=shape es conn s := by
  unfold marked
  rw [NativeDeletionVolume.branch_erase,NativeDeletionVolume.seal_erase]

theorem small_groups (G : List (Fin n)) (inside : G∈groups (marked es conn s)) : G.length<limit n := by
  have spec := ReferencePivots.seal_small (fun _ : Fin n => 1) (limit n) (shape es conn s)
  have small : SmallMass (fun _ => 1) (limit n) (marked es conn s) :=
    (ReferencePivots.branch_small _ _ _ spec.2).1
  have mass := NativeAtomVolume.groups_mass _ _ _ small _ inside
  simpa using mass

/-- Only actual kept row IDs may be traversed and both endpoint pivots
are removed. The vertex of a length-zero walk must also be unmarked. -/
def Step (x y : Fin n) : Prop :=
  ∃ d : Dart m,d.1∈NativeTwoPass.selected es ∧ tail (OriginalLocal.tagged es) d=x ∧
    head (OriginalLocal.tagged es) d=y ∧ (bits es conn s).get x=false ∧ (bits es conn s).get y=false

theorem deleted (x : Fin n) (unmarked : (bits es conn s).get x=false) :
    ∃ G : List (Fin n),G.length<limit n ∧ ∀ y,Path (Step es conn s) x y → y∈G := by
  let f := marked es conn s
  have eq : labels Prod.fst f=labels id (shape es conn s) := by
    rw [←marked_shape es conn s,PostorderMarks.labels_map]
    rfl
  have clear {v : Fin n} (free : (bits es conn s).get v=false) : v∉flags f := fun mem =>
    Bool.noConfusion (free.symm.trans ((flagged es conn s v).mpr (.inr mem)))
  have all := AutomaticMarkedMST.shape_all (NativeLocalGatePass.tree es conn s) x
  have nd := AutomaticMarkedMST.shape_unique (NativeLocalGatePass.tree es conn s).valid
  obtain ⟨G,listed,whole⟩ := PostorderMarks.component_group f (eq.symm ▸ nd) (fun _ => True)
    x (eq.symm ▸ all) (clear unmarked)
  refine ⟨G,small_groups es conn s G listed,fun y route => whole _ ?_⟩
  have arc {a b : Fin n} (step : Step es conn s a b) :
      edge Prod.fst f a b ∧ a∉flags f ∧ b∉flags f ∧ True ∧ True := by
    obtain ⟨d,kept,src,dst,l,r⟩ := step
    rw [NativeTwoPass.same_handles] at kept
    have adj := NativeDeletionVolume.from_dart (NativeLocalGatePass.tree es conn s).valid d
      ((NativeLocalGatePass.real_id es conn s _).mpr kept)
    rw [src,dst] at adj
    have here := AutomaticMarkedMST.in_shape (NativeLocalGatePass.tree es conn s).tree .nil .nil _ _ (.inl adj)
    have pure : edge id (shape es conn s) a b := here
    rw [←marked_shape es conn s] at pure
    exact ⟨(PostorderMarks.edge_map id Prod.fst f a b).mp pure,clear l,clear r,trivial,trivial⟩
  have across {a b : Fin n} (p : Path (Step es conn s) a b) :
      Relation.ReflTransGen (fun u v => edge Prod.fst f u v ∧ u∉flags f ∧ v∉flags f ∧ True ∧ True) a b := by
    induction p with
    | nil => exact .refl
    | cons e _ ih => exact .head (arc e) ih
  exact across route

end UndirectedSSSP.NativeLocalPivots
