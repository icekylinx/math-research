import NativeTwoPass
import NativeBaseCuts
import SSSP.GroupingCosts

/-! The exact small branch of the two-log local hierarchy. Only MSF edge
handles are sorted. Each original row pays its attained physical join.
The finite branch and the distortion-dependent branch each bound the
actual comparison trace without restricting the number of parallel rows. -/
noncomputable section
namespace UndirectedSSSP.NativeLocalBase

open scoped NNReal
open Accounting (bits)
open OriginalSSSP (Edges)
open NativeMergeHierarchy (Link)
open SSSP.OrderedGrouping.Costs (sort sort_correct sort_comparisons)
open Bottleneck (Path)
variable {n m : Nat}

def record (es : Edges n m) (i : Fin m) : Link n Nat ℝ :=
  ⟨(es.get i).left,(es.get i).right,i.val,(es.get i).weight⟩

private def cmp (x y : Link n Nat ℝ) := decide (x.height≤y.height)

def order (es : Edges n m) := sort cmp ((NativeTwoPass.selected es).map (record es))

theorem perm (es : Edges n m) : (order es).1.Perm ((NativeTwoPass.selected es).map (record es)) := by
  rw [order,sort_correct]
  exact List.mergeSort_perm ..

theorem ordered (es : Edges n m) : (order es).1.Pairwise (fun x y => x.height≤y.height) := by
  rw [order,sort_correct]
  have tr (x y z : Link n Nat ℝ) (a : cmp x y=true) (b : cmp y z=true) :
      cmp x z=true := decide_eq_true ((of_decide_eq_true a).trans (of_decide_eq_true b))
  have tot (x y : Link n Nat ℝ) : (cmp x y || cmp y x)=true := by
    simpa only [cmp,Bool.or_eq_true,decide_eq_true_eq] using le_total x.height y.height
  exact (List.pairwise_mergeSort tr tot _).imp of_decide_eq_true

theorem threshold (es : Edges n m) (allow : ℝ → Prop) (down : ∀ {a b}, a≤b → allow b → allow a) {x y : Fin n} :
    Path (NativeMergeHierarchy.Arc (order es).1 allow) x y ↔
      Path (fun u v => ∃ i,LocalArms.Uses es u i v ∧ allow ((es.get i).weight:ℝ)) x y := by
  have cut := HandledSpanningForest.threshold es (fun w => allow (w:ℝ)) (fun le ok => down (by exact_mod_cast le) ok) (x:=x) (y:=y)
  apply Iff.trans _ cut
  have eq {a b : Fin n} : NativeMergeHierarchy.Arc (order es).1 allow a b ↔
      HandledSpanningForest.Step es (fun w => allow (w:ℝ)) a b := by
    constructor
    · rintro ⟨l,inTree,small,ways⟩
      obtain ⟨i,sel,rfl⟩ := List.mem_map.mp ((perm es).mem_iff.mp inTree)
      rw [NativeTwoPass.same_handles] at sel
      exact ⟨i,sel,⟨_,rfl,rfl,ways.elim (fun ⟨l,r⟩ => .inl ⟨l.symm,r.symm⟩)
        (fun ⟨r,l⟩ => .inr ⟨l.symm,r.symm⟩)⟩,small⟩
    · rintro ⟨i,sel,⟨e,read,_,ways⟩,small⟩
      change some (es.get i)=some e at read
      obtain rfl := Option.some.inj read
      rw [←NativeTwoPass.same_handles] at sel
      exact ⟨record es i,(perm es).mem_iff.mpr (List.mem_map.mpr ⟨i,sel,rfl⟩),small,
        ways.elim (fun ⟨l,r⟩ => .inl ⟨l.symm,r.symm⟩) (fun ⟨r,l⟩ => .inr ⟨l.symm,r.symm⟩)⟩
  exact ⟨Path.mono (fun e => eq.mp e),Path.mono (fun e => eq.mpr e)⟩

theorem size (es : Edges n m) : (NativeTwoPass.selected es).length≤n := by
  rw [NativeTwoPass.same_handles]
  exact HandledSpanningForest.size es

theorem compares (es : Edges n m) {k : Nat} (fit : (NativeTwoPass.selected es).length≤k) :
    (order es).2 ≤ k*bits k := by
  let input := (NativeTwoPass.selected es).map (record es)
  have len : input.length≤k := (List.length_map ..).symm ▸ fit
  have work := sort_comparisons cmp (bits k) input (len.trans Nat.lt_log2_self.le)
  exact work.trans (Nat.mul_le_mul_right _ len)

private theorem grows (k : Nat) (high : 40≤k) : 2*(k+1)^4+2<2^k := by
  induction k,high using Nat.le_induction with
  | base => decide
  | succ j above ih =>
    have scaled := Nat.pow_le_pow_left (show 7*(j+2)≤8*(j+1) by omega) 4
    rw [Nat.mul_pow,Nat.mul_pow] at scaled
    norm_num at scaled
    have next : (j+2)^4≤2*(j+1)^4 := by omega
    rw [Nat.pow_succ 2 j]
    change 2*(j+2)^4+2<2^j*2
    omega

theorem small_bits (n : Nat) (small : n≤2*(bits (n+2))^4) : bits n ≤ 40 := by
  have range : (n+2).log2<40 := by
    by_contra! high
    have bad := grows _ high
    have attained := Nat.log2_self_le (show n+2≠0 by omega)
    unfold bits at small
    omega
  by_cases z : n=0
  · simp [bits,z]
  · have le := (Nat.le_log2 (show n+2≠0 by omega)).mpr ((Nat.log2_self_le z).trans (show n≤n+2 by omega))
    unfold bits; omega

theorem finite_sort (es : Edges n m) (small : n≤2*(bits (n+2))^4) : (order es).2≤40*n := by
  have raw := compares es (size es)
  exact raw.trans (by simpa [Nat.mul_comm] using Nat.mul_le_mul_left n (small_bits n small))

theorem distorted_sort (es : Edges n m) (j : Nat) (small : n≤2^(16*(j+5))) :
    (order es).2 ≤ n*(16*(j+5)+1) := by
  apply (compares es (size es)).trans (Nat.mul_le_mul_left _ _)
  unfold bits
  by_cases z : n=0
  · simp [z]
  · apply Nat.succ_le_succ
    apply Nat.lt_succ_iff.mp ((Nat.log2_lt z).mpr _)
    rw [Nat.pow_succ]
    have pos : 0<2^(16*(j+5)) := Nat.two_pow_pos _
    omega

end UndirectedSSSP.NativeLocalBase
