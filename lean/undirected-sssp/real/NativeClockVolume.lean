import NativeCappedClock
import Mathlib.Data.Fintype.Card

/-! Leaf counts of the concrete atom clocks. Capping and zero contraction
never increase the selected tree's population. -/

noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1600000
namespace UndirectedSSSP.NativeClockVolume
open scoped NNReal
open NativeCappedForest (ClockTree cap)
open NativeMergeHierarchy (Tree State Valid)
open OrderedCuts (rank)

theorem positive (t : ClockTree) : 0<rank.lpack t := by
  induction t with
  | vertex => exact Nat.zero_lt_one
  | join l w r il ir => exact Nat.add_pos_left il _

theorem cap_size (h : ℝ) (t : ClockTree) : rank.lpack (cap h t)=rank.lpack t := by
  induction t with
  | vertex => rfl
  | join l w r il ir => exact congrArg₂ Nat.add il ir

theorem contract (t : ClockTree) : rank.lpack (NativeAtomMerges.view t).tree≤rank.lpack t := by
  induction t with
  | vertex => exact le_rfl
  | join l w r il ir =>
    rw [NativeAtomMerges.view]
    split
    · exact Nat.add_le_add il ir
    · change 1≤rank.lpack l+rank.lpack r
      have lo := positive l
      omega

theorem tree_positive {n : Nat} {I W : Type*} (t : Tree n I W) : 0<t.leaves.length := by
  induction t with
  | leaf => exact Nat.zero_lt_one
  | join l e r il ir => simpa only [Tree.leaves,List.length_append] using Nat.add_pos_left il r.leaves.length

theorem erase_size {n : Nat} {I : Type*} (t : Tree n I ℝ) (mark : Fin n → Bool) :
    rank.lpack (t.erase mark)=t.leaves.length := by
  induction t with
  | leaf => rfl
  | join l e r il ir =>
    change rank.lpack (l.erase mark)+rank.lpack (r.erase mark)=(l.leaves++r.leaves).length
    rw [il,ir,List.length_append]

theorem family {n : Nat} {I : Type*} (state : State n I ℝ) (valid : Valid state) (nonempty : 0<n) (r : Nat) :
    rank.lpack (NativeBaseCuts.family state r)≤n := by
  unfold NativeBaseCuts.family
  split
  · rename_i inside
    cases read : state.trees.get ⟨r,inside⟩ with
    | none => exact nonempty
    | some t =>
      simp only [Option.map_some,Option.getD_some,erase_size]
      simpa only [Fintype.card_fin] using (valid.unique _ _ read).length_le_card
  · exact nonempty

variable {n m k v : Nat} {s : Fin n} {es : OriginalMarks.Original n m}
  {p : OriginalMarks.Prepared es s k} {g : HardeningPipeline.Geometry es p}
  {ports : Fin v → NativeRoles.Address n} {K factor : ℝ≥0}
  {one : 1≤K} {ε ceiling : ℝ≥0} {a : NativeAtomPorts.Atom g ports K factor}

theorem atom (c : NativeAtomClock.Compiled one ε ceiling a) : rank.lpack c.tree≤v+v := by
  have valid : Valid c.cache.state := by
    rw [c.cache.state_exact]
    exact NativeMergeHierarchy.build_valid _
  have tree : c.tree=(NativeAtomMerges.view (NativeBaseCuts.family c.cache.state c.cache.root)).tree :=
    c.tree_exact.trans c.cache.tree.symm
  rw [tree]
  exact (contract _).trans (family _ valid (by have h := a.anchor.isLt;omega) _)

theorem clipped (c : NativeAtomClock.Compiled one ε ceiling a) (fl : 1≤factor) :
    rank.lpack (NativeCappedClock.build c fl).tree≤v+v := by
  change rank.lpack (NativeAtomMerges.view (cap ceiling c.tree)).tree≤_
  exact (contract _).trans ((cap_size ceiling c.tree) ▸ atom c)

end UndirectedSSSP.NativeClockVolume
