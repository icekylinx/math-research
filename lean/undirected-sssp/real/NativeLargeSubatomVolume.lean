import NativeLargeSubatoms

/-! Every materialized large-instance subatom occupies at most four
copies of a pivot-deleted piece. The proof also handles a singleton
marked vertex and every small ordinary SCC. -/
noncomputable section
namespace UndirectedSSSP.NativeLargeSubatomVolume
open scoped NNReal
open OriginalSSSP (Edges)
open TruncatedPrim (Connected)
open NativeLargePivots (Stage limit)
open NativeLargeGateGeometry (Price bank mac positions projected)
open NativeLargeGateSeeds (input groups gates)
open NativeLargeBottlenecks (radius)
open NativeLargeSubatoms (state Node Step)
open NativeWideBlocks (index decode price)
open LocalArms (Uses)
open Bottleneck (Path)
variable {n m j : Nat} {es : Edges n m} {conn : Connected (OriginalLocal.tagged es)} {s : Fin n}
variable (p : Stage es conn s j) (pos : ∀i,0<(es.get i).weight)
variable (out : NativeSmallBranchInput.Result (NativeAuxiliaryForest.input p pos))

theorem flip {x y : Fin n} (route : Path (NativeLargePivots.Step p) x y) : Path (NativeLargePivots.Step p) y x := by
  apply Kruskal.reverse_path _ route
  rintro a b ⟨⟨i,d⟩,known,left,right,x,y⟩
  exact ⟨(i,!d),known,by cases d <;> exact right,by cases d <;> exact left,y,x⟩

private theorem physical {i : Fin m} {x y} (use_ : Uses es x i y)
    (cheap : (es.get i).weight<max (radius p x) (radius p y)) : Path (NativeLargePivots.Step p) x y := by
  obtain ⟨_,read,_,ends⟩ := use_
  obtain rfl := Option.some.inj read
  have both (low : (es.get i).weight<max (radius p (es.get i).left) (radius p (es.get i).right)) :
      Path (NativeLargePivots.Step p) (es.get i).left (es.get i).right := by
    by_contra no
    exact (not_le_of_gt low) (NativeLargeBottlenecks.separated p i (.inr (.inr no)))
  rcases ends with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact both cheap
  · exact flip p (both (by rwa [max_comm]))

abbrev Ample (x : Fin (4*n)) := limit n≤((groups p pos out).get ((positions p pos out).get x)).length

private theorem travels (a : LocalCopies.Arc n m) (stored : a∈bank p pos out)
    (yes : ShadowCompiler.sameRow (input p pos out) (projected (es:=es) (mac p pos out) a)) :
    (positions p pos out).get (index a.tail)=(positions p pos out).get (index a.head) ∧
      (Ample p pos out (index a.tail) → Path (NativeLargePivots.Step p) a.tail.site a.head.site) := by
  have ranks : (positions p pos out).get (index a.tail)=(positions p pos out).get (index a.head) := yes.2.1
  refine ⟨ranks,fun big => ?_⟩
  have largeHead : Ample p pos out (index a.head) := by unfold Ample at big ⊢; rwa [←ranks]
  have small : (price es a:Price)<max (ShadowCompiler.price (input p pos out) (index a.tail))
      (ShadowCompiler.price (input p pos out) (index a.head)) := yes.2.2
  rw [←NativeLargeGateSeeds.read p pos out,←NativeLargeGateSeeds.read p pos out,
      NativeLargeGateSeeds.large_gate p pos out _ big,NativeLargeGateSeeds.large_gate p pos out _ largeHead] at small
  simp only [NativeWideBlocks.decode_index,←WithTop.coe_max,WithTop.coe_lt_coe] at small
  rcases NativeLargeGateGeometry.physical p pos out a stored with ⟨_,e⟩|⟨i,code,used,_⟩
  · rw [e]; exact .nil _
  · apply physical p used
    simpa [price,code] using small

private theorem edge {x y : Fin (4*n)} (one : Step p pos out x y) :
    (positions p pos out).get x=(positions p pos out).get y ∧
      (Ample p pos out x → Path (NativeLargePivots.Step p) (decode x).site (decode y).site) := by
  obtain ⟨e,member,yes,ends⟩ := (ShadowCompiler.atom_iff _).mp one
  obtain ⟨a,known,rfl⟩ := List.mem_map.mp member
  have ⟨ranks,path⟩ := travels p pos out a known yes
  rcases ends with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨ranks,fun h => by simpa [projected] using path h⟩
  · refine ⟨ranks.symm,fun h => ?_⟩
    have big : Ample p pos out (index a.tail) := by
      change Ample p pos out (index a.head) at h
      unfold Ample at h ⊢; rwa [ranks]
    simpa [projected] using flip p (path big)

theorem travels_in {x y : Fin (4*n)} (route : Path (Step p pos out) x y) :
    (positions p pos out).get x=(positions p pos out).get y ∧
      (Ample p pos out x → Path (NativeLargePivots.Step p) (decode x).site (decode y).site) := by
  induction route with
  | nil => exact ⟨rfl,fun _ => .nil _⟩
  | cons e _ ih =>
    obtain ⟨same,first⟩ := edge p pos out e
    refine ⟨same.trans ih.1,fun big => (first big).append (ih.2 ?_)⟩
    unfold Ample at big ⊢; rwa [←same]

private theorem length_le {α : Type*} [DecidableEq α] {xs ys : List α} (nodup : xs.Nodup) (subset : xs⊆ys) :
    xs.length≤ys.length := by
  have fin : xs.toFinset⊆ys.toFinset := fun _ h => List.mem_toFinset.mpr (subset (List.mem_toFinset.mp h))
  have low := (Finset.card_le_card fin).trans (List.toFinset_card_le ys)
  rwa [List.toFinset_card_of_nodup nodup] at low

theorem copy_count (xs : List (Fin (4*n))) (distinct : xs.Nodup) (sites : List (Fin n))
    (covers : ∀x∈xs,(decode x).site∈sites) : xs.length≤4*sites.length := by
  let copies := fun x : Fin n => (LocalCopies.copies x).map index
  have counted : (sites.flatMap copies).length=4*sites.length := by
    clear covers
    induction sites with
    | nil => rfl
    | cons a as ih =>
      simp only [List.flatMap_cons,List.length_append,List.length_cons]
      have eq : (copies a).length=4 := rfl
      rw [eq,ih,Nat.mul_succ,Nat.add_comm]
  rw [←counted]
  apply length_le distinct
  intro x h
  exact List.mem_flatMap.mpr ⟨(decode x).site,covers x h,List.mem_map.mpr ⟨decode x,
    (LocalCopies.copies_mem _ _).mpr rfl,NativeWideBlocks.index_decode _⟩⟩

theorem bounded {r : Fin (4*n)} {t : Node n m} (read : (state p pos out).trees.get r=some t) :
    t.leaves.length≤4*limit n := by
  have distinct := (NativeLargeSubatoms.valid p pos out).unique _ _ read
  obtain ⟨x,mem⟩ := List.exists_mem_of_ne_nil t.leaves (List.ne_nil_of_length_pos (NativeAtomBlock.nonempty t))
  have travel {y} (hit : y∈t.leaves) := travels_in p pos out
    ((NativeLargeSubatoms.materialized p pos out x y).mpr ⟨r,t,read,mem,hit⟩)
  by_cases large : Ample p pos out x
  · by_cases root : p.marked.get (decode x).site=true
    · have same {z} (walk : Path (NativeLargePivots.Step p) (decode x).site z) : z=(decode x).site := by
        cases walk with
        | nil => rfl
        | cons e _ => exact False.elim (Bool.noConfusion (e.choose_spec.2.2.2.1.symm.trans root))
      have m := copy_count t.leaves distinct [(decode x).site] (fun y hit => List.mem_singleton.mpr (same ((travel hit).2 large)))
      have positive : 0<limit n := Nat.pow_pos (Nat.succ_pos _)
      simpa only [List.length_singleton,Nat.mul_one] using m.trans (Nat.mul_le_mul_left 4 positive)
    · obtain ⟨section_,small,visits⟩ := NativeLargePivots.branch p (decode x).site (Bool.eq_false_of_not_eq_true root)
      exact (copy_count t.leaves distinct section_ (fun y h => visits _ ((travel h).2 large))).trans (Nat.mul_le_mul_left 4 small.le)
  · have small : ((groups p pos out).get ((positions p pos out).get x)).length<limit n := lt_of_not_ge large
    have fit : t.leaves.length≤((groups p pos out).get ((positions p pos out).get x)).length :=
      length_le distinct (fun y h => (NativeLargeGateSeeds.grouped p pos out y _).mpr (travel h).1.symm)
    omega

end UndirectedSSSP.NativeLargeSubatomVolume
