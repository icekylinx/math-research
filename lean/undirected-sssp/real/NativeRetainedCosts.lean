import NativeLargePivots

/-! An original retained MST edge has no cheaper physical detour. The
cut witness of its actual four-pass extraction is respected by every
planning walk, so no retained forest edge is lost at the local pruning
threshold, including ties. -/
noncomputable section
namespace UndirectedSSSP.NativeRetainedCosts
open scoped NNReal
open NativeLargePivots (Stage)
open TruncatedPrim (Connected Dart tail head)
open LocalArms (physical Price Uses)
open PathBound (Weighted)
open OriginalSSSP (Edges)
variable {n m j : Nat} {es : Edges n m} {conn : Connected (OriginalLocal.tagged es)} {s : Fin n}

private theorem nonneg {x y c} (path : Weighted (physical es) x y c) : 0≤c := by
  induction path with
  | nil => exact le_rfl
  | cons e _ ih => obtain ⟨i,_,rfl⟩ := e; exact add_nonneg (NNReal.coe_nonneg _) ih

private theorem as_dart {u v i} (row : Uses es u i v) :
    ∃d : Dart m,d.1=i ∧ tail (OriginalLocal.tagged es) d=u ∧ head (OriginalLocal.tagged es) d=v := by
  obtain ⟨_,look,_,ends⟩ := row
  obtain rfl := Option.some.inj look
  rcases ends with ⟨a,b⟩|⟨a,b⟩
  · exact ⟨(i,false),rfl,a,b⟩
  · exact ⟨(i,true),rfl,b,a⟩

private theorem nontrivial {bound : ℝ} {S : Finset (Fin n)}
    (cross : ∀{x y a},x∈S → y∉S → physical es x a y → bound≤a)
    {x y w} (path : Weighted (physical es) x y w) (start : x∈S) (finish : y∉S) : bound≤w := by
  induction path with
  | nil => contradiction
  | @cons x y z a b edge rest ih =>
    by_cases inY : y∈S
    · obtain ⟨i,_,rfl⟩ := edge
      exact (ih inY finish).trans (le_add_of_nonneg_left (NNReal.coe_nonneg _))
    · exact (cross start inY edge).trans (le_add_of_nonneg_right (nonneg rest))

theorem lower (i : Fin m) (witness : TruncatedPrim.CutWitness (OriginalLocal.tagged es) i) {w : ℝ}
    (path : Weighted (physical es) (es.get i).left (es.get i).right w) : Price es i≤w := by
  obtain ⟨S,d,read,cut,least⟩ := witness
  have pay {x y a} (sx : x∈S) (sy : y∉S) (e : physical es x a y) : Price es i≤a := by
    obtain ⟨k,hop,rfl⟩ := e
    obtain ⟨dv,atK,src,dst⟩ := as_dart hop
    have low := least dv ⟨src ▸ sx,dst ▸ sy⟩
    change toLex ((es.get d.1).weight,d.1)≤toLex ((es.get dv.1).weight,dv.1) at low
    rw [read,atK] at low
    rcases Prod.Lex.toLex_le_toLex.mp low with lt|⟨eq,_⟩
    · exact_mod_cast lt.le
    · exact_mod_cast eq.le
  obtain ⟨k,b⟩ := d
  cases b with
  | false => exact nontrivial (S:=S) pay path (read ▸ cut.1) (read ▸ cut.2)
  | true =>
    have back := PaddedBalls.reverse_walk (edge:=physical es)
      (fun e => by obtain ⟨k,hop,same⟩ := e; exact ⟨k,hop.reverse,same⟩) path
    exact nontrivial (S:=S) pay back (read ▸ cut.1) (read ▸ cut.2)

theorem keep (p : Stage es conn s j) {i : Fin m} (member : i∈p.mst.tree.ids) : p.keep.get i=true := by
  obtain ⟨d,w,ok⟩ := NativeLargePivots.numbered p i
  have stored := ReferenceOwnerRadii.named_in_selected p.mst.valid member
  have cheap : (es.get i).weight≤d := by exact_mod_cast lower i ((HandledPrimMST.four (OriginalLocal.tagged es) conn).witnessed i stored) w
  exact ok.mpr (cheap.trans (le_mul_of_one_le_left' (one_le_pow_of_one_le' (by norm_num : (1:ℝ≥0)≤2) _)))

end UndirectedSSSP.NativeRetainedCosts
