import NativeGraftedClocks

/-! Characterize a failed exterior move in the installed skeleton.
It must go backward at a positive original bucket. The two named
states meet at precisely that bucket, and occur in the reverse order
in the scheduled native roster. -/

namespace UndirectedSSSP.NativeGraftObstructions
open NativeMergeHierarchy (Tree Link)
open NativeZeroGraft (Shell plain item)
open OrderedCuts (permits)
open MarkTree (Site)
variable {n : Nat} {I A : Type*} (raw : A→Tree n I Nat) (width : Nat→ℝ)

inductive Corresponds : Shell A→Tree n I Nat→Prop
  | pocket (a : A) : Corresponds (.pocket a) (raw a)
  | branch {sl sr : Shell A} {l r : Tree n I Nat} (e : Link n I Nat) (live : e.height≠0)
      (left : Corresponds sl l) (right : Corresponds sr r) :
      Corresponds (.branch sl (width e.height) sr) (.join l e r)

theorem staged (pack : Tree n I Nat→A) (exact_ : ∀t,raw (pack t)=t) (t : Tree n I Nat) :
    Corresponds raw width (NativeGraftedClocks.map pack (NativeZeroGraft.split width t)) t := by
  have terminal (t : Tree n I Nat) : Corresponds raw width (.pocket (pack t)) t :=
    Eq.mp (congrArg (Corresponds raw width (.pocket (pack t))) (exact_ t)) (.pocket _)
  induction t with
  | leaf x => exact terminal (.leaf x)
  | join l e r il ir =>
    by_cases zero : e.height=0
    · rw [NativeZeroGraft.split,ite_eq_left zero]
      exact terminal (.join l e r)
    · rw [NativeZeroGraft.split,ite_eq_right zero]
      exact .branch e zero il ir

variable {raw width}
theorem contains {t : Tree n I Nat} {s : Shell A} (c : Corresponds raw width s t) (u : Site (plain s))
    {x : Fin n} (mem : x∈(raw (item s u)).leaves) : x∈t.leaves := by
  induction c with
  | pocket a => cases u;exact mem
  | branch e nz l r il ir =>
    cases u with
    | left u => exact List.mem_append_left _ (il u mem)
    | right u => exact List.mem_append_right _ (ir u mem)

def Blocked (width : Nat→ℝ) (t : Tree n I Nat) (x y : Fin n) (fee : ℝ) : Prop :=
  ∃e∈t.links,e.height≠0 ∧ fee<width e.height ∧ t.Cut (·≤e.height) x y ∧
    ¬t.Cut (·<e.height) x y ∧ [y,x].Sublist t.leaves

private theorem raiseLeft {l r : Tree n I Nat} {e : Link n I Nat}
    (ord : (Tree.join l e r).Ordered) (unique : (Tree.join l e r).leaves.Nodup)
    {x y : Fin n} (inside : x∈l.leaves) {fee : ℝ} (old : Blocked width l x y fee) :
    Blocked width (.join l e r) x y fee := by
  obtain ⟨f,mem,live,short,both,apart,reverse⟩ := old
  refine ⟨f,List.mem_cons_of_mem _ (List.mem_append_left _ mem),live,short,.inl both,?_,
    reverse.trans (List.sublist_append_left ..)⟩
  rintro (within|other|whole)
  · exact apart within
  · exact (List.nodup_append.mp unique).2.2 _ inside _ (r.cut_inside _ other).1 rfl
  · exact (Nat.not_lt_of_ge (ord.2.2 f (List.mem_append_left _ mem))) whole.1

private theorem raiseRight {l r : Tree n I Nat} {e : Link n I Nat}
    (ord : (Tree.join l e r).Ordered) (unique : (Tree.join l e r).leaves.Nodup)
    {x y : Fin n} (inside : x∈r.leaves) {fee : ℝ} (old : Blocked width r x y fee) :
    Blocked width (.join l e r) x y fee := by
  obtain ⟨f,mem,live,short,both,apart,reverse⟩ := old
  refine ⟨f,List.mem_cons_of_mem _ (List.mem_append_right _ mem),live,short,.inr (.inl both),?_,
    reverse.trans (List.sublist_append_right ..)⟩
  rintro (other|within|whole)
  · exact (List.nodup_append.mp unique).2.2 _ (l.cut_inside _ other).1 _ inside rfl
  · exact apart within
  · exact (Nat.not_lt_of_ge (ord.2.2 f (List.mem_append_right _ mem))) whole.1

theorem failed {t : Tree n I Nat} {s : Shell A} (c : Corresponds raw width s t)
    (ord : t.Ordered) (unique : t.leaves.Nodup) (u v : Site (plain s))
    {x y : Fin n} (first : x∈(raw (item s u)).leaves) (last : y∈(raw (item s v)).leaves)
    {fee : ℝ} (miss : ¬permits fee u v) : Blocked width t x y fee := by
  induction c with
  | pocket a => cases u;cases v;exact (miss trivial).elim
  | @branch sl sr l r e live lcert rcert il ir =>
    obtain ⟨ul,ur,apart⟩ := List.nodup_append.mp unique
    cases u with
    | left u =>
      cases v with
      | left v => exact raiseLeft ord unique (contains lcert u first) (il ord.1 ul u v first last miss)
      | right v => exact (miss trivial).elim
    | right u =>
      cases v with
      | right v => exact raiseRight ord unique (contains rcert u first) (ir ord.2.1 ur u v first last miss)
      | left v =>
        have atX := contains rcert u first
        have atY := contains lcert v last
        refine ⟨e,List.mem_cons_self,live,lt_of_not_ge miss,
          .inr (.inr ⟨le_rfl,List.mem_append_right _ atX,List.mem_append_left _ atY⟩),?_,?_⟩
        · rintro (left|right|join)
          · exact apart _ (l.cut_inside _ left).1 _ atX rfl
          · exact apart _ atY _ (r.cut_inside _ right).2 rfl
          · exact (Nat.lt_irrefl _) join.1
        · exact (List.singleton_sublist.mpr atY).append (List.singleton_sublist.mpr atX)

end UndirectedSSSP.NativeGraftObstructions
