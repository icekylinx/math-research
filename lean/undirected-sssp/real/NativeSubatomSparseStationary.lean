import NativeSubatomSparseBranches
import NativeSubatomSparseSeparation

/-! Within an equal-height band of a real opening bridge, a strict
integer child has one true cut name. Descend through tied nodes.
At the first smaller root, its entire physical subtree is strictly
cheap by the local replay fence, including its original input prices. -/
noncomputable section
namespace UndirectedSSSP.NativeSubatomSparseStationary
open scoped NNReal
open OriginalSSSP (Edges)
open TruncatedPrim (Connected)
open NativeMergeHierarchy (Tree)
open NativeSubatomOrdinalBands (stamp)
open NativeSubatomSparseDivergence (combined)
open NativeSubatomSparseBranches (Facts)
open NativeSubatomPhysicalForest (Branch Row Slot)
open NativeSubatomStrictReplay (cut)
open NativeSubatomMergeEdges (real)
open NativeScaleDivergence (Diverges)
variable {n m : Nat} (es : Edges n m) (conn : Connected (OriginalLocal.tagged es)) (s : Fin n) (j : Nat)
set_option quotPrecheck false
local notation "E" => NativeSubatomPhysicalForest.rows es conn s j
local notation "H" => NativeSubatomPricedForest.fee es conn s j
local notation "P" => NativeSubatomSparseInput.price es conn s j
local notation "K" => NativeSubatomZeroNames.cell es conn s j
local notation "L" => NativeSubatomPositiveProjection.length es conn s j
local notation "stage" => combined K P L
local notation "T" => Branch es conn s j
local notation "R" => Row es conn s j
local notation "S" => Slot es conn s j
local notation "src" => NativeSubatomSparseInput.place es conn s j
local notation "label" => NativeSubatomCutOrder.name es conn s j

theorem plateau (A B : T) (q : R) (top : (Tree.join A q B).Joined) (seq : (Tree.join A q B).Ordered)
    (input : (Tree.join A q B).links⊆E) (k : S) (same : P k=H q) (pos : 0<H q)
    (u : T) (f : Facts es conn s j (some k) u) (sub : u.links⊆(Tree.join A q B).links) (bound : ∀e∈u.links,H e≤H q)
    (x y : Fin (4*n)) (inside : real x∈u.leaves) (target : real y∈u.leaves)
    (cut_ : (stage (some k) u).Cut (·<k) (src x) (src y)) : label (cut (H q)) x=label (cut (H q)) y := by
  induction u with
  | leaf a =>
    have eq := (List.mem_singleton.mp inside).trans (List.mem_singleton.mp target).symm
    exact congrArg (label (cut (H q))) (Fin.ext (congrArg (fun v : Fin (4*n+n) => v.val) eq))
  | join l e r il ir =>
    by_cases equal : H e=H q
    · have positive : 0<H e := equal ▸ pos
      have stampEq : stamp P (some k) e.id=k := ite_eq_left (same.trans equal.symm)
      have ch := NativeSubatomSparseBranches.inheritFacts es conn s j _ l r e f positive
      rw [stampEq] at ch
      have left := NativeSubatomSparseBranches.original es conn s j _ l r e f positive _ inside
      have right := NativeSubatomSparseBranches.original es conn s j _ l r e f positive _ target
      rw [stampEq] at left right
      rw [NativeSubatomSparseBranches.children es conn s j _ l r e positive,stampEq] at cut_
      rcases cut_ with c|c|⟨impossible,_,_⟩
      · have roots := Tree.cut_inside _ _ c
        have emb : l.links⊆(Tree.join l e r).links := fun _ mem => List.mem_cons_of_mem _ (List.mem_append_left _ mem)
        exact il ch.1 (fun _ hx => sub (emb hx)) (fun a mem => bound a (emb mem)) (left.1.mp roots.1) (right.1.mp roots.2) c
      · have roots := Tree.cut_inside _ _ c
        have emb : r.links⊆(Tree.join l e r).links := fun _ mem => List.mem_cons_of_mem _ (List.mem_append_right _ mem)
        exact ir ch.2 (fun _ hx => sub (emb hx)) (fun a mem => bound a (emb mem)) (left.2.mp roots.1) (right.2.mp roots.2) c
      · exact (lt_irrefl _ impossible).elim
    · have low := lt_of_le_of_ne (bound e List.mem_cons_self) equal
      apply NativeSubatomStrictChildren.internal es conn s j A B q top seq input _ f.joined sub _ x y inside target
      intro a mem
      rcases List.mem_cons.mp mem with rfl|child
      · exact low
      · exact (NativeSubatomSparseBranches.prior es conn s j _ l r e f a child).trans_lt low

theorem localCut (p : Option S) (u : T) (f : Facts es conn s j p u) (x y w : Fin (4*n))
    (lx : real x∈u.leaves) (lw : real w∈u.leaves) (e) (d : Diverges (src x) (src y) (stage p u) e)
    (c : (stage p u).Cut (·<e.height) (src x) (src w)) :
    label (cut (P e.height)) x=label (cut (P e.height)) w := by
  induction u generalizing p e with
  | leaf a => cases d
  | join l a r il ir =>
    by_cases positive : 0<H a
    · have parts := NativeSubatomSparseBranches.inheritFacts es conn s j p l r a f positive
      have xpart := NativeSubatomSparseBranches.original es conn s j p l r a f positive _ lx
      have wpart := NativeSubatomSparseBranches.original es conn s j p l r a f positive _ lw
      have sorted := f.ranked
      rw [NativeSubatomSparseBranches.children es conn s j p l r a positive] at d c sorted
      let k := stamp P p a.id
      have lo := NativeSubatomOrdinalBands.price_at P p a.id
      have nontrivial (k' : S) (eq : k'=k) (cx : (stage (some k) l).Cut (·<k) (src x) (src w) ∨ (stage (some k) r).Cut (·<k) (src x) (src w)) :
          label (cut (P k')) x=label (cut (P k')) w := by
        rw [eq,show P k=H a from lo]
        rcases cx with c|c
        · have ends := Tree.cut_inside _ _ c
          have below := fun v (mem : v∈l.links) => NativeSubatomSparseBranches.prior es conn s j _ l r a f v (List.mem_append_left _ mem)
          exact plateau es conn s j l r a f.joined f.ordinal f.input k lo positive l parts.1
            (fun _ h => List.mem_cons_of_mem _ (List.mem_append_left _ h)) below x w (xpart.1.mp ends.1) (wpart.1.mp ends.2) c
        · have ends := Tree.cut_inside _ _ c
          have below := fun v (mem : v∈r.links) => NativeSubatomSparseBranches.prior es conn s j _ l r a f v (List.mem_append_right _ mem)
          exact plateau es conn s j l r a f.joined f.ordinal f.input k lo positive r parts.2
            (fun _ h => List.mem_cons_of_mem _ (List.mem_append_right _ h)) below x w (xpart.2.mp ends.1) (wpart.2.mp ends.2) c
      have distinct := f.unique
      rw [NativeSubatomSparseBranches.children es conn s j p l r a positive] at distinct
      have apart := (List.nodup_append.mp distinct).2.2
      cases d with
      | left was =>
        have owns := (NativeSubatomMeetingCuts.ends was).1
        rcases c with inside|out|⟨above,_,_⟩
        · exact il _ parts.1 (xpart.1.mp owns) (wpart.1.mp (Tree.cut_inside _ _ inside).2) _ was inside
        · exact (apart _ owns _ (Tree.cut_inside _ _ out).1 rfl).elim
        · exact ((sorted.2.2 _ (List.mem_append_left _ was.member)).not_gt above).elim
      | right was =>
        have owns := (NativeSubatomMeetingCuts.ends was).1
        rcases c with out|inside|⟨above,_,_⟩
        · exact (apart _ (Tree.cut_inside _ _ out).1 _ owns rfl).elim
        · exact ir _ parts.2 (xpart.2.mp owns) (wpart.2.mp (Tree.cut_inside _ _ inside).2) _ was inside
        · exact ((sorted.2.2 _ (List.mem_append_right _ was.member)).not_gt above).elim
      | across _ _ | back _ _ =>
        apply nontrivial _ rfl
        rcases c with v|v|⟨no,_,_⟩
        · exact .inl v
        · exact .inr v
        · exact (lt_irrefl _ no).elim
    · change ¬0<P a.id at positive
      unfold combined at d
      rw [NativeSubatomPositiveProjection.metric,dite_eq_right positive] at d
      cases d

end UndirectedSSSP.NativeSubatomSparseStationary
