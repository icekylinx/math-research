import NativeSubatomSparseSeparation

/-! For any numerical threshold, a directed cycle of cheaper planning
rows and traversals inside cheaper rounded subtrees fits in one
strict rounded subtree. At the highest raw bridge containing the
cycle, the true key is nondecreasing and therefore constant. The true
cut separates its two children, so the cycle must descend into one
of them. This argument also applies to thresholds introduced by
normalization between consecutive local grid prices. -/
noncomputable section
namespace UndirectedSSSP.NativeSubatomThresholdCycles
open scoped NNReal
open OriginalSSSP (Edges)
open TruncatedPrim (Connected)
open NativeMergeHierarchy (Tree Link)
open NativeSubatomIsolatedReplay (priced)
open NativeSubatomStrictReplay (cut)
open NativeScaleDivergence (Diverges)
open NativeSubatomPhysicalForest (Branch Row)
open NativeSubatomMergeEdges (real)
variable {n m : Nat} (es : Edges n m) (conn : Connected (OriginalLocal.tagged es)) (s : Fin n) (j : Nat)
set_option quotPrecheck false
local notation "E" => NativeSubatomPhysicalForest.rows es conn s j
local notation "roots" => NativeSubatomPhysicalForest.forest es conn s j
local notation "H" => NativeSubatomPricedForest.fee es conn s j
local notation "T" => Branch es conn s j
local notation "R" => Row es conn s j
local notation "label" => NativeSubatomCutOrder.name es conn s j
local notation "key" => NativeSubatomCutOrder.key es conn s j

theorem leaves (t : T) : (priced H t).leaves=t.leaves := by
  induction t with
  | leaf => rfl
  | join l e r il ir => simp only [priced,Tree.leaves,il,ir]

structure Node (t : T) : Prop where
  joined : t.Joined
  order : t.Ordered
  monotone : (priced H t).Ordered
  input : t.links⊆E
  distinct : t.leaves.Nodup
  separates : ∀x y e,Diverges (real x) (real y) t e → label (cut (H e)) x≠label (cut (H e)) y

theorem root (t : T) (mem : t∈roots) : Node es conn s j t := by
  have prep := mem
  change t∈NativeMergeHierarchy.forest (NativeMergeCost.build _).1 at prep
  rw [NativeMergeCost.exact] at prep
  have seq := NativeSubatomPhysicalForest.ordered es conn s j
  have unique := (NativeSubatomPhysicalForest.partition es conn s j).nodup_iff.mpr (List.nodup_finRange _)
  exact ⟨NativeSubatomPhysicalForest.joined es conn s j t mem,NativeMergeHierarchy.forest_ordered _ seq prep,
    NativeSubatomPricedForest.ordered es conn s j t mem,fun _ found => NativeMergeHierarchy.forest_link seq prep found,
    (List.nodup_flatMap.mp unique).1 t mem,fun x y e d eq => (lt_irrefl _) (NativeSubatomSparseSeparation.physical es conn s j (H e) t mem x y d eq)⟩

theorem children (l r : T) (q : R) (f : Node es conn s j (.join l q r)) : Node es conn s j l ∧ Node es conn s j r := by
  obtain ⟨left,right,_⟩ := List.nodup_append.mp f.distinct
  exact ⟨⟨f.joined.2.2.1,f.order.1,f.monotone.1,fun _ h => f.input (List.mem_cons_of_mem _ (List.mem_append_left _ h)),left,
    fun x y e d => f.separates x y e (.left d)⟩,
    ⟨f.joined.2.2.2,f.order.2.1,f.monotone.2.1,fun _ h => f.input (List.mem_cons_of_mem _ (List.mem_append_right _ h)),right,
    fun x y e d => f.separates x y e (.right d)⟩⟩

def Near (t : T) (u : ℝ≥0) (x y : Fin (4*n)) := (priced H t).Cut (·<u) (real x) (real y)

theorem internal (l r : T) (q : R) (good : Node es conn s j (.join l q r)) (t : T) (sub : t.links⊆(Tree.join l q r).links) (f : Node es conn s j t)
    (u : ℝ≥0) (small : u≤H q) (x y : Fin (4*n)) (w : Near es conn s j t u x y) : label (cut (H q)) x=label (cut (H q)) y := by
  induction t with
  | leaf a =>
    have eq := w.1.trans w.2.symm
    exact congrArg (label (cut (H q))) (Fin.ext (congrArg (fun a : Fin (4*n+n) => a.val) eq))
  | join a e b ia ib =>
    obtain ⟨ca,cb⟩ := children es conn s j a b e f
    rcases w with xw|xw|⟨low,left,right⟩
    · exact ia (fun _ mem => sub (List.mem_cons_of_mem _ (List.mem_append_left _ mem))) ca xw
    · exact ib (fun _ mem => sub (List.mem_cons_of_mem _ (List.mem_append_right _ mem))) cb xw
    · simp only [leaves] at left right
      apply NativeSubatomStrictChildren.internal es conn s j l r q good.joined good.order good.input _ f.joined sub _ x y left right
      intro z mem
      rcases List.mem_cons.mp mem with rfl|below
      · exact low.trans_le small
      · have ord : H z≤H e := by
          apply f.monotone.2.2 ⟨z.tail,z.head,z.id,H z⟩
          rw [NativeSubatomIsolatedReplay.links,NativeSubatomIsolatedReplay.links,←List.map_append]
          exact List.mem_map.mpr ⟨z,below,rfl⟩
        exact ord.trans_lt (low.trans_le small)

def Hop (t : T) (u : ℝ≥0) (x y : Fin (4*n)) :=
  Near es conn s j t u x y ∨ ∃e∈NativeSubatomProgram.rows es conn s j,NativeWideBlocks.price es e<u ∧
    NativeWideBlocks.index e.tail=x ∧ NativeWideBlocks.index e.head=y

theorem fixed (l r : T) (q : R) (f : Node es conn s j (.join l q r)) (u : ℝ≥0) (low : u≤H q)
    (x y : Fin (4*n)) (step : Hop es conn s j (.join l q r) u x y) :
    key (cut (H q)) x≤key (cut (H q)) y ∧
      (key (cut (H q)) x=key (cut (H q)) y → label (cut (H q)) x=label (cut (H q)) y) := by
  rcases step with near|⟨e,mem,cheap,rfl,rfl⟩
  · have eq := internal es conn s j l r q f _ (fun _ m => m) f u low x y near
    exact ⟨(NativeSubatomCutClasses.identified es conn s j _ (NativeSubatomStrictReplay.down _) (NativeSubatomStrictReplay.finite _) eq).le,fun _ => eq⟩
  · exact NativeSubatomCutOrder.row es conn s j _ (NativeSubatomStrictReplay.down _) (NativeSubatomStrictReplay.finite _) e mem (decide_eq_true (WithTop.coe_lt_coe.mpr (cheap.trans_le low)))

theorem visit {A : Type*} (walk : Nat→A) (N : Nat) (closed : walk N=walk 0) {B : Type*}
    (rank : A→Nat) (name : A→B) (walks : ∀i<N,rank (walk i)≤rank (walk (i+1)) ∧ (rank (walk i)=rank (walk (i+1)) → name (walk i)=name (walk (i+1)))) :
    ∀i≤N,name (walk i)=name (walk 0) := by
  have order (i j : Nat) (ij : i≤j) (stop : j≤N) : rank (walk i)≤rank (walk j) := by
    induction j,ij using Nat.le_induction with
    | base => exact le_rfl
    | succ j _ ih => exact (ih (by omega)).trans (walks j (by omega)).1
  intro i hi
  induction i with
  | zero => rfl
  | succ i ih =>
    have le := order (i+1) N hi le_rfl
    rw [closed] at le
    have same := le_antisymm (walks i (by omega)).1 (le.trans (order 0 i (by omega) (by omega)))
    exact ((walks i (by omega)).2 same).symm.trans (ih (by omega))

theorem loop (t : T) (f : Node es conn s j t) (u : ℝ≥0) (walk : Nat→Fin (4*n)) (N : Nat) (closed : walk N=walk 0)
    (inside : ∀i≤N,real (walk i)∈t.leaves) (steps : ∀i<N,Hop es conn s j t u (walk i) (walk (i+1))) :
    ∀i≤N,Near es conn s j t u (walk 0) (walk i) := by
  induction t with
  | leaf a => exact fun i hi => ⟨List.mem_singleton.mp (inside 0 (by omega)),List.mem_singleton.mp (inside i hi)⟩
  | join l q r il ir =>
    by_cases low : H q<u
    · intro i hi
      refine .inr (.inr ⟨low,?_,?_⟩) <;> simp only [leaves]
      · exact inside 0 (by omega)
      · exact inside i hi
    · have bound := not_lt.mp low
      have names := visit walk N closed (key (cut (H q))) (label (cut (H q)))
        (fun i hi => fixed es conn s j l r q f u bound _ _ (steps i hi))
      have apart := (List.nodup_append.mp f.distinct).2.2
      obtain ⟨lf,rf⟩ := children es conn s j l r q f
      rcases List.mem_append.mp (inside 0 (by omega)) with a|a
      · have all (i : Nat) (hi : i≤N) : real (walk i)∈l.leaves := (List.mem_append.mp (inside i hi)).resolve_right
          (fun not_ => f.separates _ _ q (.across a not_) (names i hi).symm)
        have part (i : Nat) (hi : i<N) : Hop es conn s j l u (walk i) (walk (i+1)) := by
          rcases steps i hi with near|row
          · rcases near with yes|no|⟨bad,_,_⟩
            · exact .inl yes
            · have no_ := (Tree.cut_inside _ _ no).1
              rw [leaves] at no_
              exact (apart _ (all i hi.le) _ no_ rfl).elim
            · exact (low bad).elim
          · exact .inr row
        exact fun i hi => .inl (il lf all part i hi)
      · have all (i : Nat) (hi : i≤N) : real (walk i)∈r.leaves := (List.mem_append.mp (inside i hi)).resolve_left
          (fun not_ => f.separates _ _ q (.back a not_) (names i hi).symm)
        have part (i : Nat) (hi : i<N) : Hop es conn s j r u (walk i) (walk (i+1)) := by
          rcases steps i hi with near|row
          · rcases near with no|yes|⟨bad,_,_⟩
            · have no_ := (Tree.cut_inside _ _ no).1
              rw [leaves] at no_
              exact (apart _ no_ _ (all i hi.le) rfl).elim
            · exact .inl yes
            · exact (low bad).elim
          · exact .inr row
        exact fun i hi => .inr (.inl (ir rf all part i hi))

end UndirectedSSSP.NativeSubatomThresholdCycles
