import NativeScaleClocks

/-! A normalized clock can use a planning edge only if its physical
first divergent node was already expensive enough before rounding.
An equal raw height on a parent-child edge retains exactly the same
unit and creates no boundary inside the former equal-height group. -/

noncomputable section
set_option maxHeartbeats 1300000
namespace UndirectedSSSP.NativeScaleDivergence
open NativeMergeHierarchy (Tree Link)
open NativeScaleRoots (Metric Header Node Level Good select prepare assign)
open NativeScaleMass (Safe)
open NativeScaleClocks (clocks)
variable {n : Nat} {I W : Type*}

/-- The first binary ancestor separating two selected physical leaves.
The witness retains its original numbered connection. -/
inductive Diverges (x y : Fin n) : Tree n I W → Link n I W → Prop where
  | left {l r e at_} : Diverges x y l at_ → Diverges x y (.join l e r) at_
  | right {l r e at_} : Diverges x y r at_ → Diverges x y (.join l e r) at_
  | across {l r e} : x∈l.leaves → y∈r.leaves → Diverges x y (.join l e r) e
  | back {l r e} : x∈r.leaves → y∈l.leaves → Diverges x y (.join l e r) e

theorem exists_divergence (t : Tree n I W) {x y : Fin n} (hx : x∈t.leaves) (hy : y∈t.leaves) (diff : x≠y) :
    ∃e,Diverges x y t e := by
  induction t with
  | leaf z =>
    have left := List.mem_singleton.mp hx
    have right := List.mem_singleton.mp hy
    exact (diff (left.trans right.symm)).elim
  | join l e r il ir =>
    rcases List.mem_append.mp hx with left|right <;> rcases List.mem_append.mp hy with a|b
    · obtain ⟨f,atF⟩ := il left a
      exact ⟨f,.left atF⟩
    · exact ⟨e,.across left b⟩
    · exact ⟨e,.back right a⟩
    · obtain ⟨f,atF⟩ := ir right b
      exact ⟨f,.right atF⟩

theorem Diverges.member {x y : Fin n} {t : Tree n I W} {e : Link n I W} (h : Diverges x y t e) : e∈t.links := by
  induction h with
  | left _ ih => exact List.mem_cons_of_mem _ (List.mem_append_left _ ih)
  | right _ ih => exact List.mem_cons_of_mem _ (List.mem_append_right _ ih)
  | across | back => exact List.mem_cons_self

theorem Diverges.cut {x y : Fin n} {t : Tree n I W} {e : Link n I W} (h : Diverges x y t e) (allow : W→Prop) (yes : allow e.height) :
    t.Cut allow x y := by
  induction h with
  | left _ ih => exact .inl (ih yes)
  | right _ ih => exact .inr (.inl (ih yes))
  | across left right => exact .inr (.inr ⟨yes,List.mem_append_left _ left,List.mem_append_right _ right⟩)
  | back right left => exact .inr (.inr ⟨yes,List.mem_append_right _ right,List.mem_append_left _ left⟩)

inductive Aligned : Tree n I Metric → Tree n I ℝ → Prop where
  | leaf (x : Fin n) : Aligned (.leaf x) (.leaf x)
  | join {l r L R} (e : Link n I Metric) (unit : ℝ) :
      unit≤e.height.height → e.height.height<2*unit →
      Aligned l L → Aligned r R →
      Aligned (.join l e r) (.join L ⟨e.tail,e.head,e.id,unit⟩ R)

theorem Aligned.leaves {t : Tree n I Metric} {u : Tree n I ℝ} (h : Aligned t u) : u.leaves=t.leaves := by
  induction h with
  | leaf => rfl
  | join _ _ _ _ _ _ il ir => simp [Tree.leaves,il,ir]

theorem Aligned.pull {t : Tree n I Metric} {u : Tree n I ℝ} (rel : Aligned t u) {x y : Fin n} {e}
    (atE : Diverges x y u e) :
    ∃ f,Diverges x y t f ∧ e.id=f.id ∧ e.height≤f.height.height ∧ f.height.height<2*e.height := by
  induction rel generalizing e with
  | leaf => cases atE
  | join f unit lo hi L R il ir =>
    cases atE with
    | left was =>
      obtain ⟨a,h,id,lower,upper⟩ := il was
      exact ⟨a,.left h,id,lower,upper⟩
    | right was =>
      obtain ⟨a,h,id,lower,upper⟩ := ir was
      exact ⟨a,.right h,id,lower,upper⟩
    | across left right =>
      exact ⟨f,.across (L.leaves ▸ left) (R.leaves ▸ right),rfl,lo,hi⟩
    | back right left =>
      exact ⟨f,.back (R.leaves ▸ right) (L.leaves ▸ left),rfl,lo,hi⟩

theorem node_selected (d : Node) (parent : Option Header) : (select d parent).node=d := by
  cases parent with
  | none => rfl
  | some p => by_cases fit : p.height≤4*d.span <;> simp [select,fit,NativeScaleRoots.fresh]

theorem calibrated (C : Nat) (positive : 0<C) (t : Tree n I Metric) (p : Option Header)
    (safe : Safe C p (assign p (prepare C positive t))) :
    Aligned t (clocks (assign p (prepare C positive t))) := by
  induction t generalizing p with
  | leaf x => exact .leaf _
  | join l e r il ir =>
    let d := NativeScaleRoots.compute C positive e.height (prepare C positive l) (prepare C positive r)
    let level := select d p
    obtain ⟨good,height,_,_,_,left,right⟩ := safe
    have original : level.now.height=e.height.height := by
      change level.now.height=level.node.metric.height at height
      rw [show level.node=d from node_selected d p] at height
      exact height
    apply Aligned.join e level.now.tape.unit
    · exact good.lower.trans_eq original
    · rw [←original,two_mul];exact good.upper
    · exact il (some level.now) left
    · exact ir (some level.now) right

theorem raw (C : Nat) (positive : 0<C) (t : Tree n I Metric) (ordered : NativeScaleMass.Ordered t) :
    Aligned t (clocks (NativeScaleMass.native C positive t)) :=
  calibrated C positive t none (NativeScaleMass.safe C positive t ordered)

theorem equal_unit (d : Node) (p : Header) (good : Good p) (same : p.height=d.metric.height) :
    (select d (some p)).now.tape.unit=p.tape.unit := by
  have large : p.height≤4*d.span := by linarith [d.reserve,d.metric.positive]
  have inside : p.tape.unit≤d.metric.height := good.lower.trans_eq same
  simp only [select,ite_eq_left large]
  change (NativeScaleTape.descend d.metric.height p.tape.unit p.tape.smaller).level.unit=_
  cases tail : p.tape.smaller <;> simp [NativeScaleTape.descend,inside]

theorem boundary {t : Tree n I Metric} {u : Tree n I ℝ} (aligned : Aligned t u) (unit fee : ℝ) (x y : Fin n)
    (inside : x∈u.leaves) (target : y∈u.leaves) (different : x≠y)
    (apart : ¬u.Cut (·<unit) x y) (cheap : fee<unit) :
    ∃ e,Diverges x y t e ∧ fee<e.height.height := by
  obtain ⟨z,atZ⟩ := exists_divergence u inside target different
  obtain ⟨e,source,_,lo,_⟩ := aligned.pull atZ
  have eligible : unit≤z.height := le_of_not_gt (fun low => apart (atZ.cut (·<unit) low))
  exact ⟨e,source,(cheap.trans_le eligible).trans_le lo⟩

end UndirectedSSSP.NativeScaleDivergence
