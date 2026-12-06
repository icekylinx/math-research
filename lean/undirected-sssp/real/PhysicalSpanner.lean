import BallSpanner
import BandOracle

/-! Weighted routes for the edges retained after a failed request octave.
Every inserted handle is an original request. Quotient hops lift through
the permanent support and accumulate a bounded physical detour. -/
namespace UndirectedSSSP.PhysicalSpanner
open scoped NNReal
open OriginalSSSP (Edges)
open OriginalOutput (Graph Incident OriginalWalk)
open MatchingBatches (Trail joins)
open Finset
variable {n m : Nat}

def mask (es : Edges n m) (keep : Finset (Fin m)) : Graph (Fin n) ℝ≥0 (Fin m) :=
  fun i => if i∈keep then some (es.get i) else none

theorem kept (es : Edges n m) {s t : Finset (Fin m)} (st : s⊆t) {i x y w}
    (e : Incident (mask es s) i x w y) : Incident (mask es t) i x w y := by
  obtain ⟨edge,h,price,ends⟩ := e
  by_cases hi : i∈s
  · exact ⟨edge,by simpa [mask,hi,st hi] using h,price,ends⟩
  · simp [mask,hi] at h

noncomputable def shortPairs (es : Edges n m) (keep : Finset (Fin m)) (tau : ℝ≥0) :=
  ((List.finRange m).filter fun i => decide (i∈keep ∧ (es.get i).weight<tau)).map
    (fun i => ((es.get i).left,(es.get i).right))

noncomputable def group (es : Edges n m) (keep : Finset (Fin m)) (tau : ℝ≥0) :=
  ThresholdComponents.names (shortPairs es keep tau)

theorem intra (es : Edges n m) {core support : Finset (Fin m)} (retains : core⊆support) (tau : ℝ≥0)
    {x y : Fin n} (same : group es core tau x=group es core tau y) :
    ∃ z, OriginalWalk (mask es support) x y z ∧ z≤n*tau := by
  let q := group es core tau
  have map {a b : Fin n} (e : ThresholdComponents.arc (shortPairs es core tau) a b) :
      BandContraction.small (mask es support) q tau a b := by
    refine ⟨ThresholdComponents.edge_names e,?_⟩
    rcases e with h | h
    all_goals obtain ⟨i,inside,eq⟩ := List.mem_map.mp h
    all_goals have t : i∈core ∧ (es.get i).weight<tau := of_decide_eq_true (List.mem_filter.mp inside).2
    all_goals refine ⟨i,(es.get i).weight,⟨es.get i,if_pos (retains t.1),rfl,?_⟩,t.2.le⟩
    · exact .inl (Prod.mk.inj eq)
    · exact .inr (Prod.mk.inj eq)
  have route := (ThresholdComponents.equal_path (shortPairs es core tau) _ _ same).mono map
  obtain ⟨z,walk,cheap⟩ := BandContraction.fiber_price route
  have card : (BandContraction.fiber q (q x)).card≤n := by
    simpa using (Finset.card_le_univ (BandContraction.fiber q (q x)))
  exact ⟨z,walk,cheap.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr card) zero_le)⟩

def left (es : Edges n m) (q : Fin n → Fin n) (i : Fin m) := q (es.get i).left
def right (es : Edges n m) (q : Fin n → Fin n) (i : Fin m) := q (es.get i).right

theorem lift (es : Edges n m) (q : Fin n → Fin n) (support selected : Finset (Fin m))
    {arm price : ℝ≥0} (cheap : ∀ i∈selected, (es.get i).weight≤price) (keep : selected⊆support)
    (cluster : ∀ x y, q x=q y → ∃ z, OriginalWalk (mask es support) x y z ∧ z≤arm)
    {a b : Fin n} {k : Nat} (p : Trail (left es q) (right es q) (·∈selected) a b k) :
    ∀ x y, q x=a → q y=b → ∃ z, OriginalWalk (mask es support) x y z ∧ z≤k*(arm+price)+arm := by
  induction p with
  | nil => intro x y hx hy; simpa using cluster x y (hx.trans hy.symm)
  | @snoc b c k path e chosen ends ih =>
    intro x y hx hy
    have step : ∃ h t, q h=b ∧ q t=c ∧ Incident (mask es support) e h (es.get e).weight t := by
      obtain ⟨l,r⟩ | ⟨l,r⟩ := ends
      · exact ⟨_,_,l,r,_,if_pos (keep chosen),rfl,.inl ⟨rfl,rfl⟩⟩
      · exact ⟨_,_,r,l,_,if_pos (keep chosen),rfl,.inr ⟨rfl,rfl⟩⟩
    obtain ⟨h,t,hh,ht,edge⟩ := step
    obtain ⟨z,first,b1⟩ := ih x h hx hh
    obtain ⟨w,last,b2⟩ := cluster t y (ht.trans hy.symm)
    refine ⟨z+(es.get e).weight+w,(OriginalOutput.Walk.snoc first edge trivial).append last,?_⟩
    have b3 := add_le_add (add_le_add b1 (cheap e chosen)) b2
    simpa only [Nat.cast_add_one,add_mul,one_mul,add_assoc] using b3

noncomputable def selected (es : Edges n m) (core failed : Finset (Fin m)) (tau : ℝ≥0) (images : Finset (Fin n)) :=
  let q := group es core tau
  BallSpanner.build failed (left es q) (right es q) images

theorem octave (es : Edges n m) (core failed : Finset (Fin m)) (images : Finset (Fin n)) {tau a : ℝ≥0}
    (small : n*tau≤a) (cheap : ∀i∈failed,(es.get i).weight≤2*a) :
    let q := group es core tau
    let keep := selected es core failed tau images
    keep⊆failed ∧ keep.card≤2*images.card ∧ ∀ e∈MatchingBatches.inside failed (left es q) (right es q) images,
      ∃ z, OriginalWalk (mask es (core∪keep)) (es.get e).left (es.get e).right z ∧
        z≤(6*(images.card.log2+1)+1:Nat)*a := by
  let q := group es core tau
  let keep := selected es core failed tau images
  obtain ⟨real,sparse,route⟩ := BallSpanner.build_spec failed (left es q) (right es q) images
  refine ⟨real,sparse,?_⟩
  intro e he
  obtain ⟨k,hk,path⟩ := route e he
  have cluster (x y : Fin n) (same : q x=q y) :
      ∃ z, OriginalWalk (mask es (core∪keep)) x y z ∧ z≤a := by
    obtain ⟨z,p,low⟩ := intra es (core := core) (support := core∪keep) subset_union_left tau same
    exact ⟨z,p,low.trans small⟩
  obtain ⟨z,p,b⟩ := lift es q (core∪keep) keep (fun i h => cheap i (real h))
    subset_union_right cluster path (es.get e).left (es.get e).right rfl rfl
  refine ⟨z,p,b.trans ?_⟩
  calc
    (k:ℝ≥0)*(a+2*a)+a ≤ ((2*(images.card.log2+1):Nat):ℝ≥0)*(a+2*a)+a :=
      add_le_add (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) zero_le) le_rfl
    _ = _ := by push_cast;ring

end UndirectedSSSP.PhysicalSpanner
