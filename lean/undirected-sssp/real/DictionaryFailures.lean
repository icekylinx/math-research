import MatchingBatches
import PathBound

/-! Bounding the number of failed requests requiring octave location in the
deterministic distance dictionary. The proof uses actual earlier physical routes. -/
namespace UndirectedSSSP.DictionaryFailures
open UndirectedSSSP.MatchingBatches (Trail joins charge degreeBound inside dense_prior_route)
open UndirectedSSSP.PathBound (Weighted)

variable {V E H : Type*} [DecidableEq V] [DecidableEq E]

theorem append_walk {g : H → ℝ → H → Prop} {x y z : H} {p q : ℝ}
    (a : Weighted g x y p) (b : Weighted g y z q) : Weighted g x z (p+q) := by
  induction a with
  | nil => simpa using b
  | cons e _ ih => simpa only [add_assoc] using Weighted.cons e (ih b)

omit [DecidableEq V] [DecidableEq E] in
theorem lift_trail {l r : E → V} {ok : E → Prop} {g : H → ℝ → H → Prop} (atSite : V → H)
    {b : ℝ}
    (step : ∀ e, ok e → ∀ u v, joins l r e u v →
      ∃ c, Weighted g (atSite u) (atSite v) c ∧ c ≤ b)
    {u v : V} {k : Nat} (path : Trail l r ok u v k) :
    ∃ c, Weighted g (atSite u) (atSite v) c ∧ c ≤ k*b := by
  induction path with
  | nil => exact ⟨0,.nil _,by simp⟩
  | snoc _ e he edge ih =>
    obtain ⟨c,first,hc⟩ := ih
    obtain ⟨p,next,hp⟩ := step e he _ _ edge
    refine ⟨c+p,append_walk first next,?_⟩
    simp only [Nat.cast_add_one,add_mul,one_mul]
    linarith

/-- Every failure in a fixed band-octave is charged to a clone and binary
level. The cutoff and approximation hypotheses are stated at the particular
batch in which the input request is tested. -/
theorem failure_bound (es : Finset E) (l r : E → V) (vertices : Finset V) (batch : E → Nat)
    {d : Nat} (hd : 0 < d) (deg : degreeBound es l r d)
    (matching : ∀ i, degreeBound (es.filter (fun e => batch e=i)) l r 1)
    (graph : E → H → ℝ → H → Prop) (atSite : V → H)
    (price estimate : E → ℝ) (B A P : ℝ) (pos : 0 ≤ A)
    (pricePos : ∀ e ∈ es, 0 ≤ B*price e)
    (previous : ∀ e ∈ es, ∀ f ∈ es, batch f < batch e → ∀ u v, joins l r f u v →
      ∃ c, Weighted (graph e) (atSite u) (atSite v) c ∧ c ≤ B*price e)
    (estimateBound : ∀ e ∈ es, ∀ c,
      Weighted (graph e) (atSite (l e)) (atSite (r e)) c → estimate e ≤ A*c)
    (failed : ∀ e ∈ es, P*price e < estimate e)
    (cutoff : ∀ e ∈ es, A*((2*(d*(vertices.card.log2+1)) : Nat)*(B*price e)) ≤ P*price e) :
    (inside es l r vertices).card ≤ charge vertices.card := by
  by_contra! dense
  obtain ⟨e,he,k,small,path⟩ := dense_prior_route es l r vertices batch hd deg matching dense
  have perStep := fun f (hf : f ∈ es ∧ batch f < batch e) =>
    previous e he f hf.1 hf.2
  obtain ⟨cost,realRoute,bound⟩ := lift_trail atSite perStep path
  have upper := estimateBound e he cost realRoute
  have small' : (k:ℝ) ≤ (2*(d*(vertices.card.log2+1)) : Nat) := Nat.cast_le.mpr small
  have product := mul_le_mul_of_nonneg_right small' (pricePos e he)
  have contradiction := upper.trans ((mul_le_mul_of_nonneg_left (bound.trans product) pos).trans (cutoff e he))
  exact (not_lt_of_ge contradiction) (failed e he)

end UndirectedSSSP.DictionaryFailures
