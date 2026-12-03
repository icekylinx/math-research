import FailureSchedule

/-! Sparse localization of failed dictionary requests. An earlier clone
trail is lifted between the actual endpoints of the later original request,
including both connections inside its permanent contracted components. -/
namespace UndirectedSSSP.FailureDensity
open scoped NNReal
open Finset
open OriginalOutput (OriginalWalk)
open DictionaryRun (Input)
open FailureSchedule (stratum left right time atSite vertices snapshot)
open CoarseDictionary (degree width cutoffExponent)
variable {n m : Nat}
noncomputable section

theorem lifted (G : Input n m) {key : DictionaryRun.Key G} {e : Fin m}
    (bad : e∈stratum G key) {u v : FailureSchedule.Clone G} {k : Nat}
    (trail : MatchingBatches.Trail (left G) (right G) (fun f => f∈stratum G key ∧ time G f<time G e) u v k) :
    let q := DictionaryRun.coords G key
    let ids := (snapshot G (time G e)).ids
    let W := (G.edges.get e).weight
    ∀ x y, q x=atSite G u → q y=atSite G v →
      ∃ cost, OriginalWalk (PhysicalSpanner.mask G.edges ids.toFinset) x y cost ∧
        cost≤k*(2*DictionaryRun.detour G*W+W)+W := by
  let W := (G.edges.get e).weight
  let D := DictionaryRun.detour G
  let q := DictionaryRun.coords G key
  let ids := (snapshot G (time G e)).ids
  let graph := PhysicalSpanner.mask G.edges ids.toFinset
  have band : DictionaryRun.bandId G e=key.1 := congrArg Prod.fst (mem_filter.mp bad).2.2
  have B : DictionaryRun.profile G key.1 = DictionaryRun.classBand G e := by unfold DictionaryRun.classBand;rw [band]
  have cluster (x y : Fin n) (same : q x=q y) :
      ∃ w, OriginalWalk graph x y w ∧ w≤W := by
    obtain ⟨w,p,cap⟩ := PhysicalSpanner.intra G.edges (FailureSchedule.keeps G (time G e)) _ same
    have mass : n*(DictionaryRun.profile G key.1).threshold≤W := by rw [B];exact (DictionaryRun.geom G e).mass.trans (DictionaryRun.floor_le G e)
    exact ⟨w,p,cap.trans mass⟩
  change ∀ x y, q x=atSite G u → q y=atSite G v → ∃ cost, OriginalWalk graph x y cost ∧ cost≤k*(2*D*W+W)+W
  induction trail with
  | nil => intro x y hx hy;simpa using cluster x y (hx.trans hy.symm)
  | @snoc a b k path f prior joins ih =>
    intro x y hx hy
    obtain ⟨w,orig,bound⟩ := FailureSchedule.earlier G prior.1 prior.2
    have hw : w≤2*D*W := by
      calc
        w ≤ D*(G.edges.get f).weight := bound
        _ ≤ D*(2*W) := mul_le_mul_of_nonneg_left (FailureSchedule.same_octave G bad prior.1) zero_le
        _ = _ := by ring
    obtain ⟨l,r⟩ := FailureSchedule.coords G prior.1
    have directed : ∃ s t, q s=atSite G a ∧ q t=atSite G b ∧ OriginalWalk graph s t w := by
      rcases joins with ⟨cl,cr⟩ | ⟨cl,cr⟩
      · exact ⟨_,_,l.trans (congrArg _ cl),r.trans (congrArg _ cr),orig⟩
      · exact ⟨_,_,r.trans (congrArg _ cr),l.trans (congrArg _ cl),ZeroContraction.reverse_walk orig⟩
    obtain ⟨s,t,hs,ht,edge⟩ := directed
    obtain ⟨d,first,cheap⟩ := ih x s hx hs
    obtain ⟨z,last,endPrice⟩ := cluster t y (ht.trans hy.symm)
    refine ⟨d+w+z,(first.append edge).append last,(add_le_add (add_le_add cheap hw) endPrice).trans_eq ?_⟩
    push_cast;dsimp only [D,W];ring

theorem clone_log (G : Input n m) (key : DictionaryRun.Key G) : (vertices G key.1).card.log2+1≤5*width n m := by
  have v : (vertices G key.1).card≤2*(8*n+m/degree n m) :=
    (card_filter_le _ _).trans (MatchingProgram.clone_bound G (degree n m) (CoarseDictionary.degree_positive ..))
  change (vertices G key.1).card≤2*(8*n+m/degree n m) at v
  have md := Nat.div_le_self m (degree n m)
  have base : n+m+2<2^(width n m) := Nat.lt_log2_self
  have cap : (vertices G key.1).card≤2^(width n m+4) := by rw [Nat.pow_add];omega
  have lg := LocalCosts.bits_mono cap
  rw [Accounting.bits,Accounting.bits,Nat.log2_two_pow] at lg
  have wp : 2≤width n m := by
    have t := LocalCosts.bits_mono (show 2≤n+m+2 by omega)
    simpa [width,Accounting.bits,show (2:Nat).log2=1 by simpa only [pow_one] using (Nat.log2_two_pow (n := 1))] using t
  omega

theorem cutoff (G : Input n m) (key : DictionaryRun.Key G) {k : Nat}
    (short : k≤2*(degree n m*((vertices G key.1).card.log2+1))) :
    2*(k*(2*(6*(n.log2+1)+1)+1)+1)≤2^(cutoffExponent n m) := by
  let d := degree n m
  let w := width n m
  have wp : 0<w := DictionaryStretch.width_pos ..
  have dp : 0<d := CoarseDictionary.degree_positive ..
  have lg := LocalCosts.bits_mono (show n≤n+m+2 by omega)
  change n.log2+1≤w at lg
  have b := short.trans (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left d (clone_log G key)))
  have hops : k≤10*d*w := b.trans_eq (by ring)
  have factor : 2*(6*(n.log2+1)+1)+1≤15*w := by omega
  have product := Nat.mul_le_mul hops factor
  have shape : 10*d*w*(15*w) = 150*(d*w^2) := by ring
  rw [shape] at product
  have pos : 0<d*w^2 := Nat.mul_pos dp (Nat.pow_pos wp)
  have ceiling : 1024*d*w^2≤2^(cutoffExponent n m) := Nat.lt_log2_self.le
  rw [Nat.mul_assoc] at ceiling
  omega

theorem few (G : Input n m) (key : DictionaryRun.Key G) :
    (stratum G key).card≤MatchingBatches.charge (vertices G key.1).card := by
  let d := degree n m
  let F := stratum G key
  let V := vertices G key.1
  let l := FailureSchedule.leftSite G
  let r := FailureSchedule.rightSite G
  have dp := CoarseDictionary.degree_positive n m
  have all : MatchingBatches.inside F (left G) (right G) V=F := by
    ext e
    exact ⟨fun eh => (mem_filter.mp eh).1,FailureSchedule.in_stratum G⟩
  by_contra! dense
  have lots : MatchingBatches.charge V.card < (MatchingBatches.inside F (left G) (right G) V).card := by rw [all];exact dense
  obtain ⟨e,bad,k,short,prior⟩ := MatchingBatches.dense_prior_route F (left G) (right G) V (time G) dp
    (MatchingSlots.degree d dp l r F) (MatchingSlots.matching d dp l r F) lots
  obtain ⟨x,y⟩ := FailureSchedule.coords G bad
  obtain ⟨w,path,price⟩ := lifted G bad prior _ _ x y
  let ids := (snapshot G (time G e)).ids
  let B := DictionaryRun.classBand G e
  let W := (G.edges.get e).weight
  let factor := DictionaryProbe.factor G.edges ids B (DictionaryRun.top G)
  let rad := DictionaryProbe.radius G.edges ids B (DictionaryRun.top G) e
  have pos : 0<factor := by
    change 0<((2^(_+1):Nat):ℝ≥0)
    exact_mod_cast Nat.two_pow_pos _
  obtain ⟨_,_,_,upper,_⟩ := DictionaryProbe.actual G.edges ids (FailureSchedule.keeps G _) (DictionaryRun.geom G e)
  have coeff : (2*(k*(2*(6*(n.log2+1)+1)+1)+1):Nat)≤2^(cutoffExponent n m) := cutoff G key short
  have realCoeff : (2:ℝ≥0)*((k:ℝ≥0)*(2*DictionaryRun.detour G+1)+1) ≤ 2^(cutoffExponent n m) := by
    unfold DictionaryRun.detour;exact_mod_cast coeff
  have cheap : 2*w≤2^(cutoffExponent n m)*W := by
    calc
      2*w ≤ 2*((k:ℝ≥0)*(2*DictionaryRun.detour G*W+W)+W) := mul_le_mul_of_nonneg_left price (by norm_num)
      _ = (2*((k:ℝ≥0)*(2*DictionaryRun.detour G+1)+1))*W := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right realCoeff (show 0 ≤ W from zero_le)
  have low : rad≤2^(cutoffExponent n m)*W := DictionaryProbe.small_route pos (upper w path) cheap
  have fail := (DictionaryProbe.fails_iff (DictionaryRun.floor_le G e) _ _).mp (mem_filter.mp bad).2.1
  exact (not_lt_of_ge low) fail

def allFailed (G : Input n m) := (univ : Finset (Fin m)).filter (fun e => FailureSchedule.failed G e=true)

theorem split_failures (G : Input n m) :
    (allFailed G).card=∑ k : DictionaryRun.Key G, (stratum G k).card := by
  have cells (k : DictionaryRun.Key G) : stratum G k=(allFailed G).filter (fun i => DictionaryRun.group G i=k) := by
    ext i; simp [stratum,allFailed]
  simp_rw [cells]
  rw [sum_card_fiberwise_eq_card_filter]
  simp

theorem split_clones (G : Input n m) :
    ∑ b : Fin (DictionaryRun.count G), (vertices G b).card=
      (MatchingSlots.vertices (degree n m) (FailureSchedule.leftSite G) (FailureSchedule.rightSite G)).card := by
  unfold vertices
  rw [sum_card_fiberwise_eq_card_filter]
  simp

theorem total_failures (G : Input n m) :
    (allFailed G).card≤1120*(n+m/degree n m)*width n m^2 := by
  let w := width n m
  let d := degree n m
  let t := DictionaryRun.top G+1
  let C := MatchingSlots.vertices d (FailureSchedule.leftSite G) (FailureSchedule.rightSite G)
  have common (k : DictionaryRun.Key G) :
      (stratum G k).card≤(vertices G k.1).card*(10*w) := by
    have c := clone_log G k
    have ch := few G k
    unfold MatchingBatches.charge at ch
    calc
      _ ≤ 2*(vertices G k.1).card*(5*w) := ch.trans (Nat.mul_le_mul_left _ (by omega))
      _ = _ := by ring
  have sumC : (∑ k : DictionaryRun.Key G, (vertices G k.1).card*(10*w))=
      t*(C.card*(10*w)) := by
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    rw [←Finset.mul_sum,←Finset.sum_mul,split_clones]
    rfl
  have num := (split_failures G).le.trans (sum_le_sum (fun k _ => common k))
  rw [sumC] at num
  have clone : C.card≤2*(8*n+m/d) := MatchingProgram.clone_bound G d (CoarseDictionary.degree_positive ..)
  have loose : C.card≤16*(n+m/d) := clone.trans (by
    have scale := Nat.mul_le_mul_right (m/d) (by decide : 2≤16)
    omega)
  exact num.trans ((Nat.mul_le_mul (DictionaryStretch.top_le G) (Nat.mul_le_mul_right (10*w) loose)).trans_eq (by dsimp [w,d];ring))

/-- The localization scan for a failed request uses at most one comparison
per tested level. The matching chunk size absorbs the entire dense term. -/
theorem location_work (G : Input n m) :
    (DictionaryRun.top G+1)*(allFailed G).card≤7840*(n*width n m^3+m) := by
  let w := width n m
  let d := degree n m
  have fees := Nat.mul_le_mul (DictionaryStretch.top_le G) (total_failures G)
  have reorder : 7*w*(1120*(n+m/d)*w^2)=7840*((n+m/d)*w^3) := by ring
  rw [reorder] at fees
  have p : w^3≤w^4 := Nat.pow_le_pow_right (DictionaryStretch.width_pos ..) (by decide)
  have cut : w^3≤d := p.trans Nat.lt_log2_self.le
  exact fees.trans (Nat.mul_le_mul_left _ (ScaleAccounting.failure_scans m w d n cut))

/-- Output octave and number of raw real comparisons in the descending scan. -/
def locate (a w : ℝ≥0) : Nat → Nat × Nat
  | 0 => (0,0)
  | k+1 => if BandOracle.step a (k+1)≤w then (k+1,1) else
    let answer := locate a w k
    (answer.1,answer.2+1)

theorem locate_spec (a w : ℝ≥0) (k : Nat) :
    (locate a w k).1=DictionaryRun.depth a w k ∧ (locate a w k).2≤k := by
  induction k with
  | zero => exact ⟨rfl,Nat.le_refl 0⟩
  | succ k ih =>
    simp only [locate,DictionaryRun.depth]
    split <;> simp_all

def scanFee (G : Input n m) (e : Fin m) := if FailureSchedule.failed G e then
  (locate (DictionaryRun.classBand G e).bottom (G.edges.get e).weight (DictionaryRun.top G)).2 else 0

theorem measured_localization (G : Input n m) :
    ∑ e : Fin m, scanFee G e≤7840*(n*width n m^3+m) := by
  calc
    _ = ∑ e ∈ allFailed G, (locate (DictionaryRun.classBand G e).bottom (G.edges.get e).weight (DictionaryRun.top G)).2 := by
      simp [allFailed,Finset.sum_filter,scanFee]
    _ ≤ ∑ _e ∈ allFailed G, (DictionaryRun.top G+1) := by
      exact Finset.sum_le_sum fun e _ => (locate_spec _ _ _).2.trans (Nat.le_succ _)
    _ = _ := by simp [Nat.mul_comm,_root_.nsmul_eq_mul]
    _ ≤ _ := location_work G

end
end UndirectedSSSP.FailureDensity
