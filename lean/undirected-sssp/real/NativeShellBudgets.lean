import NativeDelays

/-! The numerical part of wide-shell preparation. A second body prefix query
uses the cached β values and supplies Γ. Coordinates then use the cached host
arm, attainable envelope seed, and original arm bottleneck. -/

noncomputable section

namespace UndirectedSSSP.NativeShellBudgets

open scoped NNReal
open NativeRoles (Table)
open ExecutableEnvelopes (Site prefixBudget)

variable {n m k b : Nat} {s : Fin n} {es : OriginalMarks.Original n m}
variable {p : OriginalMarks.Prepared es s k}

private def owner (cache : Table n b) (v : Fin n) : Option (Fin b) := (cache.get v).body
private def radius (cache : Table n b) (v : Fin n) : ℝ := (cache.get v).radius
private def beta (cache : Table n b) (v : Fin n) : ℝ := (cache.get v).envelope.beta

/-- Reuse the radius-prefix evaluator with the actual β values as its weights.
Its prefix field now contains the maximum β up to twice the queried radius. -/
def gammaTable (cache : Table n b) : BodyEnvelopes.IndexedResult ℝ n :=
  BodyEnvelopes.indexed (owner cache) (radius cache) (beta cache)

def gamma (cache : Table n b) (v : Fin n) : ℝ := ((gammaTable cache).values.get v).beta

private def betaSites (cache : Table n b) (members : List (Fin n)) : List (Site ℝ) :=
  members.map fun x => ⟨radius cache x,beta cache x⟩

theorem gamma_exact (cache : Table n b) (v : Fin n) (j : Fin b) (here : owner cache v=some j) :
    gamma cache v = prefixBudget (2*radius cache v) (betaSites cache ((BodyAssembly.bodySites (owner cache)).get j)) := by
  let members := (BodyAssembly.bodySites (owner cache)).get j
  have results := congrArg Prod.fst (BodyEnvelopes.indexed_soft (owner cache) (radius cache) (beta cache) v j here)
  change gamma cache v = prefixBudget (2*radius cache v)
    ((members.map (fun x => (x,(⟨radius cache x,beta cache x⟩ : Site ℝ)))).map Prod.snd) at results
  simpa only [List.map_map,Function.comp_def,betaSites] using results

theorem gamma_none (cache : Table n b) (v : Fin n) (absent : owner cache v=none) : gamma cache v=0 :=
  congrArg Prod.fst (BodyEnvelopes.indexed_hard (owner cache) (radius cache) (beta cache) v absent)

theorem gamma_cost (cache : Table n b) (height : Nat)
    (size : ∀ j, ((BodyAssembly.bodySites (owner cache)).get j).length ≤ 2^height) :
    (gammaTable cache).visits ≤ 9*n ∧ (gammaTable cache).comparisons ≤ n*height :=
  BodyEnvelopes.indexed_costs (owner cache) (radius cache) (beta cache) height size

/-- The private stem's fixed lower budget `f`, before the wide-shell test. -/
def base (data : NativeRoles.SiteData n b) (gammaValue : ℝ) : ℝ≥0 :=
  if data.hard then 0 else Real.toNNReal (128*max data.envelope.beta gammaValue)

def baseTable (cache : Table n b) : Vector ℝ≥0 n :=
  let cached := gammaTable cache
  Vector.ofFn fun v => base (cache.get v) (cached.values.get v).beta

theorem base_read (cache : Table n b) (v : Fin n) :
    (baseTable cache).get v = base (cache.get v) (gamma cache v) := Vector.getElem_ofFn v.isLt

private theorem prefix_upper (q bound : ℝ) (sites : List (Site ℝ)) (zero : 0≤bound)
    (valid : ∀ x∈sites, x.radius≤q → x.budget≤bound) : prefixBudget q sites≤bound := by
  induction sites with
  | nil => exact zero
  | cons x xs ih =>
    have more := ih (fun y hy => valid y (List.mem_cons_of_mem _ hy))
    unfold prefixBudget
    split
    · exact max_le (valid x List.mem_cons_self ‹_›) more
    · exact more

private theorem prefix_contains (q : ℝ) (sites : List (Site ℝ)) {x : Site ℝ}
    (here : x∈sites) (near : x.radius≤q) : x.budget≤prefixBudget q sites := by
  induction sites with
  | nil => simp at here
  | cons y ys ih =>
    rcases List.mem_cons.mp here with rfl | later
    · rw [prefixBudget,ite_eq_left near]
      exact le_max_left ..
    · rw [prefixBudget]
      split
      · exact (ih later).trans (le_max_right ..)
      · exact ih later

private theorem prefix_attains (q : ℝ) (sites : List (Site ℝ)) :
    prefixBudget q sites=0 ∨ ∃ x∈sites, x.radius≤q ∧ prefixBudget q sites=x.budget := by
  induction sites with
  | nil => exact .inl rfl
  | cons x xs ih =>
    rw [prefixBudget]
    split
    · rename_i near
      rcases le_total x.budget (prefixBudget q xs) with lower | upper
      · rw [max_eq_right lower]
        exact ih.imp_right (fun ⟨a,h,rest⟩ => ⟨a,List.mem_cons_of_mem _ h,rest⟩)
      · exact .inr ⟨x,List.mem_cons_self,near,max_eq_left upper⟩
    · exact ih.imp_right (fun ⟨a,h,rest⟩ => ⟨a,List.mem_cons_of_mem _ h,rest⟩)

private abbrev members (g : HardeningPipeline.Geometry es p) (j : Fin g.bodyCount) : List (Fin n) :=
  (BodyAssembly.bodySites g.owner.get).get j

private def trueRadius (g : HardeningPipeline.Geometry es p) (x : Fin n) : ℝ := g.stage.radii.label x

private theorem cache_owner (g : HardeningPipeline.Geometry es p) : owner (NativeRoles.table g)=g.owner.get := by
  funext v
  simp only [owner,NativeRoles.table_read]

private theorem cache_radius (g : HardeningPipeline.Geometry es p) : radius (NativeRoles.table g)=trueRadius g := by
  funext v
  simp only [radius,NativeRoles.table_read,trueRadius]

private def paidSites (g : HardeningPipeline.Geometry es p) (j : Fin g.bodyCount) : List (Site ℝ) :=
  (members g j).map fun v => ⟨trueRadius g v, g.budget.get v⟩

private theorem beta_read (g : HardeningPipeline.Geometry es p) (v : Fin n) (j : Fin g.bodyCount)
    (belongs : g.owner.get v=some j) :
    beta (NativeRoles.table g) v=prefixBudget (2*trueRadius g v) (paidSites g j) := by
  have read := congrArg Prod.fst (BodyEnvelopes.fromGeometry_soft g v j belongs)
  change ((BodyEnvelopes.fromGeometry g).values.get v).beta = prefixBudget (2*trueRadius g v)
    (((members g j).map (fun x => (x,(⟨trueRadius g x,g.budget.get x⟩ : Site ℝ)))).map Prod.snd) at read
  simpa only [beta,NativeRoles.table_read,List.map_map,Function.comp_def,paidSites] using read

private theorem A_read (g : HardeningPipeline.Geometry es p) (v : Fin n) (j : Fin g.bodyCount)
    (belongs : g.owner.get v=some j) :
    ((NativeRoles.table g).get v).envelope.a.eval = Envelopes.envelope (trueRadius g v)
      ((members g j).map fun x => (trueRadius g x,(g.budget.get x:ℝ))) := by
  have read := congrArg (fun a : ℝ×ℝ×ℝ => a.2.1) (BodyEnvelopes.fromGeometry_soft g v j belongs)
  change ((BodyEnvelopes.fromGeometry g).values.get v).a.eval = Envelopes.envelope (trueRadius g v)
    (((members g j).map (fun x => (x,(⟨trueRadius g x,g.budget.get x⟩ : Site ℝ)))).map Prod.snd |>.map Site.pair) at read
  simpa only [NativeRoles.table_read,List.map_map,Function.comp_def,ExecutableEnvelopes.Site.pair] using read

private theorem B_read (g : HardeningPipeline.Geometry es p) (v : Fin n) (j : Fin g.bodyCount)
    (belongs : g.owner.get v=some j) :
    ((NativeRoles.table g).get v).envelope.b.eval = Envelopes.envelope (trueRadius g v)
      ((members g j).map fun x => (trueRadius g x,8*beta (NativeRoles.table g) x)) := by
  have read := congrArg (fun a : ℝ×ℝ×ℝ => a.2.2) (BodyEnvelopes.fromGeometry_soft g v j belongs)
  let rows := ((members g j).map (fun x => (x,(⟨trueRadius g x,g.budget.get x⟩ : Site ℝ)))).map Prod.snd
  change ((BodyEnvelopes.fromGeometry g).values.get v).b.eval = Envelopes.envelope (trueRadius g v)
    ((rows.map fun x => (⟨x.radius,8*prefixBudget (2*x.radius) rows⟩ : Site ℝ)).map Site.pair) at read
  rw [NativeRoles.table_read,read]
  have rowsEq : rows=paidSites g j := by simp only [rows,paidSites,List.map_map,Function.comp_def]
  rw [rowsEq]
  congr 1
  simp only [paidSites,List.map_map,Function.comp_def,ExecutableEnvelopes.Site.pair]
  apply List.map_congr_left
  intro x hx
  have atX := (BodyAssembly.bodySites_mem g.owner.get j x).mp hx
  simp only [beta_read g x j atX,paidSites]

theorem gamma_geometry (g : HardeningPipeline.Geometry es p) (v : Fin n) (j : Fin g.bodyCount)
    (belongs : g.owner.get v=some j) :
    gamma (NativeRoles.table g) v = prefixBudget (2*trueRadius g v) (betaSites (NativeRoles.table g) (members g j)) := by
  have here : owner (NativeRoles.table g) v=some j := by simpa only [cache_owner] using belongs
  simpa only [cache_owner,cache_radius] using gamma_exact (NativeRoles.table g) v j here

private theorem beta_limit (g : HardeningPipeline.Geometry es p) (v : Fin n) (j : Fin g.bodyCount)
    (belongs : g.owner.get v=some j) {H₀ : ℝ} (positive : 0<H₀)
    (cap : ∀ x∈members g j, (g.budget.get x : ℝ)≤trueRadius g x/H₀) :
    beta (NativeRoles.table g) v ≤ (2*trueRadius g v)/H₀ := by
  rw [beta_read g v j belongs]
  have hr : 0≤trueRadius g v := (g.stage.radii.label v).coe_nonneg
  apply prefix_upper _ _ _ (div_nonneg (mul_nonneg (by norm_num) hr) positive.le)
  intro x mem near
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp mem
  exact (cap i hi).trans (div_le_div_of_nonneg_right near positive.le)

/-- The three literal cached body values satisfy the radial bounds at an
occupied address. The hardening grants enter solely through their budget cap. -/
theorem body_envelope_bounds (g : HardeningPipeline.Geometry es p) (v : Fin n) (j : Fin g.bodyCount)
    (belongs : g.owner.get v=some j) {H₀ : ℝ} (large : 16≤H₀)
    (cap : ∀ x,g.owner.get x=some j → (g.budget.get x:ℝ)≤(g.stage.radii.label x:ℝ)/H₀) :
    let value := ((NativeRoles.table g).get v).envelope
    let r := (g.stage.radii.label v:ℝ)
    (g.budget.get v:ℝ)≤value.a.eval ∧ value.a.eval≤value.beta ∧ value.beta≤2*r/H₀ ∧
      8*value.beta≤value.b.eval ∧ value.b.eval≤16*r/H₀ := by
  let cache := NativeRoles.table g
  have pos : 0<H₀ := by linarith
  have inBody (x : Fin n) (h : x∈members g j) : g.owner.get x=some j :=
    (BodyAssembly.bodySites_mem g.owner.get j x).mp h
  have bound (x : Fin n) (h : x∈members g j) : (g.budget.get x:ℝ)≤trueRadius g x/H₀ := cap x (inBody x h)
  have own : v∈members g j := (BodyAssembly.bodySites_mem g.owner.get j v).mpr belongs
  have betaCap (x : Fin n) (h : x∈members g j) :
      beta cache x≤2*trueRadius g x/H₀ := beta_limit g x j (inBody x h) pos bound
  have aBound : (cache.get v).envelope.a.eval≤beta cache v := by
    rw [A_read g v j belongs]
    apply Envelopes.local_bound _ (NativeDelays.cached_beta_nonneg g v)
    · intro site h
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
      exact (mul_le_mul_of_nonneg_right (show 2≤H₀ by linarith) (g.budget.get x).coe_nonneg).trans
        (by simpa only [mul_comm H₀] using (le_div_iff₀ pos).mp (bound x hx))
    · intro site h near
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
      change (g.budget.get x:ℝ)≤beta (NativeRoles.table g) v
      rw [beta_read g v j belongs]
      exact prefix_contains _ _ (List.mem_map.mpr ⟨x,hx,rfl⟩) near
  have bBound : (cache.get v).envelope.b.eval≤16*trueRadius g v/H₀ := by
    rw [B_read g v j belongs]
    have lin := Envelopes.linear_bound (r:=trueRadius g v) (c:=16/H₀)
      ((members g j).map fun x => (trueRadius g x,8*beta cache x))
      (g.stage.radii.label v).coe_nonneg (div_nonneg (by norm_num) pos.le)
      ((div_le_iff₀ pos).mpr (by simpa using large)) (by
        intro site h
        obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
        calc
          8*beta cache x ≤ 8*(2*trueRadius g x/H₀) := mul_le_mul_of_nonneg_left (betaCap x hx) (by norm_num)
          _ = (16/H₀)*trueRadius g x := by ring)
    calc
      _ ≤ (16/H₀)*trueRadius g v := lin
      _ = _ := by ring
  refine ⟨?_,aBound,betaCap v own,?_,bBound⟩
  · change (g.budget.get v:ℝ)≤(cache.get v).envelope.a.eval
    rw [A_read g v j belongs]
    exact Envelopes.own_budget (x:=(trueRadius g v,(g.budget.get v:ℝ))) (List.mem_map.mpr ⟨v,own,rfl⟩)
  · change 8*beta cache v≤(cache.get v).envelope.b.eval
    rw [B_read g v j belongs]
    exact Envelopes.own_budget (x:=(trueRadius g v,8*beta cache v)) (List.mem_map.mpr ⟨v,own,rfl⟩)

/-- Within the same body the two actual score tables are nondecreasing and
have slope at most one in the radius. -/
theorem body_envelopes_mono_lipschitz (g : HardeningPipeline.Geometry es p)
    (x y : Fin n) (j : Fin g.bodyCount) (hx : g.owner.get x=some j) (hy : g.owner.get y=some j)
    (ordered : g.stage.radii.label x≤g.stage.radii.label y) :
    let a := ((NativeRoles.table g).get x).envelope
    let b := ((NativeRoles.table g).get y).envelope
    let delta := (g.stage.radii.label y:ℝ)-g.stage.radii.label x
    (a.a.eval≤b.a.eval ∧ b.a.eval≤a.a.eval+delta) ∧
      (a.b.eval≤b.b.eval ∧ b.b.eval≤a.b.eval+delta) := by
  dsimp only
  rw [A_read g x j hx,A_read g y j hy,B_read g x j hx,B_read g y j hy]
  exact ⟨Envelopes.envelope_mono_lipschitz _ ordered,Envelopes.envelope_mono_lipschitz _ ordered⟩

/-- Unoccupied cache cells have no body envelopes. The hardening grant
table itself still carries its common default floor. -/
theorem unowned_envelopes_zero (g : HardeningPipeline.Geometry es p) (v : Fin n)
    (unowned : g.owner.get v=none) :
    ((NativeRoles.table g).get v).envelope.decode=(0,0,0) := by
  rw [NativeRoles.table_read]
  exact BodyEnvelopes.fromGeometry_hard g v unowned

theorem base_attained (g : HardeningPipeline.Geometry es p) (v : Fin n) (j : Fin g.bodyCount)
    (belongs : g.owner.get v=some j) (soft : ((NativeRoles.table g).get v).hard=false) :
    ∃ i∈members g j, ((baseTable (NativeRoles.table g)).get v : ℝ)=128*beta (NativeRoles.table g) i := by
  let cache := NativeRoles.table g
  have betaPos : 0≤beta cache v := NativeDelays.cached_beta_nonneg g v
  have decode : ((baseTable cache).get v : ℝ)=128*max (beta cache v) (gamma cache v) := by
    rw [base_read]
    have h : (cache.get v).hard=false := soft
    rw [base,ite_eq_right (by simp [h])]
    exact Real.coe_toNNReal _ (mul_nonneg (by norm_num) (betaPos.trans (le_max_left ..)))
  rw [decode]
  by_cases choose : gamma cache v ≤ beta cache v
  · exact ⟨v,(BodyAssembly.bodySites_mem g.owner.get j v).mpr belongs,by rw [max_eq_left choose]⟩
  · have read := gamma_geometry g v j belongs
    rcases prefix_attains (2*trueRadius g v) (betaSites cache (members g j)) with zero | witness
    · exact False.elim (choose (by rw [read,zero]; exact betaPos))
    · obtain ⟨entry,mem,_,betaEq⟩ := witness
      obtain ⟨w,hw,rfl⟩ := List.mem_map.mp mem
      exact ⟨w,hw,by rw [max_eq_right (le_of_not_ge choose),read,betaEq]⟩

/-- The name of a soft site's `f` can use a literal cached body budget rather
than a fresh numerical price root. -/
theorem base_attains_budget (g : HardeningPipeline.Geometry es p) (v : Fin n) (j : Fin g.bodyCount)
    (belongs : g.owner.get v=some j) (soft : ((NativeRoles.table g).get v).hard=false) :
    ∃ i∈members g j, ((baseTable (NativeRoles.table g)).get v : ℝ)=128*(g.budget.get i : ℝ) := by
  obtain ⟨a,member,value⟩ := base_attained g v j belongs soft
  have betaEq := beta_read g a j ((BodyAssembly.bodySites_mem g.owner.get j a).mp member)
  rw [betaEq] at value
  rcases prefix_attains (2*trueRadius g a) (paidSites g j) with zero | ⟨entry,here,_,eq⟩
  · let da : Site ℝ := ⟨trueRadius g a,g.budget.get a⟩
    have here : da∈paidSites g j := List.mem_map.mpr ⟨a,member,rfl⟩
    have positive : 0≤trueRadius g a := (g.stage.radii.label a).coe_nonneg
    have near : da.radius≤2*trueRadius g a := by
      change trueRadius g a≤2*trueRadius g a
      linarith
    have cap := prefix_contains _ _ here near
    rw [zero] at cap
    have exactZero : (g.budget.get a : ℝ)=0 := le_antisymm cap (g.budget.get a).coe_nonneg
    exact ⟨a,member,by rw [value,zero,exactZero]⟩
  · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp here
    exact ⟨i,hi,by rw [value,eq]⟩

/-- Every soft site's compiled private stem budget covers both phase sizes,
and fits within the true radius when `H₀≥512`. -/
theorem base_bounds (g : HardeningPipeline.Geometry es p) (v : Fin n) (j : Fin g.bodyCount)
    (belongs : g.owner.get v=some j) (soft : ((NativeRoles.table g).get v).hard=false)
    {H₀ : ℝ} (large : 512≤H₀) (cap : ∀ x∈members g j, (g.budget.get x : ℝ)≤trueRadius g x/H₀) :
    let cache := NativeRoles.table g
    let f := ((baseTable cache).get v : ℝ)
    16*beta cache v≤f ∧ (cache.get v).envelope.b.eval≤f ∧ f≤radius cache v := by
  let cache := NativeRoles.table g
  have hp : 0<H₀ := by linarith
  have betaPos : 0≤beta cache v := NativeDelays.cached_beta_nonneg g v
  have gammaPos : 0≤gamma cache v := by
    rw [gamma_geometry g v j belongs]
    exact ExecutableEnvelopes.prefixBudget_nonneg _ _
  have rPos : 0≤trueRadius g v := (g.stage.radii.label v).coe_nonneg
  have everyBeta (x : Fin n) (mem : x∈members g j) : beta cache x ≤ (2*trueRadius g x)/H₀ :=
    beta_limit g x j ((BodyAssembly.bodySites_mem g.owner.get j x).mp mem) hp cap
  have gammaCeiling : gamma cache v≤(4*trueRadius g v)/H₀ := by
    rw [gamma_geometry g v j belongs]
    apply prefix_upper _ _ _ (div_nonneg (mul_nonneg (by norm_num) rPos) hp.le)
    intro x mem near
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp mem
    have sum : 2*trueRadius g i ≤ 4*trueRadius g v := by
      change radius cache i≤2*trueRadius g v at near
      rw [cache_radius] at near
      linarith
    exact (everyBeta i hi).trans (div_le_div_of_nonneg_right sum hp.le)
  have maxBeta : max (beta cache v) (gamma cache v)≤(4*trueRadius g v)/H₀ := by
    refine max_le ((beta_limit g v j belongs hp cap).trans ?_) gammaCeiling
    exact div_le_div_of_nonneg_right (by linarith) hp.le
  have decode : ((baseTable cache).get v : ℝ)=128*max (beta cache v) (gamma cache v) := by
    rw [base_read]
    have h : (cache.get v).hard=false := soft
    rw [base,ite_eq_right (by simp [h])]
    exact Real.coe_toNNReal _ (mul_nonneg (by norm_num) (betaPos.trans (le_max_left ..)))
  have head : (cache.get v).envelope.b.eval≤8*gamma cache v := by
    rw [B_read g v j belongs]
    apply Envelopes.local_bound _ (mul_nonneg (by norm_num) gammaPos)
    · intro t mem
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp mem
      have rNonneg : 0≤trueRadius g x := (g.stage.radii.label x).coe_nonneg
      have budget := (le_div_iff₀ hp).mp (everyBeta x hx)
      have high := mul_le_mul_of_nonneg_right (show 32≤H₀ by linarith) rNonneg
      have low := mul_le_mul_of_nonneg_left budget (show 0≤16 by norm_num)
      apply (mul_le_mul_iff_left₀ hp).mp
      nlinarith only [low,high]
    · intro t mem near
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp mem
      have read := gamma_geometry g v j belongs
      have siteIn : (⟨radius cache x,beta cache x⟩ : Site ℝ) ∈ betaSites cache (members g j) :=
        List.mem_map.mpr ⟨x,hx,rfl⟩
      have nearCache : radius cache x≤2*trueRadius g v := by
        change radius (NativeRoles.table g) x≤2*trueRadius g v
        rw [cache_radius]
        exact near
      rw [read]
      exact mul_le_mul_of_nonneg_left (prefix_contains _ _ siteIn nearCache) (by norm_num)
  change 16*beta cache v≤((baseTable cache).get v : ℝ) ∧
    (cache.get v).envelope.b.eval≤((baseTable cache).get v : ℝ) ∧
    ((baseTable cache).get v : ℝ)≤radius cache v
  rw [decode,cache_radius]
  refine ⟨?_,?_,?_⟩
  · linarith [le_max_left (beta cache v) (gamma cache v)]
  · linarith [le_max_right (beta cache v) (gamma cache v)]
  · have capValue : 128*(4*trueRadius g v/H₀)≤trueRadius g v := by
      rw [←mul_div_assoc]
      apply (div_le_iff₀ hp).mpr
      nlinarith only [mul_le_mul_of_nonneg_right large rPos]
    exact (mul_le_mul_of_nonneg_left maxBeta (by norm_num)).trans capValue

theorem base_hard (cache : Table n b) (v : Fin n) (hard : (cache.get v).hard=true) : (baseTable cache).get v=0 := by
  simp [base_read,base,hard]

theorem base_unowned (g : HardeningPipeline.Geometry es p) (v : Fin n) (absent : g.owner.get v=none) :
    let cache := NativeRoles.table g
    beta cache v=0 ∧ (cache.get v).envelope.b.eval=0 ∧ (baseTable cache).get v=0 := by
  let cache := NativeRoles.table g
  have empty := BodyEnvelopes.fromGeometry_hard g v absent
  have zeroBeta : beta cache v=0 := by
    change beta (NativeRoles.table g) v=0
    simpa only [beta,NativeRoles.table_read,BodyEnvelopes.Values.decode] using congrArg Prod.fst empty
  have zeroB : (cache.get v).envelope.b.eval=0 := by
    change ((NativeRoles.table g).get v).envelope.b.eval=0
    simpa only [NativeRoles.table_read,BodyEnvelopes.Values.decode] using congrArg (fun v : ℝ×ℝ×ℝ => v.2.2) empty
  have noOwner : owner (NativeRoles.table g) v=none := by rw [cache_owner]; exact absent
  have zeroGamma : gamma cache v=0 := gamma_none cache v noOwner
  refine ⟨zeroBeta,zeroB,?_⟩
  change (baseTable cache).get v=0
  rw [base_read]
  simp only [base,zeroGamma]
  have betaZero : (cache.get v).envelope.beta=0 := zeroBeta
  rw [betaZero,max_self,mul_zero,Real.toNNReal_zero]
  split <;> rfl

open NativeGrouping (hardeningInput number)

private noncomputable def atRank (u values : Fin n → ℝ≥0) (i : Nat) : ℝ≥0 :=
  if h : i<n then values ((NativeGrouping.order u).symm ⟨i,h⟩) else 0

private theorem atRank_number (u values : Fin n → ℝ≥0) (v : Fin n) : atRank u values (number u v)=values v := by
  rw [atRank,dite_eq_left (NativeGrouping.number_bound u v)]
  exact congrArg values ((NativeGrouping.order u).symm_apply_apply v)

/-- The budget ceiling is proved for the actually cached hardening budget,
using its nearest-hard labels and the paper's hardening constants. -/
theorem geometry_budget_cap (p : OriginalMarks.Prepared es s k) (pos : ∀ i, 0<(es i).cost)
    (hk : 0<k) (d : Nat) (hd : 0<d) (G A multiplier : ℝ≥0) (H₀ : ℝ)
    (scale : ℝ≥0 → ℝ≥0) (ratio : ∀ q, (scale q : ℝ)=(q : ℝ)/(2*H₀)) (v : Fin n) :
    let g := HardeningPipeline.geometry p pos hk d hd G A multiplier scale
    let u := g.stage.old.label
    let I := hardeningInput (HardeningPipeline.edges es) u k d hd G A multiplier H₀
    I.Constants → g.stage.hard.get v=false → (g.budget.get v : ℝ)≤trueRadius g v/H₀ := by
  intro g u I constants soft
  let Q := HardeningPipeline.marked u (OriginalMarks.selected p)
  let radii := atRank u g.stage.radii.label
  obtain ⟨flags,old,new⟩ := HardeningPipeline.run_exact p pos hk d hd G A multiplier H₀
  have oldExact (i : Nat) (inside : i<I.n) : RealGroupingGuard.Nearest I.edges Q i (I.oldPrice i) := by
    obtain ⟨x,rfl⟩ := NativeGrouping.number_surjective_below u inside
    rw [NativeGrouping.oldPrice_number]
    exact old x
  have newExact (i : Nat) (inside : i<I.n) : RealGroupingGuard.Nearest I.edges (I.hard Q) i (radii i) := by
    obtain ⟨x,rfl⟩ := NativeGrouping.number_surjective_below u inside
    change RealGroupingGuard.Nearest I.edges (I.hard Q) (number u x) (atRank u g.stage.radii.label (number u x))
    rw [atRank_number]
    exact new x
  have notHard : ¬I.hard Q (number u v) := fun h => by
    have marked : g.stage.hard.get v=true := (flags v).mpr h
    simp [soft] at marked
  have paid := (I.budget_bounds constants (NativeGrouping.hardening_stable (HardeningPipeline.edges es)
    u k d hd G A multiplier H₀) oldExact newExact (NativeGrouping.number_bound u v) notHard).2
  change I.budget Q (number u v) ≤ (radii (number u v) : ℝ)/H₀ at paid
  have actual : (g.budget.get v : ℝ)=I.budget Q (number u v) :=
    HardeningPipeline.geometry_budget p pos hk d hd G A multiplier H₀ scale ratio v
  rw [actual]
  simpa only [radii,atRank_number,trueRadius] using paid

private theorem geometry_owner_soft (p : OriginalMarks.Prepared es s k) (pos : ∀ i, 0<(es i).cost)
    (hk : 0<k) (d : Nat) (hd : 0<d) (G A multiplier : ℝ≥0) (scale : ℝ≥0 → ℝ≥0) (v : Fin n) :
    let g := HardeningPipeline.geometry p pos hk d hd G A multiplier scale
    ∀ j, g.owner.get v=some j → g.stage.hard.get v=false := by
  intro g j owns
  let h := g.stage.marking
  let labels := NativeBodies.labels (HardeningPipeline.edges es) h.keep h.hard h.tags
  let sparse := NativeBodies.sparse labels h.hard h.tags
  let dense := NativeBodies.dense sparse
  have address : dense.owner.get v=some j := owns
  have root := (dense.maps v (dense.roots.get j)).mpr ⟨j,address,rfl⟩
  have marked := ((NativeBodies.sparse_read labels h.hard h.tags v (dense.roots.get j)).mp root).1
  simp [NativeBodies.active] at marked
  exact marked.1

theorem geometry_envelope_bounds (p : OriginalMarks.Prepared es s k) (pos : ∀ i,0<(es i).cost)
    (hk : 0<k) (d : Nat) (hd : 0<d) (G A multiplier : ℝ≥0) (H₀ : ℝ)
    (scale : ℝ≥0 → ℝ≥0) (ratio : ∀ q,(scale q:ℝ)=(q:ℝ)/(2*H₀)) (large : 16≤H₀)
    (v : Fin n) :
    let g := HardeningPipeline.geometry p pos hk d hd G A multiplier scale
    let I := hardeningInput (HardeningPipeline.edges es) g.stage.old.label k d hd G A multiplier H₀
    I.Constants →
    ∀ j : Fin g.bodyCount, g.owner.get v=some j →
      let value := ((NativeRoles.table g).get v).envelope
      let r := (g.stage.radii.label v:ℝ)
      (g.budget.get v:ℝ)≤value.a.eval ∧ value.a.eval≤value.beta ∧ value.beta≤2*r/H₀ ∧
        8*value.beta≤value.b.eval ∧ value.b.eval≤16*r/H₀ := by
  intro g I constants j owns
  apply body_envelope_bounds g v j owns large
  intro x member
  exact geometry_budget_cap p pos hk d hd G A multiplier H₀ scale ratio x constants
    (geometry_owner_soft p pos hk d hd G A multiplier scale x j member)

/-- The actual hardening and body geometry supplies valid `f` at every site.
Unowned sites have zero envelopes. -/
theorem geometry_base_bounds (p : OriginalMarks.Prepared es s k) (pos : ∀ i, 0<(es i).cost)
    (hk : 0<k) (d : Nat) (hd : 0<d) (G A multiplier : ℝ≥0) (H₀ : ℝ)
    (scale : ℝ≥0 → ℝ≥0) (ratio : ∀ q, (scale q : ℝ)=(q : ℝ)/(2*H₀)) (large : 512≤H₀)
    (v : Fin n) :
    let g := HardeningPipeline.geometry p pos hk d hd G A multiplier scale
    let cache := NativeRoles.table g
    let u := g.stage.old.label
    let I := hardeningInput (HardeningPipeline.edges es) u k d hd G A multiplier H₀
    I.Constants →
      let f := ((baseTable cache).get v : ℝ)
      16*beta cache v≤f ∧ (cache.get v).envelope.b.eval≤f ∧ f≤radius cache v := by
  intro g cache u I constants
  cases atV : g.owner.get v with
  | none =>
    obtain ⟨betaZero,headZero,fZero⟩ := base_unowned g v atV
    change 16*beta cache v≤((baseTable cache).get v : ℝ) ∧
      (cache.get v).envelope.b.eval≤((baseTable cache).get v : ℝ) ∧
      ((baseTable cache).get v : ℝ)≤radius cache v
    rw [betaZero,headZero,fZero,NNReal.coe_zero,mul_zero]
    exact ⟨le_rfl,le_rfl,(cache.get v).radius.coe_nonneg⟩
  | some j =>
    have soft : (cache.get v).hard=false := by
      have property := geometry_owner_soft p pos hk d hd G A multiplier scale v j atV
      simp only [cache,NativeRoles.table_read]
      exact property
    apply base_bounds g v j atV soft large
    intro x hx
    exact geometry_budget_cap p pos hk d hd G A multiplier H₀ scale ratio x constants
      (geometry_owner_soft p pos hk d hd G A multiplier scale x j ((BodyAssembly.bodySites_mem g.owner.get j x).mp hx))

theorem geometry_gamma_cost (p : OriginalMarks.Prepared es s k) (pos : ∀ i, 0<(es i).cost)
    (hk : 0<k) (d : Nat) (hd : 0<d) (G A multiplier : ℝ≥0) (H₀ : ℝ)
    (scale : ℝ≥0 → ℝ≥0) (height : Nat) (size : 2*d≤2^height) :
    let g := HardeningPipeline.geometry p pos hk d hd G A multiplier scale
    let result := gammaTable (NativeRoles.table g)
    result.visits ≤ 9*n ∧ result.comparisons ≤ n*height := by
  intro g result
  apply gamma_cost (NativeRoles.table g) height
  intro j
  rw [cache_owner]
  let filtered := (List.finRange n).filter (fun v => decide (g.owner.get v=some j))
  have perm : (members g j).Perm filtered := by
    apply (List.perm_ext_iff_of_nodup (BodyAssembly.bodySites_nodup g.owner.get j)
      ((List.nodup_finRange n).filter _)).mpr
    intro v
    simp [BodyAssembly.bodySites_mem]
  have bound : filtered.length<2*d := HardeningPipeline.geometry_body_size p pos hk d hd G A multiplier H₀ scale j
  exact perm.length_eq.le.trans ((Nat.le_of_lt bound).trans size)

inductive StemSource where
  | hard
  | ownBudget
  | envelopeSeed
  | originalRadius
  deriving DecidableEq, Repr

structure SiteInput where
  hard : Bool
  radius : ℝ≥0
  base : ℝ≥0
  arm : ℝ≥0
  envelope : ℝ≥0
  bottleneck : ℝ≥0

structure Coordinate where
  g : ℝ≥0
  X : ℝ≥0
  rStar : ℝ≥0
  source : StemSource

private def select (D : ℝ≥0) (x : SiteInput) : ℝ≥0 × StemSource :=
  if x.hard then (0,.hard)
  else if x.envelope ≤ 2*D*x.arm then (x.base,.ownBudget)
  else if x.radius ≤ x.envelope then (max x.base x.radius,.originalRadius)
  else (max x.base x.envelope,.envelopeSeed)

/-- On the wide branch choose the smaller of the true envelope value and the
raw radius. Remember which price was chosen for later fine-grid propagation. -/
def coordinates (D : ℝ≥0) (x : SiteInput) : Coordinate :=
  let r := select D x
  ⟨r.1,x.arm+2*r.1,max x.bottleneck r.1,r.2⟩

theorem g_formula (D : ℝ≥0) (x : SiteInput) : (coordinates D x).g =
    if x.hard then 0 else if x.envelope ≤ 2*D*x.arm then x.base
      else max x.base (min x.envelope x.radius) := by
  unfold coordinates select
  split
  · rfl
  · split
    · rfl
    · split
      · simp [min_eq_right ‹x.radius ≤ x.envelope›]
      · simp [min_eq_left (le_of_not_ge ‹¬ x.radius ≤ x.envelope›)]

theorem g_bounds (D : ℝ≥0) (x : SiteInput) (small : x.base≤x.radius)
    (zero : x.hard=true → x.base=0) :
    x.base≤(coordinates D x).g ∧ (coordinates D x).g≤x.radius := by
  rw [g_formula]
  split
  · rw [zero ‹_›]
    exact ⟨le_rfl,zero_le⟩
  · split
    · exact ⟨le_rfl,small⟩
    · exact ⟨le_max_left _ _,max_le small (min_le_right ..)⟩

theorem g_le_envelope (D : ℝ≥0) (x : SiteInput) (seed : x.arm+x.base≤x.envelope) :
    (coordinates D x).g≤x.envelope := by
  have sub : x.base≤x.envelope := (by simp : x.base≤x.arm+x.base).trans seed
  rw [g_formula]
  split
  · exact zero_le
  · split
    · exact sub
    · exact max_le sub (min_le_left ..)

theorem span (D h : ℝ≥0) (x : SiteInput) (seed : x.arm+x.base≤x.envelope)
    (armLow : x.bottleneck≤x.arm) (armHigh : x.arm≤D*h*x.bottleneck) :
    let r := coordinates D x
    r.rStar≤r.X ∧ r.X≤3*x.envelope ∧ r.X≤(D*h+2)*r.rStar := by
  let r := coordinates D x
  have a : (x.arm : ℝ) ≤ x.envelope := by exact_mod_cast ((by simp : x.arm≤x.arm+x.base).trans seed)
  have b : (r.g : ℝ) ≤ x.envelope := by exact_mod_cast g_le_envelope D x seed
  have pos : 0 ≤ (r.g : ℝ) := r.g.coe_nonneg
  have low : (x.bottleneck : ℝ) ≤ x.arm := by exact_mod_cast armLow
  have high : (x.arm : ℝ) ≤ (D : ℝ)*(h : ℝ)*(x.bottleneck : ℝ) := by exact_mod_cast armHigh
  have equalX : (r.X : ℝ)=(x.arm : ℝ)+2*(r.g : ℝ) := by simp [r,coordinates]
  have bot : x.bottleneck≤r.rStar := le_max_left ..
  have stem : r.g≤r.rStar := le_max_right ..
  change r.rStar≤r.X ∧ r.X≤3*x.envelope ∧ r.X≤(D*h+2)*r.rStar
  refine ⟨?_,?_,?_⟩
  · apply max_le
    · change x.bottleneck≤r.X
      exact_mod_cast (show (x.bottleneck : ℝ) ≤ r.X from by rw [equalX]; linarith)
    · change r.g≤r.X
      exact_mod_cast (show (r.g : ℝ) ≤ r.X from by rw [equalX]; linarith [x.arm.coe_nonneg])
  · exact_mod_cast (show (r.X : ℝ) ≤ 3*(x.envelope : ℝ) from by rw [equalX]; linarith)
  · have armPay := high.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast bot :
      (x.bottleneck : ℝ) ≤ (r.rStar : ℝ)) (mul_nonneg D.coe_nonneg h.coe_nonneg))
    have stemPay : (r.g : ℝ) ≤ r.rStar := by exact_mod_cast stem
    exact_mod_cast (show (r.X : ℝ) ≤ ((D : ℝ)*(h : ℝ)+2)*(r.rStar : ℝ) from by
      rw [equalX,add_mul]
      linarith)

private theorem arm_le_X (D : ℝ≥0) (x : SiteInput) : x.arm≤(coordinates D x).X := by
  change x.arm≤x.arm+2*(coordinates D x).g
  simp

private theorem stem_le_X (D : ℝ≥0) (x : SiteInput) : (coordinates D x).g≤(coordinates D x).X := by
  let g := (coordinates D x).g
  change g≤x.arm+2*g
  rw [two_mul]
  exact (by simp : g≤g+g).trans (by simp)

theorem far_radius (D F : ℝ≥0) (x : SiteInput) (far : 2*D*x.arm<x.envelope)
    (upper : x.envelope≤D*x.arm+D*F*x.radius) : x.envelope≤2*D*F*x.radius := by
  have low : 2*(D : ℝ)*(x.arm : ℝ)<(x.envelope : ℝ) := by exact_mod_cast far
  have high : (x.envelope : ℝ)≤(D : ℝ)*(x.arm : ℝ)+(D : ℝ)*(F : ℝ)*(x.radius : ℝ) := by exact_mod_cast upper
  exact_mod_cast (show (x.envelope : ℝ)≤2*(D : ℝ)*(F : ℝ)*(x.radius : ℝ) from by nlinarith only [low,high])

private theorem factor_mono (D F : ℝ≥0) (fl : 1≤F) : 2*D≤2*D*F := by
  simpa only [mul_one] using (mul_le_mul_of_nonneg_left fl (show (0 : ℝ≥0)≤2*D from zero_le))

theorem envelope_X (D F : ℝ≥0) (dl : 1≤D) (fl : 1≤F) (x : SiteInput)
    (radiusZero : x.hard=true → x.radius=0) (upper : x.envelope≤D*x.arm+D*F*x.radius) :
    x.envelope≤2*D*F*(coordinates D x).X := by
  have factor : (1 : ℝ≥0)≤2*D*F := by
    have two : (1 : ℝ≥0)≤2*D := by
      exact_mod_cast (show (1 : ℝ)≤2*(D : ℝ) from by
        have order : (1 : ℝ)≤(D : ℝ) := by exact_mod_cast dl
        linarith)
    exact two.trans (factor_mono D F fl)
  have close (h : x.envelope≤2*D*x.arm) : x.envelope≤2*D*F*(coordinates D x).X :=
    h.trans ((mul_le_mul_of_nonneg_right (factor_mono D F fl) zero_le).trans
      (mul_le_mul_of_nonneg_left (arm_le_X D x) zero_le))
  by_cases marked : x.hard=true
  · rw [radiusZero marked,mul_zero,add_zero] at upper
    have amount : D*x.arm≤2*D*x.arm := by
      rw [two_mul,add_mul]
      simp
    exact close (upper.trans amount)
  · by_cases near : x.envelope≤2*D*x.arm
    · exact close near
    · have payingRadius := far_radius D F x (lt_of_not_ge near) upper
      have payingEnvelope : x.envelope≤2*D*F*x.envelope := by
        simpa only [one_mul] using (mul_le_mul_of_nonneg_right factor (show (0:ℝ≥0)≤x.envelope from zero_le))
      have lower : min x.envelope x.radius≤(coordinates D x).g := by
        rw [g_formula,ite_eq_right marked,ite_eq_right near]
        exact le_max_right _ _
      have combined : x.envelope≤2*D*F*min x.envelope x.radius := by
        by_cases clip : x.radius≤x.envelope
        · rwa [min_eq_right clip]
        · rwa [min_eq_left (le_of_not_ge clip)]
      exact combined.trans (mul_le_mul_of_nonneg_left (lower.trans (stem_le_X D x)) zero_le)

/-- Only a far-branch site whose radius is at most the stored envelope
selects its raw radius. The interval gives the known ratio for that new link. -/
theorem raw_radius_link (D F : ℝ≥0) (x : SiteInput) (small : x.base≤x.radius)
    (upper : x.envelope≤D*x.arm+D*F*x.radius)
    (selected : (coordinates D x).source=.originalRadius) :
    (coordinates D x).g=x.radius ∧ x.radius≤x.envelope ∧ x.envelope≤2*D*F*x.radius := by
  by_cases marked : x.hard=true
  · simp [coordinates,select,marked] at selected
  · by_cases near : x.envelope≤2*D*x.arm
    · simp [coordinates,select,marked,near] at selected
    · have inside : x.radius≤x.envelope := by
        by_contra outside
        simp [coordinates,select,marked,near,outside] at selected
      refine ⟨?_,inside,far_radius D F x (lt_of_not_ge near) upper⟩
      simp [coordinates,select,marked,near,inside,max_eq_right small]

structure CachedPrices (n : Nat) where
  arm : Vector ℝ≥0 n
  envelope : Vector ℝ≥0 n
  bottleneck : Vector ℝ≥0 n

/-- Arm quantities are indexed by the attaining hard host; the attainable
envelope seed is indexed by the original site. -/
def siteInput (cache : Table n b) (fixed : Vector ℝ≥0 n) (prices : CachedPrices n) (v : Fin n) : SiteInput :=
  let x := cache.get v
  ⟨x.hard,x.radius,fixed.get v,prices.arm.get x.host,prices.envelope.get v,prices.bottleneck.get x.host⟩

def compile (D : ℝ≥0) (cache : Table n b) (prices : CachedPrices n) : Vector Coordinate n :=
  let fixed := baseTable cache
  Vector.ofFn fun v => coordinates D (siteInput cache fixed prices v)

theorem compile_read (D : ℝ≥0) (cache : Table n b) (prices : CachedPrices n) (v : Fin n) :
    (compile D cache prices).get v = coordinates D (siteInput cache (baseTable cache) prices v) :=
  Vector.getElem_ofFn v.isLt

/-- The cached numerical geometry and the actual envelope maxima determine
the key ratios used by the wide and fine shell compilers. -/
theorem geometry_coordinates (p : OriginalMarks.Prepared es s k) (pos : ∀ i, 0<(es i).cost)
    (hk : 0<k) (d : Nat) (hd : 0<d) (G A multiplier : ℝ≥0) (H₀ : ℝ)
    (scale : ℝ≥0 → ℝ≥0) (ratio : ∀ q, (scale q : ℝ)=(q : ℝ)/(2*H₀)) (large : 512≤H₀)
    (D F h : ℝ≥0) (dl : 1≤D) (fl : 1≤F) (prices : CachedPrices n) (v : Fin n) :
    let g := HardeningPipeline.geometry p pos hk d hd G A multiplier scale
    let cache := NativeRoles.table g
    let u := g.stage.old.label
    let I := hardeningInput (HardeningPipeline.edges es) u k d hd G A multiplier H₀
    let x := siteInput cache (baseTable cache) prices v
    let r := (compile D cache prices).get v
    I.Constants → x.arm+x.base≤x.envelope → x.bottleneck≤x.arm → x.arm≤D*h*x.bottleneck →
    x.envelope≤D*x.arm+D*F*x.radius →
      x.base≤r.g ∧ r.g≤x.radius ∧ r.rStar≤r.X ∧ r.X≤3*x.envelope ∧
      r.X≤(D*h+2)*r.rStar ∧ x.envelope≤2*D*F*r.X := by
  intro g cache u I x r constants seeded low high upper
  have fBound := (geometry_base_bounds p pos hk d hd G A multiplier H₀ scale ratio large v constants).2.2
  have small : x.base≤x.radius := by exact_mod_cast fBound
  have hardF : x.hard=true → x.base=0 := base_hard cache v
  have hardR : x.hard=true → x.radius=0 := NativeDelays.hard_radius_zero g v
  obtain ⟨stemLow,stemHigh⟩ := g_bounds D x small hardF
  obtain ⟨rangeLow,rangeHigh,spanHigh⟩ := span D h x seeded low high
  have envelopeHigh := envelope_X D F dl fl x hardR upper
  have rDef : r=coordinates D x := compile_read D cache prices v
  rw [rDef]
  exact ⟨stemLow,stemHigh,rangeLow,rangeHigh,spanHigh,envelopeHigh⟩

end UndirectedSSSP.NativeShellBudgets
