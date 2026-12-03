import NativeRoles

/-! The working delays and initial backward barriers of the actual directed
operations in Section 7. Support is measured on the original host arms and
physical edge, before scaling the planning metric. -/

noncomputable section

namespace UndirectedSSSP.NativeDelays

open scoped NNReal
open NativeRoles (Address Role SiteData Operation Wake Table)
open OriginalOutput (OriginalWalk)

variable {n m b k : Nat} {s : Fin n} {es : OriginalMarks.Original n m}
variable {p : OriginalMarks.Prepared es s k}
variable {edges : NativeRoles.Edges n m}

def front : Role → Bool
  | .receipt | .sentinel | .early | .earlyClone => true
  | _ => false

def rear : Role → Bool
  | .entry | .late | .lateClone => true
  | _ => false

def lateTail : Role → Bool
  | .late | .lateClone => true
  | _ => false

def earlyTail : Role → Bool
  | .early | .earlyClone => true
  | _ => false

private def part (on : Bool) (r : ℝ) : ℝ := if on then r else 0

private theorem part_nonneg (on : Bool) {r : ℝ} (hr : 0 ≤ r) : 0 ≤ part on r := by
  cases on <;> simp [part,hr]

def sameBody (x y : SiteData n b) : Bool :=
  match x.body,y.body with
  | some i,some j => i == j
  | _,_ => false

def interior (x y : SiteData n b) : Bool := !x.hard && !y.hard && sameBody x y

inductive Kind where
  | interior
  | strong
  | sum
  | guarded
  | hook
  deriving DecidableEq, Repr

structure Profile where
  kind : Kind
  support : ℝ≥0
  work : ℝ
  tailAllowance : ℝ
  headAllowance : ℝ

/-- The initial allowance is the maximum of the working delay and the two
endpoint movement budgets. On interior rows the working delay already pays both. -/
def Profile.barrier (row : Profile) : ℝ := max row.work (max row.tailAllowance row.headAllowance)

theorem Profile.work_le (row : Profile) : row.work ≤ row.barrier := le_max_left _ _

theorem Profile.tail_le (row : Profile) : row.tailAllowance ≤ row.barrier :=
  (le_max_left _ _).trans (le_max_right _ _)

theorem Profile.head_le (row : Profile) : row.headAllowance ≤ row.barrier :=
  (le_max_right _ _).trans (le_max_right _ _)

/-- The endpoint with larger radius supplies the external sub-sum budget.
Equal radii take the first endpoint. -/
def highBudget (x y : SiteData n b) : ℝ≥0 :=
  if x.radius < y.radius then y.budget else x.budget

private def sumAmount (u v : Role) (x y : SiteData n b) (w : ℝ≥0) : ℝ :=
  ((w : ℝ)-(x.radius : ℝ)-(y.radius : ℝ)) + part (lateTail u) x.radius + part (front v) y.radius +
    part (earlyTail u) x.envelope.beta

private def guardedAmount (u v : Role) (x y : SiteData n b) : ℝ :=
  max (highBudget x y : ℝ) (max (part (lateTail u) x.radius) (part (front v) y.radius))

/-- Use the full support inside a body. Otherwise test the strong inequality
first and evaluate the corresponding row of the regular delay table. -/
def row (ε : ℝ) (factor : ℝ≥0) (u v : Role) (x y : SiteData n b) (w : ℝ≥0) : Profile :=
  let support := x.radius+w+y.radius
  let tail := ε*(x.radius : ℝ)
  let head := ε*(y.radius : ℝ)
  if interior x y then ⟨.interior,support,ε*(support : ℝ),tail,head⟩
  else if factor*(x.radius+y.radius) ≤ w then ⟨.strong,support,ε*(w : ℝ),tail,head⟩
  else if x.radius+y.radius ≤ w then ⟨.sum,support,ε*sumAmount u v x y w,tail,head⟩
  else ⟨.guarded,support,ε*guardedAmount u v x y,tail,head⟩

def operation (ε : ℝ) (factor : ℝ≥0) (cache : Table n b) (op : Operation edges) : Profile :=
  row ε factor op.tail.role op.head.role (cache.get op.tail.site) (cache.get op.head.site)
    (edges.get op.id).weight

/-- A host hook has physical length `r_y`, zero host radius, and working
delay `εβ_y`. -/
def hook (ε : ℝ) (cache : Table n b) (wake : Wake n) : Profile :=
  let y := (cache.get wake.guest).radius
  ⟨.hook,y+y,ε*wake.beta,0,ε*(y : ℝ)⟩

theorem row_support (ε : ℝ) (factor : ℝ≥0) (u v : Role) (x y : SiteData n b) (w : ℝ≥0) :
    (row ε factor u v x y w).support = x.radius+w+y.radius := by
  dsimp only [row]
  split
  · rfl
  · split
    · rfl
    · split <;> rfl

theorem row_allowances (ε : ℝ) (factor : ℝ≥0) (u v : Role) (x y : SiteData n b) (w : ℝ≥0) :
    (row ε factor u v x y w).tailAllowance=ε*(x.radius : ℝ) ∧
      (row ε factor u v x y w).headAllowance=ε*(y.radius : ℝ) := by
  dsimp only [row]
  split
  · exact ⟨rfl,rfl⟩
  · split
    · exact ⟨rfl,rfl⟩
    · split <;> exact ⟨rfl,rfl⟩

theorem interior_barrier {ε : ℝ} (ep : 0 ≤ ε) (factor : ℝ≥0) (u v : Role)
    (x y : SiteData n b) (w : ℝ≥0) (inside : interior x y = true) :
    (row ε factor u v x y w).barrier = ε*(x.radius+w+y.radius : ℝ≥0) := by
  have ha : (x.radius : ℝ) ≤ (x.radius+w+y.radius : ℝ≥0) := by
    simp only [NNReal.coe_add]
    linarith [w.coe_nonneg,y.radius.coe_nonneg]
  have hb : (y.radius : ℝ) ≤ (x.radius+w+y.radius : ℝ≥0) := by
    simp only [NNReal.coe_add]
    linarith [w.coe_nonneg,x.radius.coe_nonneg]
  simp only [row,inside,ite_true,Profile.barrier]
  exact max_eq_left ((max_le_iff).mpr ⟨mul_le_mul_of_nonneg_left ha ep,mul_le_mul_of_nonneg_left hb ep⟩)

private theorem radius_le_weight {factor a b w : ℝ≥0} (factorLarge : 1 ≤ factor)
    (strong : factor*(a+b) ≤ w) : a+b ≤ w := by
  have size : a+b ≤ factor*(a+b) := by
    simpa only [one_mul] using (mul_le_mul_of_nonneg_right factorLarge (show 0≤a+b from zero_le))
  exact size.trans strong

private theorem sum_nonneg {u v : Role} {x y : SiteData n b} {w : ℝ≥0}
    (sum : x.radius+y.radius ≤ w) (beta : 0 ≤ x.envelope.beta) : 0 ≤ sumAmount u v x y w := by
  have a : (x.radius : ℝ)+(y.radius : ℝ) ≤ (w : ℝ) := by exact_mod_cast sum
  have ca := part_nonneg (lateTail u) x.radius.coe_nonneg
  have cb := part_nonneg (front v) y.radius.coe_nonneg
  have cc := part_nonneg (earlyTail u) beta
  unfold sumAmount
  linarith

private theorem guarded_nonneg (u v : Role) (x y : SiteData n b) : 0 ≤ guardedAmount u v x y :=
  (highBudget x y).coe_nonneg.trans (le_max_left _ _)

theorem row_work_nonneg {ε : ℝ} (ep : 0 ≤ ε) (factor : ℝ≥0) (u v : Role)
    (x y : SiteData n b) (w : ℝ≥0) (beta : 0 ≤ x.envelope.beta) :
    0 ≤ (row ε factor u v x y w).work := by
  dsimp only [row]
  split
  · exact mul_nonneg ep (x.radius+w+y.radius).coe_nonneg
  · split
    · exact mul_nonneg ep w.coe_nonneg
    · split
      · exact mul_nonneg ep (sum_nonneg ‹_› beta)
      · exact mul_nonneg ep (guarded_nonneg u v x y)

/-- The support estimate uses the actual computed barrier. In the sum case
the support has one excess term and two copies of each endpoint radius. -/
theorem row_support_le {ε : ℝ} (ep : 0 ≤ ε) {factor : ℝ≥0} (factorLarge : 1 ≤ factor)
    (u v : Role) (x y : SiteData n b) (w : ℝ≥0) (beta : 0 ≤ x.envelope.beta) :
    let r := row ε factor u v x y w
    ε*(r.support : ℝ) ≤ 5*r.barrier := by
  let r := row ε factor u v x y w
  have allowanceX : ε*(x.radius : ℝ) ≤ r.barrier := by
    rw [←show r.tailAllowance=ε*(x.radius : ℝ) from (row_allowances ε factor u v x y w).1]
    exact r.tail_le
  have allowanceY : ε*(y.radius : ℝ) ≤ r.barrier := by
    rw [←show r.headAllowance=ε*(y.radius : ℝ) from (row_allowances ε factor u v x y w).2]
    exact r.head_le
  have positive : 0 ≤ r.barrier := (mul_nonneg ep x.radius.coe_nonneg).trans allowanceX
  change ε*(r.support : ℝ) ≤ 5*r.barrier
  rw [show r.support = x.radius+w+y.radius from row_support ε factor u v x y w]
  simp only [NNReal.coe_add]
  by_cases inside : interior x y = true
  · have full : r.barrier = ε*((x.radius : ℝ)+w+y.radius) := by
      simpa only [NNReal.coe_add] using interior_barrier ep factor u v x y w inside
    linarith
  · by_cases strong : factor*(x.radius+y.radius) ≤ w
    · have phys : (x.radius : ℝ)+(y.radius : ℝ) ≤ (w : ℝ) := by
        exact_mod_cast (radius_le_weight factorLarge strong)
      have applied := mul_le_mul_of_nonneg_left phys ep
      have bound : ε*(w : ℝ) ≤ r.barrier := by
        simpa only [r,row,ite_eq_right inside,ite_eq_left strong] using r.work_le
      linarith [mul_add ε (x.radius : ℝ) (y.radius : ℝ),
        mul_add ε ((x.radius : ℝ)+(w : ℝ)) (y.radius : ℝ),mul_add ε (x.radius : ℝ) (w : ℝ)]
    · by_cases sum : x.radius+y.radius ≤ w
      · have a := part_nonneg (lateTail u) x.radius.coe_nonneg
        have b := part_nonneg (front v) y.radius.coe_nonneg
        have c := part_nonneg (earlyTail u) beta
        have use : ε*sumAmount u v x y w ≤ r.barrier := by
          simpa only [r,row,ite_eq_right inside,ite_eq_right strong,ite_eq_left sum] using r.work_le
        have gap : (w : ℝ)-(x.radius : ℝ)-y.radius ≤ sumAmount u v x y w := by
          unfold sumAmount
          linarith
        have paid := (mul_le_mul_of_nonneg_left gap ep).trans use
        simp only [mul_sub] at paid
        simp only [mul_add]
        linarith
      · have phys : (w : ℝ) ≤ (x.radius : ℝ)+y.radius := by
          exact_mod_cast (le_of_not_ge sum)
        have applied := mul_le_mul_of_nonneg_left phys ep
        simp only [mul_add] at applied ⊢
        linarith

theorem hook_support_le (ε : ℝ) (cache : Table n b) (wake : Wake n) :
    let r := hook ε cache wake
    ε*(r.support : ℝ) ≤ 2*r.barrier := by
  have pay := (hook ε cache wake).head_le
  change ε*(↑((cache.get wake.guest).radius+(cache.get wake.guest).radius) : ℝ) ≤ 2*(hook ε cache wake).barrier
  change ε*((cache.get wake.guest).radius : ℝ) ≤ (hook ε cache wake).barrier at pay
  simp only [NNReal.coe_add,mul_add]
  linarith

theorem cached_beta_nonneg (g : HardeningPipeline.Geometry es p) (v : Fin n) :
    0 ≤ ((NativeRoles.table g).get v).envelope.beta := by
  rw [NativeRoles.table_read]
  change 0 ≤ ((BodyEnvelopes.fromGeometry g).values.get v).beta
  cases h : g.owner.get v with
  | none =>
    have zero := congrArg Prod.fst (BodyEnvelopes.fromGeometry_hard g v h)
    change ((BodyEnvelopes.fromGeometry g).values.get v).beta = 0 at zero
    rw [zero]
  | some i =>
    have exact := congrArg Prod.fst (BodyEnvelopes.fromGeometry_soft g v i h)
    change ((BodyEnvelopes.fromGeometry g).values.get v).beta = ExecutableEnvelopes.prefixBudget _ _ at exact
    rw [exact]
    exact ExecutableEnvelopes.prefixBudget_nonneg _ _

theorem hard_radius_zero (g : HardeningPipeline.Geometry es p) (v : Fin n)
    (marked : ((NativeRoles.table g).get v).hard = true) : ((NativeRoles.table g).get v).radius = 0 := by
  have hard : g.stage.hard.get v = true := by simpa only [NativeRoles.table_read] using marked
  have closest := (g.stage.radii.exact v).2 v 0 hard .nil
  have zero := le_antisymm closest (show 0≤g.stage.radii.label v from zero_le)
  simpa only [NativeRoles.table_read] using zero

private theorem operation_arc (op : Operation (HardeningPipeline.edges es)) :
    OriginalMarks.Arc es op.tail.site ((HardeningPipeline.edges es).get op.id).weight op.head.site := by
  obtain ⟨record,found,_,ends⟩ := op.original
  have recordEq : (HardeningPipeline.edges es).get op.id = record := Option.some.inj found
  rw [←recordEq,HardeningPipeline.edges_get] at ends
  exact ⟨op.id,by simp,ends.imp id And.symm⟩

/-- An ordinary contact with a hard site reaches the radius sum even when
the strong threshold fails. -/
theorem hard_contact (g : HardeningPipeline.Geometry es p) (op : Operation (HardeningPipeline.edges es))
    (marked : ((NativeRoles.table g).get op.tail.site).hard=true ∨
      ((NativeRoles.table g).get op.head.site).hard=true) :
    ((NativeRoles.table g).get op.tail.site).radius + ((NativeRoles.table g).get op.head.site).radius ≤
      ((HardeningPipeline.edges es).get op.id).weight := by
  let w := ((HardeningPipeline.edges es).get op.id).weight
  rcases marked with tail | head
  · rw [hard_radius_zero g _ tail,zero_add]
    have withMark : g.stage.hard.get op.tail.site=true := by simpa only [NativeRoles.table_read] using tail
    have short : Hardening.Walk (OriginalMarks.Arc es) op.head.site op.tail.site w := by
      simpa only [Hardening.Length.zero_add] using
        Hardening.Walk.snoc .nil (OriginalMarks.reverse (operation_arc op))
    simpa only [NativeRoles.table_read] using (g.stage.radii.exact op.head.site).2 _ _ withMark short
  · rw [hard_radius_zero g _ head,add_zero]
    have withMark : g.stage.hard.get op.head.site=true := by simpa only [NativeRoles.table_read] using head
    have short : Hardening.Walk (OriginalMarks.Arc es) op.tail.site op.head.site w := by
      simpa only [Hardening.Length.zero_add] using Hardening.Walk.snoc .nil (operation_arc op)
    simpa only [NativeRoles.table_read] using (g.stage.radii.exact op.tail.site).2 _ _ withMark short

theorem operation_guarded (ε : ℝ) (factor : ℝ≥0) (g : HardeningPipeline.Geometry es p)
    (op : Operation (HardeningPipeline.edges es))
    (caseEq : (operation ε factor (NativeRoles.table g) op).kind=.guarded) :
    let x := (NativeRoles.table g).get op.tail.site
    let y := (NativeRoles.table g).get op.head.site
    x.hard=false ∧ y.hard=false ∧ sameBody x y=false ∧
      ((HardeningPipeline.edges es).get op.id).weight < x.radius+y.radius := by
  let x := (NativeRoles.table g).get op.tail.site
  let y := (NativeRoles.table g).get op.head.site
  let w := ((HardeningPipeline.edges es).get op.id).weight
  have outside : ¬interior x y=true ∧ w<x.radius+y.radius := by
    unfold operation row at caseEq
    split at caseEq
    · cases caseEq
    · rename_i exterior
      split at caseEq
      · cases caseEq
      · split at caseEq
        · cases caseEq
        · exact ⟨exterior,lt_of_not_ge ‹_›⟩
  have softX : x.hard=false := by
    cases h : x.hard
    · rfl
    · exact False.elim (not_le_of_gt outside.2 (hard_contact g op (.inl h)))
  have softY : y.hard=false := by
    cases h : y.hard
    · rfl
    · exact False.elim (not_le_of_gt outside.2 (hard_contact g op (.inr h)))
  exact ⟨softX,softY,by simpa [interior,softX,softY] using outside.1,outside.2⟩

theorem geometry_support_le {ε : ℝ} (ep : 0 ≤ ε) {factor : ℝ≥0} (factorLarge : 1 ≤ factor)
    (g : HardeningPipeline.Geometry es p) (op : Operation (HardeningPipeline.edges es)) :
    let r := operation ε factor (NativeRoles.table g) op
    ε*(r.support : ℝ) ≤ 5*r.barrier :=
  row_support_le ep factorLarge _ _ _ _ _ (cached_beta_nonneg g op.tail.site)

theorem geometry_support_factor {ε : ℝ} (ep : 0 < ε) {factor : ℝ≥0} (factorLarge : 1 ≤ factor)
    (g : HardeningPipeline.Geometry es p) (op : Operation (HardeningPipeline.edges es)) :
    let r := operation ε factor (NativeRoles.table g) op
    (r.support : ℝ) ≤ (5/ε)*r.barrier := by
  let r := operation ε factor (NativeRoles.table g) op
  change (r.support : ℝ) ≤ (5/ε)*r.barrier
  rw [div_mul_eq_mul_div]
  exact (le_div_iff₀ ep).mpr (by simpa only [mul_comm ε] using geometry_support_le ep.le factorLarge g op)

/-- The two host arms and original ID are an attained support walk between
the actual host sites. -/
theorem operation_support_walk (ε : ℝ) (factor : ℝ≥0) (g : HardeningPipeline.Geometry es p)
    (op : Operation (HardeningPipeline.edges es)) :
    let cache := NativeRoles.table g
    OriginalWalk (OriginalRows.graph (HardeningPipeline.edges es)) (cache.get op.tail.site).host
      (cache.get op.head.site).host (operation ε factor cache op).support := by
  let cache := NativeRoles.table g
  let r := operation ε factor cache op
  change OriginalWalk _ (cache.get op.tail.site).host (cache.get op.head.site).host r.support
  have a := (NativeRoles.host_sound g op.tail.site).2
  have b := (NativeRoles.host_sound g op.head.site).2
  rw [show r.support = (cache.get op.tail.site).radius + ((HardeningPipeline.edges es).get op.id).weight +
    (cache.get op.head.site).radius from row_support ..]
  exact (OriginalOutput.Walk.snoc a op.original trivial).append (ZeroContraction.reverse_walk b)

private theorem wake_beta {cache : Table n b} {wake : Wake n} (mem : wake∈NativeRoles.wakes cache) :
    wake.beta=(cache.get wake.guest).envelope.beta := by
  obtain ⟨v,_,found⟩ := List.mem_filterMap.mp mem
  dsimp only at found
  split at found
  · contradiction
  · cases Option.some.inj found
    rfl

theorem hook_work_nonneg {ε : ℝ} (ep : 0 ≤ ε) (g : HardeningPipeline.Geometry es p)
    {wake : Wake n} (mem : wake∈NativeRoles.wakes (NativeRoles.table g)) :
    0 ≤ (hook ε (NativeRoles.table g) wake).work := by
  change 0 ≤ ε*wake.beta
  rw [wake_beta mem]
  exact mul_nonneg ep (cached_beta_nonneg g wake.guest)

theorem hook_support_walk (ε : ℝ) (g : HardeningPipeline.Geometry es p)
    {wake : Wake n} (mem : wake∈NativeRoles.wakes (NativeRoles.table g)) :
    OriginalWalk (OriginalRows.graph (HardeningPipeline.edges es)) wake.host wake.host
      (hook ε (NativeRoles.table g) wake).support := by
  have walk := (NativeRoles.wake_host g wake mem).2
  simpa only [hook,NativeRoles.table_read] using walk.append (ZeroContraction.reverse_walk walk)

private theorem tail_kind (u : Role) (entry : u≠.entry) (back : front u=false) :
    u=.hard ∨ lateTail u=true := by
  cases u <;> simp_all [front,lateTail]

private theorem head_kind (v : Role) (forward : rear v=false) :
    v=.hard ∨ front v=true := by
  cases v <;> simp_all [front,rear]

/-- A working delay already covers a late tail and a front head. A hard
address's allowance is zero. Incoming physical slots are only interior tails. -/
theorem row_protected {ε : ℝ} (ep : 0 ≤ ε) {factor : ℝ≥0} (factorLarge : 1 ≤ factor)
    (u v : Role) (x y : SiteData n b) (w : ℝ≥0) (beta : 0 ≤ x.envelope.beta)
    (hardU : u=.hard → x.radius=0) (hardV : v=.hard → y.radius=0)
    (tailOK : interior x y=true ∨ u≠.entry) :
    let r := row ε factor u v x y w
    (front u=false → r.tailAllowance ≤ r.work) ∧ (rear v=false → r.headAllowance ≤ r.work) := by
  let r := row ε factor u v x y w
  have allowed := row_allowances ε factor u v x y w
  change (front u=false → r.tailAllowance ≤ r.work) ∧ (rear v=false → r.headAllowance ≤ r.work)
  have pay (amount : ℝ) (exactWork : r.work=ε*amount)
      (a : front u=false → (x.radius : ℝ) ≤ amount)
      (b : rear v=false → (y.radius : ℝ) ≤ amount) :
      (front u=false → r.tailAllowance ≤ r.work) ∧ (rear v=false → r.headAllowance ≤ r.work) := by
    refine ⟨fun h => ?_,fun h => ?_⟩
    · rw [exactWork,show r.tailAllowance=ε*(x.radius : ℝ) from allowed.1]
      exact mul_le_mul_of_nonneg_left (a h) ep
    · rw [exactWork,show r.headAllowance=ε*(y.radius : ℝ) from allowed.2]
      exact mul_le_mul_of_nonneg_left (b h) ep
  by_cases inside : interior x y=true
  · apply pay (↑(x.radius+w+y.radius) : ℝ) (by simp [r,row,inside])
    · intro _
      simp only [NNReal.coe_add]
      linarith [w.coe_nonneg,y.radius.coe_nonneg]
    · intro _
      simp only [NNReal.coe_add]
      linarith [w.coe_nonneg,x.radius.coe_nonneg]
  · have entry := tailOK.resolve_left inside
    by_cases strong : factor*(x.radius+y.radius) ≤ w
    · have phys : (x.radius : ℝ)+(y.radius : ℝ) ≤ (w : ℝ) := by
        exact_mod_cast (radius_le_weight factorLarge strong)
      apply pay w (by simp [r,row,inside,strong])
      · intro _
        linarith [y.radius.coe_nonneg]
      · intro _
        linarith [x.radius.coe_nonneg]
    · by_cases sum : x.radius+y.radius ≤ w
      · have phys : (x.radius : ℝ)+(y.radius : ℝ) ≤ (w : ℝ) := by exact_mod_cast sum
        have ca := part_nonneg (lateTail u) x.radius.coe_nonneg
        have cb := part_nonneg (front v) y.radius.coe_nonneg
        have cc := part_nonneg (earlyTail u) beta
        apply pay (sumAmount u v x y w) (by simp [r,row,inside,strong,sum])
        · intro ruledOut
          rcases tail_kind u entry ruledOut with hard | late
          · rw [hardU hard,NNReal.coe_zero]
            exact sum_nonneg sum beta
          · unfold sumAmount
            rw [show part (lateTail u) (x.radius : ℝ) = x.radius by simp [part,late]]
            linarith
        · intro ruledOut
          rcases head_kind v ruledOut with hard | early
          · rw [hardV hard,NNReal.coe_zero]
            exact sum_nonneg sum beta
          · unfold sumAmount
            rw [show part (front v) (y.radius : ℝ) = y.radius by simp [part,early]]
            linarith
      · apply pay (guardedAmount u v x y) (by simp [r,row,inside,strong,sum])
        · intro ruledOut
          rcases tail_kind u entry ruledOut with hard | late
          · rw [hardU hard,NNReal.coe_zero]
            exact guarded_nonneg u v x y
          · have pay := (le_max_left (part (lateTail u) x.radius) (part (front v) y.radius)).trans
              (le_max_right (highBudget x y : ℝ) _)
            simpa only [guardedAmount,part,late,ite_true] using pay
        · intro ruledOut
          rcases head_kind v ruledOut with hard | early
          · rw [hardV hard,NNReal.coe_zero]
            exact guarded_nonneg u v x y
          · have pay := (le_max_right (part (lateTail u) x.radius) (part (front v) y.radius)).trans
              (le_max_right (highBudget x y : ℝ) _)
            simpa only [guardedAmount,part,early,ite_true] using pay

private theorem scattered_source (edges : NativeRoles.Edges n m) (i : Fin m) (x y : Fin n)
    (inc : OriginalOutput.Incident (OriginalRows.graph edges) i x (edges.get i).weight y)
    (src : List (NativeRoles.Source n)) (dst : List NativeRoles.Target) {op : Operation edges}
    (mem : op∈src.flatMap (fun a => dst.map (NativeRoles.attach edges i x y inc a))) :
    ∃ source∈src, op.tail=⟨x,source.role⟩ ∧ op.head.site=y := by
  obtain ⟨a,here,chosen⟩ := List.mem_flatMap.mp mem
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp chosen
  exact ⟨a,here,rfl,rfl⟩

private theorem external_source_not_entry (cache : Table n b) (factor : ℝ≥0) (x y : Fin n) (w : ℝ≥0)
    (src : NativeRoles.Source n) (mem : src∈NativeRoles.externalSources cache factor x y w) :
    src.role≠.entry := by
  unfold NativeRoles.externalSources at mem
  split at mem
  · obtain rfl := List.mem_singleton.mp mem
    intro bad
    cases bad
  · split at mem
    · simp only [List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl | rfl | rfl | rfl <;> intro bad <;> cases bad
    · simp only [List.append_nil,List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl | rfl <;> intro bad <;> cases bad

private theorem directed_tail (cache : Table n b) (factor : ℝ≥0) (i : Fin m) (x y : Fin n)
    (inc : OriginalOutput.Incident (OriginalRows.graph edges) i x (edges.get i).weight y)
    {op : Operation edges} (mem : op∈NativeRoles.directed edges cache factor i x y inc) :
    interior (cache.get op.tail.site) (cache.get op.head.site)=true ∨ op.tail.role≠.entry := by
  unfold NativeRoles.directed at mem
  split at mem
  · rename_i inside
    have body : interior (cache.get x) (cache.get y)=true := inside
    rcases List.mem_append.mp mem with pass | send
    · obtain ⟨a,_,tail,head⟩ := scattered_source edges i x y inc _ _ pass
      exact .inl (by simpa only [tail,head] using body)
    · obtain ⟨a,_,tail,head⟩ := scattered_source edges i x y inc _ _ send
      exact .inl (by simpa only [tail,head] using body)
  · obtain ⟨a,ha,tail,_⟩ := scattered_source edges i x y inc _ _ mem
    exact .inr (by simpa only [tail] using external_source_not_entry cache factor x y _ a ha)

private theorem operation_tail (cache : Table n b) (factor : ℝ≥0)
    {op : Operation edges} (mem : op∈NativeRoles.operations edges cache factor) :
    interior (cache.get op.tail.site) (cache.get op.head.site)=true ∨ op.tail.role≠.entry := by
  have here := (NativeRoles.operations_roles cache factor mem).2.2
  rcases List.mem_append.mp here with fwd | rev
  · exact directed_tail cache factor op.id _ _ _ fwd
  · exact directed_tail cache factor op.id _ _ _ rev

private theorem hard_ticket {cache : Table n b} {a : Address n} (mem : a∈NativeRoles.tickets cache)
    (r : a.role=.hard) : (cache.get a.site).hard=true := by
  obtain ⟨x,u⟩ := a
  change u = .hard at r
  subst u
  have available := (NativeRoles.ticket_iff cache x .hard).mp mem
  cases h : (cache.get x).hard <;> simp_all [NativeRoles.available]

theorem operation_protected {ε : ℝ} (ep : 0 ≤ ε) {factor : ℝ≥0} (factorLarge : 1 ≤ factor)
    (g : HardeningPipeline.Geometry es p) {op : Operation (HardeningPipeline.edges es)}
    (mem : op∈NativeRoles.operations (HardeningPipeline.edges es) (NativeRoles.table g) factor) :
    let r := operation ε factor (NativeRoles.table g) op
    (front op.tail.role=false → r.tailAllowance ≤ r.work) ∧
      (rear op.head.role=false → r.headAllowance ≤ r.work) := by
  obtain ⟨tail,head,_⟩ := NativeRoles.operations_roles (NativeRoles.table g) factor mem
  exact row_protected ep factorLarge _ _ _ _ _ (cached_beta_nonneg g op.tail.site)
    (fun hard => hard_radius_zero g _ (hard_ticket tail hard))
    (fun hard => hard_radius_zero g _ (hard_ticket head hard))
    (operation_tail (NativeRoles.table g) factor mem)

inductive Adjustment where
  | unchanged
  | frontTail
  | rearHead
  deriving DecidableEq, Repr

/-- Choose an endpoint for a legal same-root backward barrier. The caller
supplies that pair's native least-common-ancestor unit. -/
def Profile.choose (r : Profile) (previous : ℝ) : Adjustment :=
  if previous ≤ r.work then .unchanged
  else if previous ≤ r.tailAllowance then .frontTail else .rearHead

def Adjustment.allowed (r : Profile) (previous : ℝ) (tail head : Role) : Adjustment → Prop
  | .unchanged => previous ≤ r.work
  | .frontTail => front tail=true ∧ previous ≤ r.tailAllowance
  | .rearHead => rear head=true ∧ previous ≤ r.headAllowance

theorem Profile.choose_allowed (r : Profile) (previous : ℝ) (tail head : Role)
    (legal : previous ≤ r.barrier)
    (tailSafe : front tail=false → r.tailAllowance ≤ r.work)
    (headSafe : rear head=false → r.headAllowance ≤ r.work) :
    (r.choose previous).allowed r previous tail head := by
  unfold Profile.choose
  split
  · exact ‹previous ≤ r.work›
  · rename_i late
    split
    · rename_i fits
      refine ⟨?_,fits⟩
      cases test : front tail
      · exact False.elim (late (fits.trans (tailSafe test)))
      · rfl
    · rename_i noTail
      have either : previous ≤ max r.tailAllowance r.headAllowance := (le_max_iff.mp legal).resolve_left late
      have bound : previous ≤ r.headAllowance := (le_max_iff.mp either).resolve_left noTail
      refine ⟨?_,bound⟩
      cases test : rear head
      · exact False.elim (late (bound.trans (headSafe test)))
      · rfl

theorem operation_adjustment {ε : ℝ} (ep : 0 ≤ ε) {factor : ℝ≥0} (factorLarge : 1 ≤ factor)
    (g : HardeningPipeline.Geometry es p) {op : Operation (HardeningPipeline.edges es)}
    (mem : op∈NativeRoles.operations (HardeningPipeline.edges es) (NativeRoles.table g) factor)
    (previous : ℝ) (legal : previous ≤ (operation ε factor (NativeRoles.table g) op).barrier) :
    let r := operation ε factor (NativeRoles.table g) op
    (r.choose previous).allowed r previous op.tail.role op.head.role :=
  let protects := operation_protected ep factorLarge g mem
  Profile.choose_allowed _ previous _ _ legal protects.1 protects.2

theorem hook_adjustment {ε : ℝ} (ep : 0 ≤ ε) (g : HardeningPipeline.Geometry es p)
    {wake : Wake n} (mem : wake∈NativeRoles.wakes (NativeRoles.table g)) (previous : ℝ)
    (legal : previous ≤ (hook ε (NativeRoles.table g) wake).barrier) :
    let r := hook ε (NativeRoles.table g) wake
    (r.choose previous).allowed r previous .hard .late := by
  let r := hook ε (NativeRoles.table g) wake
  apply Profile.choose_allowed r previous .hard .late legal
  · intro _
    exact hook_work_nonneg ep g mem
  · simp [rear]

/-- A single common downscaling makes the physical support fit within the
initial barrier whenever the scale pays the uniform support factor. -/
theorem Profile.scaled_support {ε D : ℝ} (ep : 0 < ε) (down : 0 < D) (size : 5 ≤ ε*D)
    (r : Profile) (support : ε*(r.support : ℝ) ≤ 5*r.barrier) :
    (r.support : ℝ)/D ≤ r.barrier := by
  have barrier : 0 ≤ r.barrier := by nlinarith [r.support.coe_nonneg, mul_nonneg ep.le r.support.coe_nonneg]
  apply (div_le_iff₀ down).2
  apply (mul_le_mul_iff_right₀ ep).mp
  calc
    ε*(r.support : ℝ) ≤ 5*r.barrier := support
    _ ≤ (ε*D)*r.barrier := mul_le_mul_of_nonneg_right size barrier
    _ = ε*(r.barrier*D) := by ring

structure TimedOperation (edges : NativeRoles.Edges n m) where
  command : Operation edges
  timing : Profile

structure TimedWake (n : Nat) where
  command : Wake n
  timing : Profile

structure Schedule (edges : NativeRoles.Edges n m) (b : Nat) where
  cache : Table n b
  operations : List (TimedOperation edges)
  wakes : List (TimedWake n)

/-- Cache geometry once, attach timings to the actual original operations,
and retain the independently registered host hooks. -/
def compile (ε : ℝ) (factor : ℝ≥0) (g : HardeningPipeline.Geometry es p) :
    Schedule (HardeningPipeline.edges es) g.bodyCount :=
  let cache := NativeRoles.table g
  let commands := NativeRoles.operations (HardeningPipeline.edges es) cache factor
  ⟨cache,commands.map (fun op => ⟨op,operation ε factor cache op⟩),
    (NativeRoles.wakes cache).map (fun wake => ⟨wake,hook ε cache wake⟩)⟩

theorem compile_size (ε : ℝ) (factor : ℝ≥0) (g : HardeningPipeline.Geometry es p) :
    (compile ε factor g).operations.length + (compile ε factor g).wakes.length ≤ 64*m+n := by
  simp only [compile,List.length_map]
  exact Nat.add_le_add (NativeRoles.operations_size _ _) (NativeRoles.wakes_size _)

theorem compile_operation {ε : ℝ} (ep : 0 ≤ ε) {factor : ℝ≥0} (factorLarge : 1 ≤ factor)
    (g : HardeningPipeline.Geometry es p) {r : TimedOperation (HardeningPipeline.edges es)}
    (mem : r∈(compile ε factor g).operations) :
    r.command.tail∈NativeRoles.tickets (compile ε factor g).cache ∧
    r.command.head∈NativeRoles.tickets (compile ε factor g).cache ∧
    ε*(r.timing.support : ℝ) ≤ 5*r.timing.barrier ∧
    ∀ {old : ℝ}, old ≤ r.timing.barrier →
      (r.timing.choose old).allowed r.timing old r.command.tail.role r.command.head.role := by
  obtain ⟨op,found,rfl⟩ := List.mem_map.mp mem
  obtain ⟨tail,head,_⟩ := NativeRoles.operations_roles (NativeRoles.table g) factor found
  exact ⟨tail,head,geometry_support_le ep factorLarge g op,
    fun {old} legal => operation_adjustment ep factorLarge g found old legal⟩

theorem compile_wake {ε : ℝ} (ep : 0 ≤ ε) {factor : ℝ≥0} (g : HardeningPipeline.Geometry es p)
    {r : TimedWake n} (mem : r∈(compile ε factor g).wakes) :
    ε*(r.timing.support : ℝ) ≤ 2*r.timing.barrier ∧
    ∀ {old : ℝ}, old ≤ r.timing.barrier → (r.timing.choose old).allowed r.timing old .hard .late := by
  obtain ⟨wake,found,rfl⟩ := List.mem_map.mp mem
  exact ⟨hook_support_le ε (NativeRoles.table g) wake,fun {old} legal => hook_adjustment ep g found old legal⟩

end UndirectedSSSP.NativeDelays
