import NativeDemandWords
import OriginalLocal
import Mathlib.Logic.Equiv.Fin.Basic

/-! Private centers and shoulders for a finite local atom (§7.7). The
numbered local graph accepts the old stub connections with their host walks.
Its physical routes bound both the displacement of a selected word and
the radius paid on leaving its first active center (§8.1). -/

noncomputable section

namespace UndirectedSSSP.NativeLocalCenters

open scoped NNReal
open NativeRoles (Address)
open NativeDemandWords (Request)
open NativeShortestDependencies (radius)
open NativeSelectedPaths (graph)
open OriginalOutput (OriginalWalk IsDistance)
open OriginalSSSP (Edges)
open PathBound (Weighted)
open LocalArms (Uses Price physical)

variable {n m k q : Nat} {s : Fin n} {es : OriginalMarks.Original n m}
  {p : OriginalMarks.Prepared es s k} (g : HardeningPipeline.Geometry es p)

abbrev Point (q : Nat) := Fin q ⊕ Fin q

def center (i : Fin q) : Point q := .inl i
def stub (i : Fin q) : Point q := .inr i

def number (x : Point q) : Fin (q+q) := finSumFinEquiv x

def site (ports : Fin q → Address n) : Point q → Fin n
  | .inl i => (ports i).site
  | .inr i => ((NativeRoles.table g).get (ports i).site).host

def reserve (ports : Fin q → Address n) : Point q → ℝ≥0
  | .inl i => radius g (ports i).site
  | .inr _ => 0

/-- Repeated occurrences and distinct old ports of a common semantic base
retain their individual endpoint labels. -/
structure Occurrence (ports : Fin q → Address n) (factor : ℝ≥0) where
  fromPort : Fin q
  toPort : Fin q
  demand : Request es
  generated : demand.Generated factor (NativeRoles.table g)
  fromRole : ports fromPort = demand.tail
  toRole : ports toPort = demand.head

/-- The price is in physical units before the common clock rescaling. The
constant `K` permits the fixed distortion of inherited defining links. -/
structure Defining (ports : Fin q → Address n) (K : ℝ≥0) where
  fromPort : Fin q
  toPort : Fin q
  cost : ℝ≥0
  physical : ∃ w, OriginalWalk (graph es) (site g ports (stub fromPort))
    (site g ports (stub toPort)) w ∧ w ≤ K*cost

structure Link (ports : Fin q → Address n) (K : ℝ≥0) where
  tail : Point q
  head : Point q
  cost : ℝ≥0
  physical : ∃ w, OriginalWalk (graph es) (site g ports tail) (site g ports head) w ∧ w ≤ K*cost
  leftPaid : reserve g ports tail ≤ cost
  rightPaid : reserve g ports head ≤ cost

variable {g} {ports : Fin q → Address n} {K factor : ℝ≥0}

theorem demand_walk (ε : ℝ) (one : 1 ≤ K) (e : Request es)
    (mem : e.Generated factor (NativeRoles.table g)) :
    (∃ w, OriginalWalk (graph es) e.tail.site e.head.site w ∧
      w ≤ K*NativeDemandWords.support g ε factor e) ∧
    radius g e.tail.site ≤ NativeDemandWords.support g ε factor e ∧
    radius g e.head.site ≤ NativeDemandWords.support g ε factor e := by
  cases e with
  | original ord op =>
    let w := NativeRoleWords.weight es op
    have walk : OriginalWalk (graph es) op.tail.site op.head.site w := by
      simpa only [zero_add] using (OriginalOutput.Walk.snoc (.nil : OriginalWalk (graph es)
        op.tail.site op.tail.site 0) op.original trivial)
    change (∃ z, OriginalWalk (graph es) op.tail.site op.head.site z ∧ z ≤ K*_) ∧ _ ∧ _
    simp only [NativeDemandWords.support, NativeDelays.operation,NativeDelays.row_support,
      NativeRoles.table_read, NativeOldRegistration.Demand.tail,NativeOldRegistration.Demand.head,
      NativeOldRegistration.base]
    change (∃ z, OriginalWalk (graph es) op.tail.site op.head.site z ∧
      z ≤ K*(radius g op.tail.site+w+radius g op.head.site)) ∧ _ ∧ _
    have wt : w ≤ radius g op.tail.site+w+radius g op.head.site :=
      (le_add_of_nonneg_left zero_le).trans (le_add_of_nonneg_right zero_le)
    exact ⟨⟨w,walk,wt.trans (le_mul_of_one_le_left' one)⟩,
      (le_add_of_nonneg_right zero_le).trans (le_add_of_nonneg_right zero_le),le_add_of_nonneg_left zero_le⟩
  | host wake =>
    have arm := (NativeRoles.wake_host g wake mem).2
    have hard : ((NativeRoles.table g).get wake.host).hard = true := by
      simpa only [NativeRoles.table_read] using (NativeRoles.wake_host g wake mem).1
    have zero := NativeDelays.hard_radius_zero g wake.host hard
    simp only [NativeRoles.table_read] at zero
    simp only [NativeOldRegistration.Demand.tail,NativeOldRegistration.Demand.head,
      NativeDemandWords.support,NativeDelays.hook,NativeRoles.table_read]
    change (∃ z, OriginalWalk (graph es) wake.host wake.guest z ∧
      z ≤ K*(radius g wake.guest+radius g wake.guest)) ∧ radius g wake.host ≤ _ ∧ radius g wake.guest ≤ _
    have wt : radius g wake.guest ≤ radius g wake.guest+radius g wake.guest := le_add_of_nonneg_right zero_le
    exact ⟨⟨_,arm,wt.trans (le_mul_of_one_le_left' one)⟩,by change g.stage.radii.label wake.host ≤ _; rw [zero]; exact zero_le,wt⟩

/-- The natural support is paid directly between active centers. -/
def Occurrence.link (one : 1 ≤ K) (ε : ℝ) (e : Occurrence g ports factor) : Link g ports K where
  tail := center e.fromPort
  head := center e.toPort
  cost := NativeDemandWords.support g ε factor e.demand
  physical := by simpa only [center,site,e.fromRole,e.toRole] using (demand_walk ε one e.demand e.generated).1
  leftPaid := by simpa only [center,reserve,e.fromRole] using (demand_walk ε one e.demand e.generated).2.1
  rightPaid := by simpa only [center,reserve,e.toRole] using (demand_walk ε one e.demand e.generated).2.2

/-- A private shoulder is the attained hard-host arm of this port. -/
def shoulder (one : 1 ≤ K) (i : Fin q) : Link g ports K where
  tail := center i
  head := stub i
  cost := radius g (ports i).site
  physical := by
    obtain ⟨_,arm⟩ := NativeRoles.host_sound g (ports i).site
    refine ⟨_,ZeroContraction.reverse_walk arm,?_⟩
    simpa only [NativeRoles.table_read] using (le_mul_of_one_le_left' (a := radius g (ports i).site) one)
  leftPaid := le_rfl
  rightPaid := zero_le

def Defining.link (e : Defining g ports K) : Link g ports K :=
  ⟨stub e.fromPort,stub e.toPort,e.cost,e.physical,zero_le,zero_le⟩

def Link.edge (rate : ℝ≥0) (e : Link g ports K) : OriginalOutput.Edge (Fin (q+q)) ℝ≥0 :=
  ⟨number e.tail, number e.head, rate*e.cost⟩

def edges (rate : ℝ≥0) (rows : List (Link g ports K)) : Edges (q+q) rows.length :=
  ⟨(rows.map (Link.edge rate)).toArray,by simp⟩

@[simp] theorem edges_get (rate : ℝ≥0) (rows : List (Link g ports K)) (i : Fin rows.length) :
    (edges rate rows).get i = (rows[i]).edge rate := by
  change ((rows.map (Link.edge rate)).toArray)[i.val] = _
  simp

def decode (i : Fin (q+q)) : Point q := finSumFinEquiv.symm i

@[simp] theorem decode_number (x : Point q) : decode (number x) = x :=
  finSumFinEquiv.symm_apply_apply x

private theorem edge_bounds (rate : ℝ≥0) (rows : List (Link g ports K)) {u v : Fin (q+q)} {t : ℝ}
    (arc : physical (edges rate rows) u t v) :
    0 ≤ t ∧ (∃ w, OriginalWalk (graph es) (site g ports (decode u)) (site g ports (decode v)) w ∧
      (rate:ℝ)*w ≤ (K:ℝ)*t) ∧
    (rate:ℝ)*reserve g ports (decode u) ≤ t := by
  obtain ⟨i,⟨e,lookup,_,orientation⟩,rfl⟩ := arc
  have same : (edges rate rows).get i = e := Option.some.inj lookup
  subst e
  rw [edges_get] at orientation
  let row := rows[i]
  change (number row.tail = u ∧ number row.head = v) ∨
    (number row.tail = v ∧ number row.head = u) at orientation
  have fare : Price (edges rate rows) i = (rate:ℝ)*(row.cost:ℝ) := by
    rw [Price,edges_get]
    rfl
  obtain ⟨w,path,paid⟩ := row.physical
  have scaled : (rate:ℝ)*(w:ℝ) ≤ (K:ℝ)*((rate:ℝ)*(row.cost:ℝ)) := by
    calc
      (rate:ℝ)*(w:ℝ) ≤ rate*((K:ℝ)*(row.cost:ℝ)) :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast paid) rate.coe_nonneg
      _ = _ := by ring
  rw [fare]
  constructor
  · positivity
  · rcases orientation with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp only [decode_number]
    · exact ⟨⟨w,path,scaled⟩,mul_le_mul_of_nonneg_left (by exact_mod_cast row.leftPaid) rate.coe_nonneg⟩
    · exact ⟨⟨w,ZeroContraction.reverse_walk path,scaled⟩,
        mul_le_mul_of_nonneg_left (by exact_mod_cast row.rightPaid) rate.coe_nonneg⟩

/-- Every planning route, including reverse-only planning constraints,
projects to an original walk and pays the initial center radius on the
first edge. A trivial route needs no shoulder. -/
theorem route (rate : ℝ≥0) (rows : List (Link g ports K)) {u v : Fin (q+q)} {cost : ℝ}
    (path : Weighted (physical (edges rate rows)) u v cost) :
    0 ≤ cost ∧ (∃ w, OriginalWalk (graph es) (site g ports (decode u)) (site g ports (decode v)) w ∧
      (rate:ℝ)*w ≤ (K:ℝ)*cost) ∧
    (u ≠ v → (rate:ℝ)*reserve g ports (decode u) ≤ cost) := by
  induction path with
  | nil x => exact ⟨le_rfl,⟨0,.nil,by simp⟩,fun diff => (diff rfl).elim⟩
  | @cons x y z t rest arc _ ih =>
    obtain ⟨nonneg,⟨w₁,first,price₁⟩,paid⟩ := edge_bounds rate rows arc
    obtain ⟨positive,⟨w₂,last,price₂⟩,_⟩ := ih
    refine ⟨add_nonneg nonneg positive,⟨w₁+w₂,first.append last,?_⟩,
      fun _ => paid.trans (le_add_of_nonneg_right positive)⟩
    simp only [NNReal.coe_add,mul_add]
    exact add_le_add price₁ price₂

private theorem trace_increases (dist : Fin n → ℝ≥0) (ε : ℝ) (pos : ∀ i,0<(es i).cost)
    {x y : Address n} {w a : ℝ≥0} (trace : NativeDemandWords.Trace g dist ε factor x y w a) :
    (w=0 ∧ a=0 ∧ x=y) ∨ NativeDemandWords.potential g dist x < NativeDemandWords.potential g dist y := by
  induction trace with
  | nil => exact .inl ⟨rfl,rfl,rfl⟩
  | snoc e selected _ same ih =>
    have step := NativeDemandWords.advances g dist factor pos selected
    rw [same] at step
    rcases ih with ⟨_,_,rfl⟩ | prior
    · exact .inr step
    · exact .inr (prior.trans step)

section Geometry

variable (p : OriginalMarks.Prepared es s k) (pos : ∀ i, 0 < (es i).cost)
    (hk : 0 < k) (d : Nat) (hd : 0 < d) (G A M : ℝ≥0) (H : ℝ) (scale : ℝ≥0 → ℝ≥0)
local notation "geom" => HardeningPipeline.geometry p pos hk d hd G A M scale

def distortion (d : Nat) (K : ℝ≥0) : ℝ := (12*((2*d:Nat):ℝ))*(5*(K:ℝ)+1)

/-- A selected original subword satisfies the exact distortion premise of
the ordinary local hierarchy for every path through these centers and old
stubs. The input geometry supplies the protected-word bounds. -/
theorem quasigeodesic (large : 1 ≤ H) (ratio : ∀ w, (scale w : ℝ) = (w : ℝ)/(2*H))
    (parameters : (NativeGrouping.hardeningInput (HardeningPipeline.edges es)
      (geom).stage.old.label k d hd G A M H).Constants)
    (dist : Fin n → ℝ≥0) (metric : ∀ v, IsDistance (graph es) s v (dist v))
    (ε : ℝ) (factor rate : ℝ≥0) (rows : List (Link geom ports K))
    {x y : Fin q} {w a : ℝ≥0} (trace : NativeDemandWords.Trace geom dist ε factor (ports x) (ports y) w a)
    {cost : ℝ} (path : Weighted (physical (edges rate rows)) (number (center x)) (number (center y)) cost) :
    (rate:ℝ)*a ≤ distortion d K*cost := by
  obtain ⟨nonneg,⟨δ,walk,physicalPrice⟩,shoulderPrice⟩ := route rate rows path
  simp only [decode_number,site,center] at walk
  rcases trace_increases dist ε pos trace with ⟨_,rfl,_⟩ | strict
  · simp only [NNReal.coe_zero,mul_zero]
    exact mul_nonneg (by unfold distortion; positivity) nonneg
  have different : number (center x) ≠ number (center y) := by
    intro same
    have eq : x = y := Sum.inl.inj (finSumFinEquiv.injective same)
    subst y
    exact lt_irrefl _ strict
  have left := shoulderPrice different
  simp only [decode_number,center,reserve] at left
  obtain ⟨wl,al⟩ := NativeDemandWords.bounds dist ε factor p pos hk d hd G A M H scale
    large ratio parameters metric trace walk
  have wPrice : (rate:ℝ)*(w:ℝ) ≤ 5*((K:ℝ)*cost) := calc
    (rate:ℝ)*(w:ℝ) ≤ rate*(5*(δ:ℝ)) := mul_le_mul_of_nonneg_left (by exact_mod_cast wl) rate.coe_nonneg
    _ = 5*((rate:ℝ)*(δ:ℝ)) := by ring
    _ ≤ _ := by linarith only [physicalPrice]
  let C : ℝ := 12*((2*d:Nat):ℝ)
  have aPrice : (a:ℝ) ≤ C*((w:ℝ)+(radius geom (ports x).site:ℝ)) := by dsimp [C]; exact_mod_cast al
  calc
    (rate:ℝ)*(a:ℝ) ≤ rate*(C*(w+(radius geom (ports x).site:ℝ))) :=
      mul_le_mul_of_nonneg_left aPrice rate.coe_nonneg
    _ = C*((rate:ℝ)*w+rate*(radius geom (ports x).site:ℝ)) := by ring
    _ ≤ C*(5*((K:ℝ)*cost)+cost) := mul_le_mul_of_nonneg_left (add_le_add wPrice left) (by dsimp [C]; positivity)
    _ = _ := by unfold distortion; dsimp [C]; ring

end Geometry
end UndirectedSSSP.NativeLocalCenters
