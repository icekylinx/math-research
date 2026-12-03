import RadialAttenuation
import NativeGeometryFacts
import NativeRadialSCC

/-! The actual radial rows obey the body separation needed for directed
attenuation. A soft crossing can only enter the lower ranked body. -/
namespace UndirectedSSSP.NativeRadialAttenuation

open scoped NNReal
open Bottleneck (Path)
open NativeGrouping (hardeningInput number)
open NativeRadialEnvelope (Directed Link Parameters SupportWalk links eligible_iff physical_from_original)
open RadialAttenuation (siteRadius path_link_growth)
open OriginalOutput (Incident)

variable {n m k : Nat} {s : Fin n} {es : OriginalMarks.Original n m}
variable (p : OriginalMarks.Prepared es s k) (pos : ∀ i,0<(es i).cost)
  (hk : 0<k) (d : Nat) (hd : 0<d) (G A M : ℝ≥0) (H₀ : ℝ)
  (scale : ℝ≥0 → ℝ≥0)

noncomputable section

set_option quotPrecheck false
set_option maxHeartbeats 2000000

local notation "g" => HardeningPipeline.geometry p pos hk d hd G A M scale
local notation "u" => (g).stage.old.label
local notation "rad" => (g).stage.radii.label
local notation "I" => hardeningInput (HardeningPipeline.edges es) u k d hd G A M H₀
local notation "Q" => HardeningPipeline.marked u (OriginalMarks.selected p)

include H₀

omit H₀ in
private theorem read_radius (v : Fin n) : siteRadius g v=rad v := by
  rw [siteRadius,NativeRoles.table_read]

omit H₀ in
private def ranked (prices values : Fin n → ℝ≥0) (i : Nat) : ℝ≥0 :=
  if h : i<n then values ((NativeGrouping.order prices).symm ⟨i,h⟩) else 0

omit H₀ in
private theorem ranked_read (prices values : Fin n → ℝ≥0) (v : Fin n) :
    ranked prices values (number prices v)=values v := by
  rw [ranked,dite_eq_left (NativeGrouping.number_bound prices v)]
  exact congrArg values ((NativeGrouping.order prices).symm_apply_apply v)

private theorem whole_body (cn : (I).Constants) (params : Parameters) (strong : params.strong≤G)
    {id : Fin m} {x y : Fin n} {w : ℝ≥0}
    (edge : Incident (OriginalRows.graph (HardeningPipeline.edges es)) id x w y)
    (weak : w<params.strong*(siteRadius g x+siteRadius g y))
    (sx : (g).stage.hard.get x=false) (sy : (g).stage.hard.get y=false)
    (ordered : NativeGrouping.before u x y=true) {j : Fin (g).bodyCount}
    (low : (g).owner.get x=some j) (cross : (g).owner.get y≠some j)
    (z : Fin n) (member : (g).owner.get z=some j) : (I).κ*(I).M*(siteRadius g z : ℝ)<siteRadius g y := by
  obtain ⟨flags,old,nearest⟩ := HardeningPipeline.run_exact p pos hk d hd G A M H₀
  change ∀ v,(g).stage.hard.get v=true ↔ (I).hard Q (number u v) at flags
  let R := ranked u rad
  have reads (v : Fin n) : R (number u v)=rad v := ranked_read u rad v
  have allOld : ∀ v<(I).n, RealGroupingGuard.Nearest (I).edges Q v ((I).oldPrice v) := by
    intro v hv
    obtain ⟨z,rfl⟩ := NativeGrouping.number_surjective_below u hv
    rw [NativeGrouping.oldPrice_number]
    exact old z
  have allR : ∀ v<(I).n, RealGroupingGuard.Nearest (I).edges ((I).hard Q) v (R v) := by
    intro v hv
    obtain ⟨z,rfl⟩ := NativeGrouping.number_surjective_below u hv
    rw [reads]
    exact nearest z
  have candidate : RealGroupingGuard.Candidate (I).oldPrice (I).G (number u x) w (number u y) := by
    unfold RealGroupingGuard.Candidate
    rw [NativeGrouping.oldPrice_number,NativeGrouping.oldPrice_number]
    refine ⟨NativeGeometryWords.old_pos p pos hk d hd G A M H₀ scale _ sx,
      NativeGeometryWords.old_pos p pos hk d hd G A M H₀ scale _ sy,?_⟩
    have rx := NativeGeometryWords.radius_le_old p pos hk d hd G A M H₀ scale x
    have ry := NativeGeometryWords.radius_le_old p pos hk d hd G A M H₀ scale y
    rw [read_radius p pos hk d hd G A M scale x,read_radius p pos hk d hd G A M scale y] at weak
    have wR : (w:ℝ)<(params.strong:ℝ)*((rad x:ℝ)+rad y) := by exact_mod_cast weak
    have maxX : (rad x:ℝ)≤max (u x:ℝ) (u y:ℝ) :=
      (show (rad x:ℝ)≤u x from rx).trans (le_max_left _ _)
    have maxY : (rad y:ℝ)≤max (u x:ℝ) (u y:ℝ) :=
      (show (rad y:ℝ)≤u y from ry).trans (le_max_right _ _)
    have posG : (0:ℝ)≤G := G.coe_nonneg
    have strongR : (params.strong:ℝ)≤G := strong
    have fees := mul_le_mul strongR (add_le_add maxX maxY) (add_nonneg (rad x).coe_nonneg (rad y).coe_nonneg) posG
    have total := mul_nonneg posG ((u x).coe_nonneg.trans (le_max_left (u x:ℝ) (u y:ℝ)))
    change (w:ℝ)≤4*(G:ℝ)*max (u x:ℝ) (u y:ℝ)
    linarith
  have rankedEdge := (HardeningPipeline.arc_ranked (k:=k) es u d hd G A M H₀ x y w).mpr
    (NativeGeometryWords.arc_of_incidence edge)
  have softX : ¬(I).hard Q (number u x) := by rw [←flags x,sx]; decide
  have softY : ¬(I).hard Q (number u y) := by rw [←flags y,sy]; decide
  have rank : number u x<number u y := by
    rw [←(NativeGrouping.embedding u).compares x y] at ordered
    exact of_decide_eq_true ordered
  have off : number u y∉(I).body Q (number u x) := fun h => cross
    ((HardeningPipeline.geometry_body p pos hk d hd G A M H₀ scale x y j low).mpr h)
  have on : number u z∈(I).body Q (number u x) :=
    (HardeningPipeline.geometry_body p pos hk d hd G A M H₀ scale x z j low).mp member
  obtain ⟨_,_,_,_,_,_,_,whole,_,_⟩ := (I).guarded_physical_edge (r:=R) cn
    (NativeGrouping.hardening_stable (HardeningPipeline.edges es) u k d hd G A M H₀)
    allOld allR rankedEdge candidate softX softY rank off
  have separated := whole _ on
  rw [reads,reads] at separated
  simpa only [read_radius p pos hk d hd G A M scale] using separated

private theorem soft_if_owner (v : Fin n) {j : Fin (g).bodyCount} (owner : (g).owner.get v=some j) :
    (g).stage.hard.get v=false := by
  cases h : (g).stage.hard.get v with
  | false => rfl
  | true =>
    have none := (NativeGeometryWords.owners_exact p pos hk d hd G A M H₀ scale v).mpr h
    rw [owner] at none
    contradiction

private theorem shrinking (cn : (I).Constants) (large : 2≤H₀) (params : Parameters)
    (one : 1≤params.comparable) (scaleCap : (params.comparable:ℝ)≤H₀) (strong : params.strong≤G)
    (detours : Vector ℝ≥0 m) {e : Link n m} (member : e∈links (HardeningPipeline.edges es) (NativeRoles.table g) params detours)
    (j : Fin (g).bodyCount) (headOwner : (g).owner.get e.head=some j) (different : (g).owner.get e.tail≠some j)
    (z : Fin n) (same : (g).owner.get z=some j) : siteRadius g z≤siteRadius g e.tail/2 := by
  have lowHead := soft_if_owner p pos hk d hd G A M H₀ scale _ headOwner
  have lowTail : (g).stage.hard.get e.tail=false := by
    simpa only [NativeRoles.table_read] using
      NativeRadialEnvelope.hard_terminal (HardeningPipeline.edges es) (NativeRoles.table g) params detours member
  obtain ⟨i,atTail⟩ := NativeGeometryWords.owner_of_soft p pos hk d hd G A M H₀ scale _ lowTail
  have apart : e.tail≠e.head := fun eq => different (eq ▸ headOwner)
  have total : NativeGrouping.before u e.tail e.head=true ∨ NativeGrouping.before u e.head e.tail=true := by
    rcases lt_trichotomy (u e.tail) (u e.head) with less | eq | more
    · exact .inl ((NativeGrouping.before_eq_true u _ _).mpr (.inl less))
    · rcases lt_or_gt_of_ne apart with earlier | later
      · exact .inl ((NativeGrouping.before_eq_true u _ _).mpr (.inr ⟨eq,earlier⟩))
      · exact .inr ((NativeGrouping.before_eq_true u _ _).mpr (.inr ⟨eq.symm,later⟩))
    · exact .inr ((NativeGrouping.before_eq_true u _ _).mpr (.inl more))
  rcases List.mem_append.mp member with physical | virtual
  · obtain ⟨dart,_,found⟩ := List.mem_filterMap.mp physical
    obtain ⟨_,inc,_,accept⟩ := physical_from_original _ _ _ _ _ found
    have weak : _ < params.strong*(siteRadius g e.tail+siteRadius g e.head) :=
      ((eligible_iff _ _ _ _ _ _).mp accept).2.2.1
    rcases total with wrong | descent
    · have off : (g).owner.get e.head≠some i := fun eq => different (atTail.trans eq.symm |>.trans headOwner)
      have sep := whole_body p pos hk d hd G A M H₀ scale cn params strong inc weak lowTail lowHead wrong atTail off _ atTail
      have grow := path_link_growth g params one detours (e:=e) member
      have growR : (siteRadius g e.head:ℝ)≤(params.comparable:ℝ)*siteRadius g e.tail := by exact_mod_cast grow
      have comp : (params.comparable:ℝ)≤(I).κ*(I).M := scaleCap.trans cn.slack.le
      have cap := mul_le_mul_of_nonneg_right comp (siteRadius g e.tail).coe_nonneg
      exact False.elim (not_lt_of_ge (growR.trans cap) sep)
    · have weak' : ((HardeningPipeline.edges es).get dart.1).weight <
          params.strong*(siteRadius g e.head+siteRadius g e.tail) := by
        simpa only [add_comm (siteRadius g e.head)] using weak
      have sep := whole_body p pos hk d hd G A M H₀ scale cn params strong inc.reverse weak' lowHead lowTail descent headOwner different z same
      have factor : (2:ℝ)≤(I).κ*(I).M := large.trans cn.slack.le
      have pay := (mul_le_mul_of_nonneg_right factor (siteRadius g z).coe_nonneg).trans sep.le
      rw [le_div_iff₀ (by norm_num : (0:ℝ≥0)<2)]
      exact_mod_cast (show (siteRadius g z:ℝ)*2≤siteRadius g e.tail from by simpa [mul_comm] using pay)
  · obtain ⟨v,_,found⟩ := List.mem_filterMap.mp virtual
    have hard := (NativeRadialEnvelope.consult_to_hard g v found).2
    rw [hard] at lowHead
    contradiction

theorem geometry (cn : (I).Constants) (large : 2≤H₀) (params : Parameters)
    (one : 1≤params.comparable) (scaleCap : (params.comparable:ℝ)≤H₀) (strong : params.strong≤G)
    (detours : Vector ℝ≥0 m) :
    RadialAttenuation.Geometry (links (HardeningPipeline.edges es) (NativeRoles.table g) params detours)
      (g).owner.get (siteRadius g) (2*d) params.comparable (max 2 (params.strong+1)) := by
  refine ⟨one,?_,?_,?_,fun _ h => RadialAttenuation.path_link_price g params detours h,
    fun _ h => path_link_growth g params one detours h,
    fun _ h => shrinking p pos hk d hd G A M H₀ scale cn large params one scaleCap strong detours h⟩
  · exact fun j => (HardeningPipeline.geometry_body_size p pos hk d hd G A M H₀ scale j).le
  · intro e he
    apply NativeGeometryWords.owner_of_soft p pos hk d hd G A M H₀ scale e.tail
    simpa only [NativeRoles.table_read] using
      NativeRadialEnvelope.hard_terminal (HardeningPipeline.edges es) (NativeRoles.table g) params detours he
  · intro v none
    exact NativeRadialEnvelope.hard_radius g v
      ((NativeGeometryWords.owners_exact p pos hk d hd G A M H₀ scale v).mp none)

theorem attenuation (cn : (I).Constants) (large : 2≤H₀) (params : Parameters)
    (one : 1≤params.comparable) (scaleCap : (params.comparable:ℝ)≤H₀) (strong : params.strong≤G)
    (detours : Vector ℝ≥0 m) {x y : Fin n}
    (route : Path (Directed (links (HardeningPipeline.edges es) (NativeRoles.table g) params detours)) x y) :
    ∃ cost, SupportWalk (links (HardeningPipeline.edges es) (NativeRoles.table g) params detours) x y cost ∧
      cost ≤ (4*max 2 (params.strong+1)*((2*d:Nat):ℝ≥0)*params.comparable^(2*d))*siteRadius g x :=
  RadialAttenuation.attenuation (geometry p pos hk d hd G A M H₀ scale cn large params one scaleCap strong detours) route

def pathFactor (d : Nat) (params : Parameters) : ℝ≥0 :=
  4*max 2 (params.strong+1)*((2*d:Nat):ℝ≥0)*params.comparable^(2*d)

/-- Native hardening, the counted SCC sweep, and the actual budget compiler
discharge the base and attenuation inequalities. The remaining numeric
input is the witnessed arm and radial auxiliary tables. -/
theorem stems_checked (cn : (I).Constants) (large : 512≤H₀)
    (ratio : ∀ q, (scale q : ℝ)=(q : ℝ)/(2*H₀)) (params : Parameters)
    (one : 1≤params.comparable) (scaleCap : (params.comparable:ℝ)≤H₀) (strong : params.strong≤G)
    (detours : Vector ℝ≥0 m) (arm r0 : Vector ℝ≥0 n) (J : Fin n → ℝ≥0) (D h : ℝ≥0) (oneD : 1≤D)
    (arm_exact : ∀ q,J q≤arm.get q ∧ arm.get q≤D*J q)
    (r0_exact : ∀ q,r0.get q≤arm.get q ∧ arm.get q≤D*h*r0.get q)
    (named : ∀ (id : Fin m) (x y : Fin n),
      Incident (OriginalRows.graph (HardeningPipeline.edges es)) id x ((HardeningPipeline.edges es).get id).weight y →
      detours.get id≤params.eta*NativeRadialEnvelope.distance (NativeRoles.table g) x y ((HardeningPipeline.edges es).get id).weight →
      J ((NativeRoles.table g).get y).host≤J ((NativeRoles.table g).get x).host+
        (NativeRadialEnvelope.distance (NativeRoles.table g) x y ((HardeningPipeline.edges es).get id).weight+detours.get id))
    (v : Fin n) :
    let F := (2+params.eta)*pathFactor d params+1
    let out := NativeRadialSCC.compileBudgets g params detours arm r0 D
    let x := NativeShellBudgets.siteInput (NativeRoles.table g) out.base out.prices v
    let r := out.sites.get v
    x.base≤r.g ∧ r.g≤x.radius ∧ r.rStar≤r.X ∧ r.X≤3*x.envelope ∧
      r.X≤(D*h+2)*r.rStar ∧ x.envelope≤2*D*F*r.X := by
  simp only [NativeRadialSCC.compile_agrees]
  apply NativeRadialEnvelope.compiled_bounds g params detours arm r0 J D h (pathFactor d params) oneD arm_exact r0_exact
  · intro z
    exact_mod_cast (NativeShellBudgets.geometry_base_bounds p pos hk d hd G A M H₀ scale ratio large z cn).2.2
  · exact fun _ member => NativeRadialEnvelope.named_lipschitz g pos params detours J named member
  · intro x y path
    exact attenuation p pos hk d hd G A M H₀ scale cn (by linarith) params one scaleCap strong detours path

end

end UndirectedSSSP.NativeRadialAttenuation
