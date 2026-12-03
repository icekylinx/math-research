import NativeGeometryWords

/-! Project registered role dependencies to protected original words.
The numbered row and its natural-support profile are retained until
projection, including the distinct hard-host scalar hook. -/

noncomputable section

namespace UndirectedSSSP.NativeRoleWords

open scoped NNReal
open NativeRoles (Address Operation Wake)
open NativeShortestDependencies (radius)
open NativeSelectedPaths (graph)
open OriginalOutput (OriginalWalk IsDistance)

variable {n m k : Nat} {s : Fin n} {es : OriginalMarks.Original n m}
variable {p : OriginalMarks.Prepared es s k} (g : HardeningPipeline.Geometry es p)
variable (dist : Fin n → ℝ≥0) (ε : ℝ) (factor : ℝ≥0)

abbrev weight (es : OriginalMarks.Original n m) (op : Operation (HardeningPipeline.edges es)) :=
  ((HardeningPipeline.edges es).get op.id).weight

inductive Row : Address n → Address n → ℝ≥0 → ℝ≥0 → Prop
  | original (op : Operation (HardeningPipeline.edges es))
      (registered : op∈NativeRoles.operations (HardeningPipeline.edges es) (NativeRoles.table g) factor)
      (tight : dist op.tail.site+weight es op=dist op.head.site) :
      Row op.tail op.head (weight es op) (NativeDelays.operation ε factor (NativeRoles.table g) op).support
  | host (wake : Wake n) (registered : wake∈NativeRoles.wakes (NativeRoles.table g))
      (positive : 0<radius g wake.guest)
      (low : Protected.triple (dist wake.host)≤Protected.triple (dist wake.guest)+radius g wake.guest) :
      Row ⟨wake.host,.hard⟩ ⟨wake.guest,.late⟩ (radius g wake.guest)
        (NativeDelays.hook ε (NativeRoles.table g) wake).support

inductive Word : Address n → Address n → ℝ≥0 → ℝ≥0 → Prop
  | nil (x) : Word x x 0 0
  | cons : Row g dist ε factor x y w c → Word y z v d → Word x z (w+v) (c+d)

/-- Every projection only uses original numbered operations from the
native role compiler. The projection forgets clock copies, not the
actual active/raw dependency at either endpoint. -/
theorem Word.project
    (edgeStep : ∀ op : Operation (HardeningPipeline.edges es),
      dist op.tail.site+weight es op=dist op.head.site →
      NativeProtectedWords.Step g dist op.tail.site op.head.site (weight es op)
        (weight es op+radius g op.tail.site+radius g op.head.site))
    {x y : Address n} {w c : ℝ≥0} (word : Word g dist ε factor x y w c) :
    NativeProtectedWords.Word g dist x.site y.site w c := by
  induction word with
  | nil x => exact .nil x.site
  | cons row _ ih =>
    apply NativeProtectedWords.Word.cons _ ih
    cases row with
    | original op _ tight =>
      unfold NativeDelays.operation
      rw [NativeDelays.row_support,NativeRoles.table_read,NativeRoles.table_read]
      exact add_comm (radius g op.tail.site) (weight es op) ▸ edgeStep op tight
    | host wake registered pos low =>
      have sameHost : wake.host=((NativeRoles.table g).get wake.guest).host := by
        obtain ⟨site,_,made⟩ := List.mem_filterMap.mp registered
        dsimp only at made
        split at made
        · contradiction
        · cases Option.some.inj made
          rfl
      unfold NativeDelays.hook
      have support : ((NativeRoles.table g).get wake.guest).radius=radius g wake.guest := by
        rw [NativeRoles.table_read]
      change NativeProtectedWords.Step g dist wake.host wake.guest (radius g wake.guest)
        (((NativeRoles.table g).get wake.guest).radius+((NativeRoles.table g).get wake.guest).radius)
      rw [support]
      rw [sameHost] at low ⊢
      exact .hook pos low

section Geometry

variable (pos : ∀ i, 0<(es i).cost) (hk : 0<k) (d : Nat) (hd : 0<d) (G A M : ℝ≥0)
  (H₀ : ℝ) (scale : ℝ≥0 → ℝ≥0)

local notation "geom" => HardeningPipeline.geometry p pos hk d hd G A M scale

/-- Actual geometry proves the support estimate on each contiguous
registered word, with the physical endpoint distance supplied by any
original walk between the same two sites. -/
theorem geometry_bounds
    (Hlarge : 1≤H₀) (ratio : ∀ q, (scale q : ℝ)=(q : ℝ)/(2*H₀))
    (parameters : (NativeGrouping.hardeningInput (HardeningPipeline.edges es)
      (geom).stage.old.label k d hd G A M H₀).Constants)
    (metric : ∀ v, IsDistance (graph es) s v (dist v))
    {x y : Address n} {w c δ : ℝ≥0} (word : Word geom dist ε factor x y w c)
    (endpointWalk : OriginalWalk (graph es) x.site y.site δ) :
    w≤5*δ ∧ c≤(12*((2*d:Nat):ℝ≥0))*(w+radius geom x.site) := by
  have projected := word.project _ _ _ _ (fun op tight =>
    NativeGeometryWords.tight_step p pos hk d hd G A M H₀ scale Hlarge ratio parameters
      dist op.original tight)
  exact ⟨projected.length_le_original _ _ metric endpointWalk,projected.support_le _ _
    (by omega) (NativeGeometryWords.geometry_body_limit p pos hk d hd G A M H₀ scale)⟩

end Geometry
end UndirectedSSSP.NativeRoleWords
