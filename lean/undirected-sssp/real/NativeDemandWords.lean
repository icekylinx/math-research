import NativeAddressSweep
import NativeRoleWords

/-! The dependencies tested by the old-copy registration follow physical
tight edges and hard-host hooks. Passing between a terminal and its clone
preserves both the site and the projected physical word. -/

noncomputable section

namespace UndirectedSSSP.NativeDemandWords

open scoped NNReal
open NativeRoles (Address)
open NativeOldRegistration (Demand Fibers Rows)
open NativeShortestDependencies (height radius)
open NativeSelectedPaths (graph)
open OriginalOutput (IsDistance OriginalWalk)

variable {n m k c : Nat} {s : Fin n} {es : OriginalMarks.Original n m}
  {p : OriginalMarks.Prepared es s k} {trees : Nat → MarkTree.Tree ℝ}
variable (g : HardeningPipeline.Geometry es p) (dist : Fin n → ℝ≥0) (ε : ℝ) (factor : ℝ≥0)

abbrev Request (es : OriginalMarks.Original n m) := Demand (HardeningPipeline.edges es)

def length : Request es → ℝ≥0
  | .original _ op => NativeRoleWords.weight es op
  | .host w => radius g w.guest

def support : Request es → ℝ≥0
  | .original _ op => (NativeDelays.operation ε factor (NativeRoles.table g) op).support
  | .host w => (NativeDelays.hook ε (NativeRoles.table g) w).support

def Selected (e : Request es) : Prop :=
  e.Generated factor (NativeRoles.table g) ∧
    match e with
    | .original _ op => dist op.tail.site + NativeRoleWords.weight es op = dist op.head.site
    | .host w => 0 < radius g w.guest ∧
        Protected.triple (dist w.host) ≤ Protected.triple (dist w.guest) + radius g w.guest

private theorem actual_host {w : NativeRoles.Wake n} (mem : w ∈ NativeRoles.wakes (NativeRoles.table g)) :
    w.host = ((NativeRoles.table g).get w.guest).host := by
  obtain ⟨v,_,row⟩ := List.mem_filterMap.mp mem
  dsimp only at row
  split at row
  · contradiction
  · cases Option.some.inj row
    rfl

def potential (v : Address n) := height g dist v.site

theorem advances (pos : ∀ i, 0 < (es i).cost) {e : Request es} (selected : Selected g dist factor e) :
    potential g dist e.tail < potential g dist e.head := by
  cases e with
  | original ord op =>
    apply NativeShortestDependencies.edge_height_lt g dist op.original _ selected.2
    simpa [NativeRoleWords.weight,HardeningPipeline.edges_get] using pos op.id
  | host w =>
    obtain ⟨mem,positive,low⟩ := selected
    have same := actual_host g mem
    have hard := NativeRoles.host_sound g w.guest
    have marked : ((NativeRoles.table g).get w.host).hard = true := by
      rw [same,NativeRoles.table_read]
      exact hard.1
    have zero := NativeDelays.hard_radius_zero g w.host marked
    rw [NativeRoles.table_read] at zero
    exact NativeShortestDependencies.low_hook_height_lt g dist zero positive low

/-- The generated order is valid for the actual positive input, including
at joins between an original raw parent and a scalar hard-host parent. -/
theorem order (F : Fibers n c trees) (pos : ∀ i, 0 < (es i).cost) (requests : List (Request es))
    (selected : ∀ e ∈ requests, Selected g dist factor e) :
    AddressRelaxation.Ordered (Demand.row F ε factor (NativeRoles.table g))
      (NativeAddressSweep.byTail (potential g dist) requests) :=
  NativeAddressSweep.byTail_ordered _ _ _ _ _ _ (fun e he => advances g dist factor pos (selected e he))

/-- A word names each occurrence, including the ordinal of a parallel row. -/
inductive Trace : Address n → Address n → ℝ≥0 → ℝ≥0 → Type where
  | nil (v) : Trace v v 0 0
  | snoc {u v w a} (e : Request es) (selected : Selected g dist factor e)
      (prior : Trace u v w a) (attach : e.tail = v) :
      Trace u e.head (w + length g e) (a + support g ε factor e)

/-- Every abstract address word is backed by literal selected demands.
Parallel rows that induce the same ordering relation are legal witnesses. -/
theorem reify (F : Fibers n c trees) {active : Request es → Prop}
    (chosen : ∀ e, active e → Selected g dist factor e)
    {u v : Address n} (word : Addresses.Word (Rows F ε factor (NativeRoles.table g) active) u v) :
    ∃ w a, Nonempty (Trace g dist ε factor u v w a) := by
  induction word with
  | nil => exact ⟨0,0,⟨.nil _⟩⟩
  | snoc _ _ witness atTail ih =>
    obtain ⟨e,mem,rfl⟩ := witness
    obtain ⟨w,a,⟨prefixPath⟩⟩ := ih
    exact ⟨_,_,⟨.snoc e (chosen e mem) prefixPath atTail⟩⟩

private theorem increases_on_words {V : Type} {rows : Addresses.Row V → Prop} {K : Type*}
    [Preorder K] (key : V → K) (increase : ∀ e, rows e → key e.tail < key e.head)
    {src dst : V} (w : Addresses.Word rows src dst) :
    key src ≤ key dst ∧ (src = dst → Addresses.Lift 0 w 0) := by
  induction w with
  | nil => exact ⟨le_rfl,fun _ => rfl⟩
  | snoc _ e he atTail ih =>
    have below := (atTail ▸ increase e he : key _ < key e.head)
    have strict := ih.1.trans_lt below
    exact ⟨strict.le,fun eq => ((ne_of_lt strict) (congrArg key eq)).elim⟩

/-- The strict physical potential forces each source-to-source word to be
empty. Geometric lifting can use the ordinary live cap at every endpoint,
even when the source has several live copies. -/
theorem source_cap (F : Fibers n c trees) (pos : ∀ i, 0 < (es i).cost)
    {active : Request es → Prop} (chosen : ∀ e, active e → Selected g dist factor e)
    {source v : Address n}
    (w : Addresses.Word (Rows F ε factor (NativeRoles.table g) active) source v)
    (lifted : ∃ a ≤ (F.last v).val, Addresses.Lift 0 w a) :
    ∃ a ≤ NativeOldRegistration.capacity F source v, Addresses.Lift 0 w a := by
  by_cases same : v = source
  · refine ⟨0,Nat.zero_le _,(increases_on_words (potential g dist) ?_ w).2 same.symm⟩
    rintro _ ⟨e,mem,rfl⟩
    exact advances g dist factor pos (chosen e mem)
  · simpa [NativeOldRegistration.capacity,same] using lifted

private theorem append_step {x y z : Fin n} {a b u v : ℝ≥0}
    (prior : NativeProtectedWords.Word g dist x y a b) (edge : NativeProtectedWords.Step g dist y z u v) :
    NativeProtectedWords.Word g dist x z (a+u) (b+v) := by
  induction prior with
  | nil => simpa using NativeProtectedWords.Word.cons edge (.nil z)
  | cons first _ ih => simpa only [add_assoc] using NativeProtectedWords.Word.cons first (ih edge)

private theorem physical_step
    (edgeStep : ∀ op : NativeRoles.Operation (HardeningPipeline.edges es),
      dist op.tail.site + NativeRoleWords.weight es op = dist op.head.site →
      NativeProtectedWords.Step g dist op.tail.site op.head.site (NativeRoleWords.weight es op)
        (NativeRoleWords.weight es op + radius g op.tail.site + radius g op.head.site))
    {e : Request es} (selected : Selected g dist factor e) :
    NativeProtectedWords.Step g dist e.tail.site e.head.site (length g e) (support g ε factor e) := by
  cases e with
  | original ordinal op =>
    have step := edgeStep op selected.2
    change NativeProtectedWords.Step g dist op.tail.site op.head.site (NativeRoleWords.weight es op)
      (NativeDelays.operation ε factor (NativeRoles.table g) op).support
    rw [NativeDelays.operation,NativeDelays.row_support,NativeRoles.table_read,NativeRoles.table_read]
    exact add_comm (radius g op.tail.site) (NativeRoleWords.weight es op) ▸ step
  | host w =>
    obtain ⟨mem,positive,low⟩ := selected
    have same := actual_host g mem
    change NativeProtectedWords.Step g dist w.host w.guest (radius g w.guest)
      (((NativeRoles.table g).get w.guest).radius + ((NativeRoles.table g).get w.guest).radius)
    rw [NativeRoles.table_read,same]
    rw [same] at low
    exact .hook positive low

theorem projected
    (edgeStep : ∀ op : NativeRoles.Operation (HardeningPipeline.edges es),
      dist op.tail.site + NativeRoleWords.weight es op = dist op.head.site →
      NativeProtectedWords.Step g dist op.tail.site op.head.site (NativeRoleWords.weight es op)
        (NativeRoleWords.weight es op + radius g op.tail.site + radius g op.head.site))
    {x y : Address n} {w a : ℝ≥0} (trace : Trace g dist ε factor x y w a) :
    NativeProtectedWords.Word g dist x.site y.site w a := by
  induction trace with
  | nil => exact .nil _
  | snoc e selected _ attach ih =>
    rw [← attach] at ih
    exact append_step g dist ih (physical_step g dist ε factor edgeStep selected)

section Geometry

variable (p : OriginalMarks.Prepared es s k) (pos : ∀ i, 0 < (es i).cost)
  (hk : 0 < k) (d : Nat) (hd : 0 < d) (G A M : ℝ≥0) (H : ℝ) (scale : ℝ≥0 → ℝ≥0)

set_option quotPrecheck false
local notation "geom" => HardeningPipeline.geometry p pos hk d hd G A M scale

/-- The selected copy-base trace has the original fivefold length bound
and the occupied-body support bound, also on every contiguous trace. -/
theorem bounds (large : 1 ≤ H) (ratio : ∀ w, (scale w : ℝ) = (w : ℝ)/(2*H))
    (parameters : (NativeGrouping.hardeningInput (HardeningPipeline.edges es)
      (geom).stage.old.label k d hd G A M H).Constants)
    (metric : ∀ v, IsDistance (graph es) s v (dist v))
    {x y : Address n} {w a δ : ℝ≥0} (trace : Trace geom dist ε factor x y w a)
    (path : OriginalWalk (graph es) x.site y.site δ) :
    w ≤ 5*δ ∧ a ≤ (12*((2*d : Nat) : ℝ≥0))*(w+radius geom x.site) := by
  have word := projected geom dist ε factor (fun op tight =>
    NativeGeometryWords.tight_step p pos hk d hd G A M H scale large ratio parameters dist op.original tight) trace
  exact ⟨word.length_le_original _ _ metric path,word.support_le _ _ (by omega)
    (NativeGeometryWords.geometry_body_limit p pos hk d hd G A M H scale)⟩

end Geometry
end UndirectedSSSP.NativeDemandWords
