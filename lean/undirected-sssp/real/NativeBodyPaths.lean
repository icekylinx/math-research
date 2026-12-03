import NativeRoleRetirement
import BodyAssembly

/-! Lift a selected tight original walk within a soft body to the exact
compiled passive edge rows. Entry I, intermediate J receipts, and the
two terminal clones remain distinct physical addresses. -/

noncomputable section

namespace UndirectedSSSP.NativeBodyPaths

open scoped NNReal
open NativeRoles (Address Role Placement ReadyPlacement attach)
open OriginalOutput (Walk OriginalWalk Incident IsDistance)
open RawRetirement (Protected)

variable {n m k : Nat} {s : Fin n} {es : OriginalMarks.Original n m}
variable {p : OriginalMarks.Prepared es s k}

abbrev input (es : OriginalMarks.Original n m) := HardeningPipeline.edges es
abbrev graph (es : OriginalMarks.Original n m) := OriginalRows.graph (input es)

def BodySite (geometry : HardeningPipeline.Geometry es p) (j : Fin geometry.bodyCount) (v : Fin n) : Prop :=
  ((NativeRoles.table geometry).get v).hard = false ∧ ((NativeRoles.table geometry).get v).body = some j

def IsDonor (role : Role) : Prop := role = .entry ∨ role = .receipt

def IsTerminalClone (role : Role) : Prop := role = .earlyClone ∨ role = .lateClone

def IsReceipt (role : Role) : Prop := role = .receipt ∨ IsTerminalClone role

def Seed (start : Fin n) (a : Address n) : Prop := a = ⟨start,.entry⟩

/-- The chosen physical path edges use the actual original graph and
exact distances at both endpoints. This names no dynamic receipt. -/
def Leg (geometry : HardeningPipeline.Geometry es p) (j : Fin geometry.bodyCount)
    (x : Address n) (w : ℝ≥0) (y : Address n) : Prop :=
  BodySite geometry j x.site ∧ BodySite geometry j y.site ∧ IsDonor x.role ∧ IsReceipt y.role ∧
    (∃ i, Incident (graph es) i x.site w y.site) ∧
    ∃ d, IsDistance (graph es) s x.site d ∧ IsDistance (graph es) s y.site (d+w)

variable {geometry : HardeningPipeline.Geometry es p} {j : Fin geometry.bodyCount}

private theorem original_weight {x y : Fin n} {i : Fin m} {w : ℝ≥0}
    (edge : Incident (graph es) i x w y) : ((input es).get i).weight = w := by
  obtain ⟨e,stored,weight,_⟩ := edge
  exact (congrArg OriginalOutput.Edge.weight (Option.some.inj stored)).trans weight

/-- Every selected interior leg has the literal compiled raw row at
its donor address, including both separately requested terminal clones. -/
theorem Leg.registered {x y : Address n} {w : ℝ≥0} (leg : Leg geometry j x w y)
    (factor : ℝ≥0) (placed : Placement n) (ready : NativeRoles.Operation (input es) → Option ReadyPlacement) :
    (y,w) ∈ (NativeRoles.compile geometry factor placed ready).internal x := by
  obtain ⟨⟨softX,bodyX⟩,⟨softY,bodyY⟩,donor,receiver,⟨i,edge⟩,_⟩ := leg
  have weight := original_weight edge
  subst w
  have inside := NativeRoles.interior_of_body (cache := NativeRoles.table geometry) softX softY bodyX bodyY
  have inBody := NativeRoles.interior_receipts (NativeRoles.table geometry) factor i x.site y.site edge inside donor
  let op := attach (input es) i x.site y.site edge ⟨x.role,.passive⟩ ⟨y.role,.write .receipt⟩
  have lookup (role : Role) (allowed : IsReceipt role) :
      attach (input es) i x.site y.site edge ⟨x.role,.passive⟩ ⟨role,.write .receipt⟩ ∈
        NativeRoles.directed (input es) (NativeRoles.table geometry) factor i x.site y.site edge := by
    rcases allowed with rfl | rfl | rfl
    · exact inBody.1
    · exact inBody.2.1
    · exact inBody.2.2
  exact (NativeRoles.raw_membership _ x y _).mpr
    ⟨op,NativeRoles.directed_mem_operations _ factor i edge (lookup _ receiver),rfl,rfl,rfl,rfl⟩

abbrev BodyWalk (geometry : HardeningPipeline.Geometry es p) (j : Fin geometry.bodyCount) (x y : Fin n) (w : ℝ≥0) :=
  Walk (graph es) (fun a _ b => BodySite geometry j a ∧ BodySite geometry j b) x y w

private theorem step_prefix {start x y : Fin n} {base d w : ℝ≥0} {i : Fin m}
    (entered : OriginalWalk (graph es) s start base) (prior : BodyWalk geometry j start x d)
    (edge : Incident (graph es) i x w y) (best : IsDistance (graph es) s y (base + (d+w))) :
    IsDistance (graph es) s x (base+d) ∧ IsDistance (graph es) s y ((base+d)+w) := by
  have last : OriginalWalk (graph es) x y (0+w) := .snoc .nil edge trivial
  rw [zero_add] at last
  have atEnd : IsDistance (graph es) s y ((base+d)+w) := by rwa [add_assoc]
  exact ⟨BodyAssembly.shortest_prefix (entered.append prior.forget) last atEnd,atEnd⟩

/-- Continue the actual I seed through the indexed J receipts along a
chosen shortest body segment. The zero-edge case stays at the I seed. -/
theorem interior_prefix {start v : Fin n} {base d : ℝ≥0}
    (entered : OriginalWalk (graph es) s start base) (route : BodyWalk geometry j start v d)
    (best : IsDistance (graph es) s v (base+d)) :
    ∃ role, IsDonor role ∧ Protected (Seed start) (Leg geometry j) ⟨v,role⟩ := by
  induction route with
  | nil => exact ⟨.entry,.inl rfl,.entry rfl⟩
  | @snoc x y d w i prior edge atBody ih =>
    obtain ⟨shorter,atEnd⟩ := step_prefix entered prior edge best
    obtain ⟨role,donor,protectedPrefix⟩ := ih shorter
    exact ⟨.receipt,.inr rfl,.step protectedPrefix ⟨atBody.1,atBody.2,donor,.inl rfl,⟨i,edge⟩,_,shorter,atEnd⟩⟩

/-- Replace the last J receipt by the requested terminal clone. The
selected physical predecessor and positive original last edge stay
identical, so terminal retirement is a protected raw dependency. -/
theorem terminal_prefix {start v : Fin n} {base d : ℝ≥0}
    (entered : OriginalWalk (graph es) s start base) (route : BodyWalk geometry j start v d)
    (nonempty : 0 < d) (best : IsDistance (graph es) s v (base+d)) {clone : Role}
    (terminal : IsTerminalClone clone) :
    Protected (Seed start) (Leg geometry j) ⟨v,clone⟩ := by
  cases route with
  | nil => exact False.elim ((lt_irrefl _) nonempty)
  | snoc prior edge atBody =>
    obtain ⟨shorter,atEnd⟩ := step_prefix entered prior edge best
    obtain ⟨role,donor,protectedPrefix⟩ := interior_prefix entered prior shorter
    exact .step protectedPrefix ⟨atBody.1,atBody.2,donor,.inr terminal,⟨_,edge⟩,_,shorter,atEnd⟩

/-- Every protected ticket built from a chosen entry actually occurs
in the scheduled passive ticket list. -/
theorem represented {start : Fin n} (entrySite : BodySite geometry j start)
    {a : Address n} (path : Protected (Seed start) (Leg geometry j) a) :
    a ∈ NativeRoles.tickets (NativeRoles.table geometry) := by
  cases path with
  | entry seed =>
    change a = ⟨start,.entry⟩ at seed
    subst a
    exact (NativeRoles.ticket_iff _ _ _).mpr (by simp [NativeRoles.available,entrySite.1])
  | step _ edge =>
    rcases a with ⟨v,role⟩
    apply (NativeRoles.ticket_iff _ _ _).mpr
    have soft : ((NativeRoles.table geometry).get v).hard = false := edge.2.1.1
    rcases edge.2.2.2.1 with receipt | early | late
    · change role = .receipt at receipt
      simp [NativeRoles.available,soft,receipt]
    · change role = .earlyClone at early
      simp [NativeRoles.available,soft,early]
    · change role = .lateClone at late
      simp [NativeRoles.available,soft,late]

end UndirectedSSSP.NativeBodyPaths
