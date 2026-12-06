import NativeBasePropagation
import NativeBaseHardPaths
import NativeDemandWords

/-! Every actual real role has a section 8 selected word from the hard
source. The witness follows the numbered original shortest-path parents
and selects the corresponding generated scalar for its real endpoint.
Every legal exterior writer consequently has a reachable physical base. -/

noncomputable section
set_option maxHeartbeats 1000000
namespace UndirectedSSSP.NativeFiberSelectedPaths
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (Parameters geometry)
open NativeRoles (Address Table)
open NativeOldRegistration (Fibers base Rows)
open NativeCopiedBoundary (cache label edges Boundary Choice)
open NativeBasePropagation (station fromStation)
open OriginalOutput (Incident)

variable {n m c : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s}
  (q : mask.Quotient) (p : Parameters) {trees : Nat → MarkTree.Tree ℝ}
  (F : Fibers q.addresses.size c trees) (ε : ℝ)
abbrev active := NativeDemandWords.Selected (geometry q p) (label q) p.guard
abbrev path (a : Address q.addresses.size) :=
  Addresses.Word (Rows F ε p.guard (cache q p) (active q p)) ⟨q.source,.hard⟩ a

private theorem at_base {k : Nat} (a : Address k) (ready : a.role.real=true) : base a=a := by
  obtain ⟨v,role⟩ := a
  cases role <;> first | rfl | contradiction

theorem extend {x : Fin q.addresses.size} (a : Address q.addresses.size) (ready : NativeBaseJobs.real (cache q p) a=true)
    (i : Fin q.packed.size) (edge : Incident (OriginalRows.graph (edges q)) i x ((edges q).get i).weight a.site)
    (tight : label q x+((edges q).get i).weight=label q a.site)
    (prefixPath : path q p F ε (station (cache q p) x)) : Nonempty (path q p F ε a) := by
  let dest : NativeRoles.Target := ⟨a.role,.scalar (Bool.and_eq_true_iff.mp ready).1⟩
  let op := NativeRoles.attach (edges q) i x a.site edge (fromStation (cache q p) x) dest
  obtain ⟨ord,num⟩ := NativeBaseHardPaths.numbered (NativeBasePropagation.generated_station (cache q p) p.guard a i edge ready)
  let e : NativeDemandWords.Request q.numerical := .original ord op
  have selected : active q p e := ⟨num,tight⟩
  have left : e.tail=station (cache q p) x :=
    at_base _ (Bool.and_eq_true_iff.mp (NativeBasePropagation.station_real (cache q p) x)).1
  have right : e.head=a := at_base a (Bool.and_eq_true_iff.mp ready).1
  have step := prefixPath.snoc (e.row F ε p.guard (cache q p)) ⟨e,selected,rfl⟩ left
  exact ⟨right ▸ step⟩

theorem real (a : Address q.addresses.size) (available : NativeBaseJobs.real (cache q p) a=true) :
    Nonempty (path q p F ε a) := by
  obtain ⟨v,role⟩ := a
  revert role
  let wf := Finite.wellFounded_of_trans_of_irrefl (InvImage (· < ·) (label q))
  induction v using wf.induction with
  | h v prior =>
    intro role ready
    by_cases source : v=q.source
    · subst v
      have hard := NativeBaseHardPaths.start_marked q p
      have bit : ((cache q p).get q.source).hard=true := hard
      have only : role=NativeRoles.Role.hard := by
        have usable := (Bool.and_eq_true_iff.mp ready).2
        simpa [NativeRoles.available,bit] using usable
      subst role
      exact ⟨.nil⟩
    let e := NativeCopiedBoundary.parent q v source
    have pos : 0<((edges q).get e.id).weight := by simpa only [edges,HardeningPipeline.edges_get] using NativeGroupedSolve.positive q e.id
    have earlier : label q e.tail < label q v := (lt_add_of_pos_right _ pos).trans_eq e.tight
    obtain ⟨prefixPath⟩ := prior e.tail earlier (station (cache q p) e.tail).role (NativeBasePropagation.station_real (cache q p) e.tail)
    exact extend q p F ε ⟨v,role⟩ ready e.id e.edge e.tight prefixPath

private theorem exterior_real {u b : Nat} (data : Table u b) (factor : ℝ≥0) {x y : Fin u} {w : ℝ≥0} {a : NativeRoles.Source u}
    (listed : a∈NativeRoles.externalSources data factor x y w) : NativeBaseJobs.real data (base ⟨x,a.role⟩)=true := by
  cases marked : (data.get x).hard with
  | true =>
    simp only [NativeRoles.externalSources,marked,ite_true,List.mem_singleton] at listed
    subst a
    change NativeBaseJobs.real data ⟨x,.hard⟩=true
    simp [NativeBaseJobs.real,NativeRoles.available,NativeRoles.Role.real,marked]
  | false =>
    simp only [NativeRoles.externalSources,marked,Bool.false_eq_true,ite_false,List.mem_append] at listed
    rcases listed with late | early
    · rcases List.mem_cons.mp late with rfl | h
      · change NativeBaseJobs.real data ⟨x,.late⟩=true
        simp [NativeBaseJobs.real,NativeRoles.available,NativeRoles.Role.real,marked]
      · obtain rfl := List.mem_singleton.mp h
        change NativeBaseJobs.real data ⟨x,.late⟩=true
        simp [NativeBaseJobs.real,NativeRoles.available,NativeRoles.Role.real,marked]
    · split at early
      · rcases List.mem_cons.mp early with rfl | h
        · change NativeBaseJobs.real data ⟨x,.early⟩=true
          simp [NativeBaseJobs.real,NativeRoles.available,NativeRoles.Role.real,marked]
        · obtain rfl := List.mem_singleton.mp h
          change NativeBaseJobs.real data ⟨x,.early⟩=true
          simp [NativeBaseJobs.real,NativeRoles.available,NativeRoles.Role.real,marked]
      · contradiction

theorem boundary (e : Boundary q p) (w : Choice e) :
    Nonempty (path q p F ε (NativeCopiedBoundary.request e w).tail) :=
  real q p F ε _ (exterior_real (cache q p) p.guard w.eligible)

theorem boundary_selected (e : Boundary q p) (w : Choice e) : active q p (NativeCopiedBoundary.request e w) :=
  ⟨NativeCopiedBoundary.request_generated e w,e.pred.tight⟩

end UndirectedSSSP.NativeFiberSelectedPaths
