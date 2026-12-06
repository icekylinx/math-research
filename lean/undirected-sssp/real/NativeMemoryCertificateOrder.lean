import NativeGraftCombinedSchedule
import NativeMemoryCertificateOrigins
import NativeCertificateCachedBills
import NativePassiveRosterVolume

/-! The actual memory job now reads its real callback order from the
shared original certificate preorder. Virtual radius reordering leaves
that real subsequence unchanged. The extra fallback directory cell is
empty on the actual occupied copy roster. -/

noncomputable section
set_option maxHeartbeats 2400000
set_option quotPrecheck false
namespace UndirectedSSSP.NativeMemoryCertificateOrder
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeWideDefining (Vertex role)
open NativeShadowSeeds (seed back)
open NativeVariableCenters (Prepared)
open NativeAtomBank (Bank)
open NativeGraftedClocks (Forest)
open NativeGraftedNames (Directory)
open NativeMemoryGraft (Fees)
open NativeCertificateCopies (roster buckets)

theorem extend {A : Type*} {n : Nat} (origin : A→Fin n) (key : A→Fin (n+1))
    (xs : List A) (order : List (Fin n)) (agree : ∀a∈xs,key a=(origin a).castSucc) :
    roster key xs (order.map Fin.castSucc++[Fin.last n])=roster origin xs order := by
  have same (i : Fin n) : (buckets key xs).get i.castSucc=(buckets origin xs).get i := by
    simp only [buckets,BusinessIndex.bucketed_at]
    apply List.filter_congr
    intro a inside
    simp [agree a inside]
  have absent : (buckets key xs).get (Fin.last n)=[] := by
    rw [buckets,BusinessIndex.bucketed_at]
    apply List.filter_eq_nil_iff.mpr
    intro a inside
    simp [agree a inside]
  unfold roster
  simp only [List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,absent]
  rw [List.flatMap_map]
  apply List.flatMap_congr
  intro i _
  exact same i

theorem real_order {n m c k : Nat} {s : Fin n} {es : OriginalMarks.Original n m}
    {p : OriginalMarks.Prepared es s k} (g : HardeningPipeline.Geometry es p)
    (xs : List (NativeCopiedRows.Copy n c)) :
    (NativePassiveRoster.arrange g xs).filter (fun a => a.role.role.real)=xs.filter (fun a => a.role.role.real) := by
  have first : (xs.filter (NativePassiveRoster.fixed g)).filter (fun a => a.role.role.real)=
      xs.filter (fun a => a.role.role.real) := by
    rw [List.filter_filter]
    apply List.filter_congr
    intro a _
    cases bit : a.role.role.real <;> simp [NativePassiveRoster.fixed,bit]
  have last : ((List.finRange g.bodyCount).flatMap (NativePassiveRoster.batch g xs)).filter
      (fun a => a.role.role.real)=[] := by
    apply List.filter_eq_nil_iff.mpr
    intro a present
    obtain ⟨j,_,member⟩ := List.mem_flatMap.mp present
    simp [((NativePassiveRoster.in_batch g xs j a).mp member).2.1]
  change (xs.filter (NativePassiveRoster.fixed g)++
    (List.finRange g.bodyCount).flatMap (NativePassiveRoster.batch g xs)).filter _=_
  rw [List.filter_append,first,last,List.append_nil]

variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s} {q : mask.Quotient}
  {limit : Nat} {p : Prepared q (seed q limit) (back q limit)} {index : NativeAtomCapIndex.Compiled q limit}
  {ε : ℝ≥0} {b : Bank q limit p index ε}
  {f : Forest b} {d : Directory b f} {fees : Fees q ε}
variable (out : NativeMemoryGraft.Output f d fees) (eps : 0<ε)
local notation "D" => out.forest eps
local notation "P" => NativeRadialCompiler.parameters q.addresses.size
local notation "H" => NativeMemoryJobs.Handle q (D)
local notation "input" => NativeMemoryJobs.roster q (P) (D)
local notation "source" => NativeMemoryCertificateOrigins.origin out eps
local notation "state" => NativeGraftCombinedRoster.state b
local notation "combined" => fun a : H => NativeGraftInnerSources.old q (source a)

theorem key (a : H) (live : NativeMemoryJobs.enabled q (P) (D) a=true) :
    NativeMemoryJobs.copySource q (D) a=(source a).castSucc := by
  obtain ⟨v,got,_⟩ := NativeMemoryCertificateOrigins.found out eps a live
  rw [NativeMemoryJobs.copySource_eq, NativeMemoryGraft.Output.source_original]
  change ((NativeMemoryCertificateOrigins.raw out eps a).map
    (fun v => (NativeShadowGroups.embed q v).castSucc)).getD _=_
  simp only [NativeMemoryCertificateOrigins.origin,got,Option.map_some,Option.getD_some]

theorem actual : NativeMemoryJobs.physicalRoster q (P) (D)=
    NativeCertificateCachedBills.shared (state) (combined) (input) := by
  change roster (NativeMemoryJobs.copySource q (D)) (input) (NativeGraftSourceSchedule.order b)=_
  rw [NativeGraftCombinedSchedule.actual b eps]
  exact (extend (source) (NativeMemoryJobs.copySource q (D)) (input) (NativeGraftSourceSchedule.oldOrder b)
    (fun a present => key out eps a ((NativeMemoryJobs.roster_exact q (P) (D) a).mp present).2)).trans
    (NativeGraftCombinedSchedule.copies b (source) (input))

theorem real : (NativeMemoryJobs.orderedRoster q (P) (D)).filter (fun a => a.role.role.real)=
    NativeCertificateCachedBills.shared (state) (combined) ((input).filter (fun a => a.role.role.real)) := by
  rw [NativeMemoryJobs.orderedRoster,real_order,actual]
  exact (NativeCertificateCopyRoster.select _ _ _ _).symm

theorem multiplicity : (NativeMemoryJobs.orderedRoster q (P) (D)).Perm (input) :=
  (NativePassiveRosterVolume.perm _ _).trans (NativeMemoryJobs.physicalRoster_perm q (P) (D))

end UndirectedSSSP.NativeMemoryCertificateOrder
