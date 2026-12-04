import NativePlanningLegs
import NativeFinishCertificate

/-! Retained sparse planning occurrences enter their parent's dense DFS
with the two actual descriptor pointers and the original priced leg.
The terminal lookup detects out-of-parent rows. Every selected local
edge is exactly a true edge of the single wide cheap DAG. -/

noncomputable section
set_option maxHeartbeats 650000
set_option quotPrecheck false
namespace UndirectedSSSP.NativeFinishSelected
open scoped NNReal
open NativeMergeHierarchy (Tree)
open NativeGroupKeys (Member)
open NativeCertificateRestrictions (Node)
open NativeFinishCertificate (Target)
open ExecutableFrontend (InputEdges SourceMask)
open NativeShadowGroups (embed)
open NativeShadowGeometry (Price)
variable {n d v b k : Nat} {I W V J : Type*} [LinearOrder W]
variable {G : OriginalOutput.Graph V ℝ≥0 J} {pts : NativeClockGaps.Anchors (Fin n) V}
variable (records : List (NativeMergeHierarchy.Link n I (Fin b))) (embed : Fin v→Fin n)
  (height : Fin (b+1)→W) (planning : Vector (ShadowCompiler.Row (Fin v) W) k)
abbrev Actual (r : List (NativeMergeHierarchy.Link n I (Fin b))) (k : Nat) := NativeSparseGroupGraph.Arc r k

/-- This table is addressed only by real catalog pointers. The inverse
at a member of the roster returns its local dense child index. -/
structure Directory (t : Tree n I Nat) (d : Nat) where
  children : Fin d→Node t
  member : Fin d→Member records
  read : Member records→Option (Fin d)
  lookup : ∀a i,read a=some i ↔ a=member i
  child_tree : ∀i,(children i).tree=(member i).val.tree

variable {t : Tree n I Nat} (D : Directory records t d)

def tail (a : Actual records k) := embed (planning.get a.id).tail
def head (a : Actual records k) := embed (planning.get a.id).head

def localAddress (i : Fin d) := NativeGroupProjection.address records (D.member i)

theorem local_injective : Function.Injective (localAddress records D) := by
  intro i j same
  have eq := NativeGroupProjection.address_injective records same
  have ri := (D.lookup (D.member i) i).mpr rfl
  have rj := (D.lookup (D.member j) j).mpr rfl
  rw [eq,rj] at ri
  exact Option.some.inj ri.symm

def recordsAt := BusinessIndex.bucketed (fun a : {e // e∈(NativeSparseGroupGraph.run records embed height planning)} => some (tail records embed planning a.val)) ((NativeSparseGroupGraph.run records embed height planning)).attach

theorem at_tail (a : {e // e∈(NativeSparseGroupGraph.run records embed height planning)}) (x : Fin n) : a∈(recordsAt records embed height planning).get x ↔ tail records embed planning a.val=x := by
  simp [recordsAt,BusinessIndex.bucketed_at]

variable (Q : ℝ) (physical : (i : Fin k) → NativeClockGaps.Leg G pts (embed (planning.get i).tail) (embed (planning.get i).head))
  (fits : ∀a∈(NativeSparseGroupGraph.run records embed height planning),∀i,a.tail=D.member i → (physical a.id).cost≤Q)

def accept (i : Fin d) (x : Fin n) (a : {e // e∈(NativeSparseGroupGraph.run records embed height planning)}) : Option (Target G pts D.children Q x) :=
  if source : D.read a.val.tail=some i then
    if eq : tail records embed planning a.val=x then
      match atHead : D.read a.val.head with
      | none => none
      | some j =>
        have saved := NativeSparseGroupGraph.retained records embed height planning a.val a.property
        have tailName := (D.lookup _ _).mp source
        have headName := (D.lookup _ _).mp atHead
        have destination : NativeFinishCertificate.home D.children j (head records embed planning a.val) := by
          unfold NativeFinishCertificate.home
          rw [D.child_tree,←headName]
          exact saved.2.2.2.2.1
        let leg := physical a.val.id
        let paid := NativeFinishTimeline.transport leg eq rfl
        have fee : paid.cost≤Q := (NativeFinishTimeline.transport_cost leg eq rfl).le.trans (fits a.val a.property i tailName)
        some ⟨j,head records embed planning a.val,destination,paid,fee⟩
    else none
  else none

def buckets (i : Fin d) (x : Fin n) :=
  ((recordsAt records embed height planning).get x).filterMap (accept records embed height planning D Q physical fits i x)

theorem selected_target (i : Fin d) (x : Fin n) (a : {e // e∈NativeSparseGroupGraph.run records embed height planning}) :
    (accept records embed height planning D Q physical fits i x a).map Target.group=
      if D.read a.val.tail=some i ∧ tail records embed planning a.val=x then D.read a.val.head else none := by
  by_cases source : D.read a.val.tail=some i
  · by_cases tx : tail records embed planning a.val=x
    · simp [accept,source,tx]
      split <;> simp_all
    · simp [accept,source,tx]
  · simp [accept,source]

theorem chosen (i j : Fin d) (x : Fin n) :
    (∃ z∈buckets records embed height planning D Q physical fits i x,z.group=j) ↔
      ∃a∈NativeSparseGroupGraph.run records embed height planning,a.tail=D.member i ∧ a.head=D.member j ∧ tail records embed planning a=x := by
  constructor
  · rintro ⟨z,hz,same⟩
    obtain ⟨a,held,got⟩ := List.mem_filterMap.mp hz
    have tx := (at_tail records embed height planning a x).mp held
    have projected := congrArg (Option.map Target.group) got
    rw [selected_target] at projected
    change _=some z.group at projected
    by_cases source : D.read a.val.tail=some i
    · rw [ite_eq_left (And.intro source tx)] at projected
      exact ⟨a.val,a.property,(D.lookup _ _).mp source,(D.lookup _ _).mp (same ▸ projected),tx⟩
    · simp [source] at projected
  · rintro ⟨a,ha,source,headAt,tx⟩
    let e : {x // x∈NativeSparseGroupGraph.run records embed height planning} := ⟨a,ha⟩
    have first : D.read e.val.tail=some i := (D.lookup _ _).mpr source
    have second : D.read e.val.head=some j := (D.lookup _ _).mpr headAt
    have actual : e∈(recordsAt records embed height planning).get x := (at_tail records embed height planning e x).mpr tx
    have found : (accept records embed height planning D Q physical fits i x e).map Target.group=some j := by
      rw [selected_target,ite_eq_left (And.intro first tx),second]
    obtain ⟨val,made,hits⟩ := Option.map_eq_some_iff.mp found
    exact ⟨val,List.mem_filterMap.mpr ⟨e,actual,made⟩,hits⟩

variable (cert : NativeCertificateTour.Certificate G pts t) (joined : t.Joined)
  (clean : t.leaves.Nodup) (z : Fin n) (hz : z∈t.leaves)

theorem edge_iff (i j : Fin d) : NativeSCCDFS.Edge (NativeFinishProgram.ids (NativeFinishCertificate.program D.children cert joined clean z hz (buckets records embed height planning D Q physical fits))) i j ↔
    ∃a∈(NativeSparseGroupGraph.run records embed height planning),a.tail=D.member i ∧ a.head=D.member j := by
  unfold NativeSCCDFS.Edge
  rw [NativeFinishProgram.ids_read]
  change j∈List.map NativeFinishProgram.Arc.target (NativeFinishCertificate.rows D.children cert joined z hz (buckets records embed height planning D Q physical fits) i) ↔ _
  simp only [NativeFinishCertificate.rows,List.mem_map,List.mem_flatMap]
  constructor
  · rintro ⟨arc,⟨x,hx,raw,mem,rfl⟩,eq⟩
    obtain ⟨a,ha,names,head,_⟩ := (chosen records embed height planning D Q physical fits i j x).mp ⟨raw,mem,eq⟩
    exact ⟨a,ha,names,head⟩
  · rintro ⟨a,ha,source,headAt⟩
    let x := tail records embed planning a
    have saved := NativeSparseGroupGraph.retained records embed height planning a ha
    have inside : x∈(D.children i).tree.leaves := by rw [D.child_tree,←source];exact saved.2.2.2.1
    have inspected : x∈NativeFinishCertificate.sites D.children cert joined z hz i :=
      List.mem_filter.mpr ⟨(cert.tour_visits joined z hz).mem_iff.mpr ((D.children i).subset inside),decide_eq_true inside⟩
    obtain ⟨r,mem,toJ⟩ := (chosen records embed height planning D Q physical fits i j x).mpr ⟨a,ha,source,headAt,rfl⟩
    exact ⟨r.arc,⟨x,inspected,r,mem,rfl⟩,toJ⟩

theorem global (i j : Fin d) : NativeSCCDFS.Edge (NativeFinishProgram.ids (NativeFinishCertificate.program D.children cert joined clean z hz (buckets records embed height planning D Q physical fits))) i j ↔
    NativeSCCDFS.Edge (NativeCheapSiblingOrder.indexed (NativeSparseGroupGraph.graph records embed height planning) false)
      (localAddress records D i) (localAddress records D j) := by
  rw [edge_iff,NativeCheapSiblingOrder.indexed_exact]
  constructor
  · rintro ⟨a,ha,same,also⟩
    exact ⟨NativeSparseGroupGraph.cheap records planning a,List.mem_map.mpr ⟨a,ha,rfl⟩,
      congrArg (NativeGroupProjection.address records) same,congrArg (NativeGroupProjection.address records) also⟩
  · rintro ⟨row,hr,l,r⟩
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hr
    exact ⟨a,ha,NativeGroupProjection.address_injective records l,NativeGroupProjection.address_injective records r⟩

theorem acyclic (dag : NativeMergeHierarchy.Acyclic (NativeCheapSiblingOrder.indexed (NativeSparseGroupGraph.graph records embed height planning) false)) : NativeMergeHierarchy.Acyclic (NativeFinishProgram.ids (NativeFinishCertificate.program D.children cert joined clean z hz (buckets records embed height planning D Q physical fits))) := by
  let P := NativeFinishCertificate.program D.children cert joined clean z hz (buckets records embed height planning D Q physical fits)
  let graph := NativeCheapSiblingOrder.indexed (NativeSparseGroupGraph.graph records embed height planning) false
  have paths {u v} (path : Bottleneck.Path (NativeSCCDFS.Edge (NativeFinishProgram.ids P)) u v) :
      Bottleneck.Path (NativeSCCDFS.Edge graph) (localAddress records D u) (localAddress records D v) := by
    induction path with
    | nil => exact .nil _
    | cons arc rest ih => exact .cons ((global records embed height planning D Q physical fits cert joined clean z hz _ _).mp arc) ih
  intro x y edge back
  exact dag _ _ ((global records embed height planning D Q physical fits cert joined clean z hz _ _).mp edge) (paths back)

end UndirectedSSSP.NativeFinishSelected
