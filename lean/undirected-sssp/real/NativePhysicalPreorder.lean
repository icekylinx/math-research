import NativeCatalogTours
import NativeCertificateCompile
import NativeForestVolume

/-! Share the physical preorder across the entire native forest.
Successor and interval vectors pass through the roots. Every descriptor
inherits the restriction of this single stream to its own leaves. -/

namespace UndirectedSSSP.NativePhysicalPreorder
open NativeMergeHierarchy (Tree State Valid)
open NativeCertificateOrder (start roster)
open NativeCertificatePointers (Table)
open NativeClockGaps (Anchors)
open OriginalOutput (Graph)
open scoped NNReal
variable {n : Nat} {I W V J : Type*}

structure Sweep (n : Nat) where
  sites : List (Fin n)
  reads : Nat
  writes : Nat

def scan (state : State n I W) : List (Fin n) → Vector Nat n → Table n → Sweep n
  | [],_,_ => ⟨[],0,0⟩
  | r::rest,rank,next =>
    match state.trees.get r with
    | none => scan state rest rank next
    | some t =>
      let one := NativeCertificateCompile.run t 0 rank next (start t).val
      let tail := scan state rest one.1 one.2.1.next
      ⟨one.2.2++tail.sites,one.2.1.reads+tail.reads,one.2.1.writes+tail.writes⟩

def run (state : State n I W) := scan state (List.finRange n) (Vector.replicate n 0) (Vector.replicate n none)

variable {G : Graph V ℝ≥0 J} {pts : Anchors (Fin n) V}
variable (state : State n I W) (valid : Valid state) (legs : NativeCertificateOrder.Edges state G pts)

theorem scan_sites (rs : List (Fin n)) (rank : Vector Nat n) (next : Table n) :
    (scan state rs rank next).sites=rs.flatMap (roster state valid legs) := by
  induction rs generalizing rank next with
  | nil => rfl
  | cons r rest ih =>
    cases read : state.trees.get r with
    | none => simp [scan,read,NativeCertificateOrder.roster_empty state valid legs r read,ih]
    | some t =>
      have interpreted := NativeCertificateCompile.exact t (NativeCertificateTour.attach t (legs r t read))
        (valid.joined r t read) (valid.unique r t read) (start t).val (start t).property 0 rank next
      simp only [scan,read,List.flatMap_cons,ih,interpreted,NativeCertificateOrder.roster_at state valid legs r t read]

def links (rs : List (Fin n)) := (rs.filterMap state.trees.get).flatMap Tree.links
def leaves (rs : List (Fin n)) := (rs.filterMap state.trees.get).flatMap Tree.leaves

theorem scan_counts (rs : List (Fin n)) (rank : Vector Nat n) (next : Table n) :
    let out := scan state rs rank next
    out.reads=(links state rs).length ∧ out.writes=(leaves state rs).length+2*(links state rs).length := by
  induction rs generalizing rank next with
  | nil => exact ⟨rfl,rfl⟩
  | cons r rest ih =>
    cases read : state.trees.get r with
    | none => simpa [scan,links,leaves,read] using ih rank next
    | some t =>
      let out := NativeCertificateCompile.run t 0 rank next (start t).val
      have localCount := NativeCertificateCompile.counts t 0 rank next (start t).val
      have tail := ih out.1 out.2.1.next
      change out.2.1.reads=_ ∧ out.2.1.writes=_ ∧ out.2.1.length=_ at localCount
      simp only [scan,read,List.filterMap_cons,links,leaves, List.flatMap_cons,List.length_append]
      change out.2.1.reads+_=_ ∧ out.2.1.writes+_=_
      rw [show (scan state rest out.1 out.2.1.next).reads=_ from tail.1,
        show (scan state rest out.1 out.2.1.next).writes=_ from tail.2,localCount.1,localCount.2.1]
      simp only [links,leaves]
      constructor
      · trivial
      · ring

include valid legs in
theorem partition : (run state).sites.Perm (List.finRange n) := by
  change (scan state _ _ _).sites.Perm _
  rw [scan_sites state valid legs]
  have nd : ((List.finRange n).flatMap (roster state valid legs)).Nodup := by
    apply List.nodup_flatMap.2
    constructor
    · exact fun r _ => NativeCertificateOrder.roster_nodup state valid legs r
    · apply (List.nodup_finRange n).imp
      intro r j different
      apply List.disjoint_left.mpr
      intro x xr xj
      exact different (((NativeCertificateOrder.roster_mem state valid legs r x).mp xr).symm.trans
        ((NativeCertificateOrder.roster_mem state valid legs j x).mp xj))
  apply (List.perm_ext_iff_of_nodup nd (List.nodup_finRange n)).mpr
  intro x
  exact ⟨fun _ => List.mem_finRange x,fun _ => List.mem_flatMap.mpr ⟨_,List.mem_finRange _,
    (NativeCertificateOrder.roster_mem state valid legs _ x).mpr rfl⟩⟩

include valid in
theorem counts :
    (run state).reads=((NativeMergeHierarchy.forest state).flatMap Tree.links).length ∧
    (run state).writes=n+2*(run state).reads := by
  have got := scan_counts state (List.finRange n) (Vector.replicate n 0) (Vector.replicate n none)
  change (run state).reads=_ ∧ (run state).writes=_ at got
  have slots : (leaves state (List.finRange n)).length=n :=
    (NativeForestVolume.all_names state valid).length_eq.trans List.length_finRange
  exact ⟨got.1,by rw [got.2,slots,got.1]⟩

private theorem single {A B : Type*} [DecidableEq A] (f : A → List B) (p : B→Bool)
    (root : A) (rs : List A) (unique : rs.Nodup) (seen : root∈rs)
    (away : ∀r,r≠root → (f r).filter p=[]) : (rs.flatMap f).filter p=(f root).filter p := by
  induction rs with
  | nil => contradiction
  | cons r rest ih =>
    rw [List.flatMap_cons,List.filter_append]
    by_cases same : r=root
    · subst r
      have absent := (List.nodup_cons.mp unique).1
      have gone : (rest.flatMap f).filter p=[] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro x belongs
        obtain ⟨inside,px⟩ := List.mem_filter.mp belongs
        obtain ⟨j,inRest,atJ⟩ := List.mem_flatMap.mp inside
        have bad := List.mem_filter.mpr (And.intro atJ px)
        rw [away j (fun eq => absent (eq ▸ inRest))] at bad
        exact List.not_mem_nil bad
      rw [gone,List.append_nil]
    · rw [away r same,List.nil_append]
      exact ih (List.nodup_cons.mp unique).2 ((List.mem_cons.mp seen).resolve_left (Ne.symm same))

theorem restriction (r : Fin n) (p : Fin n→Bool) (inside : ∀x,p x=true → x∈roster state valid legs r) :
    (run state).sites.filter p=(roster state valid legs r).filter p := by
  change ((scan state _ _ _).sites.filter p)=_
  rw [scan_sites state valid legs]
  apply single _ _ r _ (List.nodup_finRange n) (List.mem_finRange r)
  intro j diff
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro x selected
  have known := List.mem_filter.mp selected
  exact diff (((NativeCertificateOrder.roster_mem state valid legs j x).mp known.1).symm.trans
    ((NativeCertificateOrder.roster_mem state valid legs r x).mp (inside x known.2)))

open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupKeys (Member)
variable {m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s}

theorem catalog (q : mask.Quotient) (limit : Nat) (a : Member (NativeShadowMerge.records q limit)) :
    (run (NativeIntegerRouting.state (NativeShadowMerge.records q limit))).sites.filter
      (fun x => decide (x∈a.val.tree.leaves))=(NativeCatalogTours.localData q limit a).order := by
  let state := NativeIntegerRouting.state (NativeShadowMerge.records q limit)
  let good := NativeIntegerRouting.good (NativeShadowMerge.records q limit)
  let legs := NativeRecordLegs.edges q limit
  let localData := NativeCatalogTours.localData q limit a
  obtain ⟨r,t,read,saved⟩ := NativeCatalogTours.global_order q limit a
  have rows : (roster state good legs r).filter (fun x => decide (x∈a.val.tree.leaves))=localData.order := by
    rw [NativeCertificateOrder.roster_at _ _ _ r t read]
    exact saved
  have where_ (x) (selected : decide (x∈a.val.tree.leaves)=true) : x∈roster state good legs r := by
    have member := (localData.cert.tour_visits localData.joined localData.entry localData.located).mem_iff.mpr (of_decide_eq_true selected)
    have hit : x∈localData.order := member
    rw [←rows] at hit
    exact (List.mem_filter.mp hit).1
  exact (restriction state good legs r _ where_).trans rows

end UndirectedSSSP.NativePhysicalPreorder
