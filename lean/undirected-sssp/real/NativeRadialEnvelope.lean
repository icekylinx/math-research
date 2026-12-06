import NativeShellBudgets
import HostReference
import SSSP.GroupingCosts

/-! The directed envelope network before the wide-shell grid. Physical links
are indexed by original incidences, and a hard site's only contribution is its
terminal seed. A reverse search computes attained maxima on the literal graph. -/

namespace UndirectedSSSP.NativeRadialEnvelope

open scoped NNReal BigOperators
open NativeRoles (Table Edges)
open OriginalOutput (Incident OriginalWalk)
open Bottleneck (Path)
open SSSP.OrderedGrouping

variable {n m b k : Nat} {s : Fin n} {es : OriginalMarks.Original n m}
variable {p : OriginalMarks.Prepared es s k}

inductive Origin (n m : Nat) where
  | physical (dart : TruncatedPrim.Dart m)
  | host (guest : Fin n)

structure Link (n m : Nat) where
  tail : Fin n
  head : Fin n
  support : ℝ≥0
  origin : Origin n m

noncomputable section

structure Parameters where
  eta : ℝ≥0
  strong : ℝ≥0
  comparable : ℝ≥0

def distance (cache : Table n b) (x y : Fin n) (w : ℝ≥0) : ℝ≥0 :=
  (cache.get x).radius+w+(cache.get y).radius

def comparable (factor a b : ℝ≥0) : Bool :=
  decide (0<a ∧ 0<b ∧ a≤factor*b ∧ b≤factor*a)

def eligible (cache : Table n b) (p : Parameters) (x y : Fin n) (w detour : ℝ≥0) : Bool :=
  let a := cache.get x
  let b := cache.get y
  !a.hard && decide (detour ≤ p.eta*distance cache x y w) && !(NativeRoles.strong cache p.strong x y w) &&
    (b.hard || comparable p.comparable a.radius b.radius || decide (b.radius<a.radius))

/-- Direction depends only on the physical endpoints. Keeping one candidate
per original dart collapses the repeated role rows while preserving parallel IDs. -/
def physical (edges : Edges n m) (cache : Table n b) (p : Parameters) (detours : Vector ℝ≥0 m)
    (dart : TruncatedPrim.Dart m) : Option (Link n m) :=
  let e := edges.get dart.1
  let x := if dart.2 then e.right else e.left
  let y := if dart.2 then e.left else e.right
  if eligible cache p x y e.weight (detours.get dart.1) then
    some ⟨x,y,distance cache x y e.weight,.physical dart⟩ else none

/-- A soft site can consult the seed of its own hard host. Its physical
support uses the attaining site-host arm in the two directions. -/
def consult (cache : Table n b) (x : Fin n) : Option (Link n m) :=
  let a := cache.get x
  if a.hard then none else some ⟨x,a.host,a.radius+a.radius,.host x⟩

def links (edges : Edges n m) (cache : Table n b) (p : Parameters) (detours : Vector ℝ≥0 m) : List (Link n m) :=
  (OriginalRows.darts m).filterMap (physical edges cache p detours) ++
    (List.finRange n).filterMap (consult cache)

theorem links_size (edges : Edges n m) (cache : Table n b) (p : Parameters) (detours : Vector ℝ≥0 m) :
    (links edges cache p detours).length≤2*m+n := by
  rw [links,List.length_append]
  apply Nat.add_le_add
  · apply (List.length_filterMap_le _ _).trans
    have mass (ids : List (Fin m)) : (ids.flatMap fun id => [(id,false),(id,true)]).length=2*ids.length := by
      induction ids with
      | nil => rfl
      | cons i is ih => simp only [List.flatMap_cons,List.length_append,List.length_cons,List.length_nil,
          Nat.mul_succ,ih]; omega
    simpa only [OriginalRows.darts,mass,List.length_finRange] using (Nat.le_refl (2*m))
  · exact (List.length_filterMap_le _ _).trans_eq List.length_finRange

private theorem dart_endpoints (edges : Edges n m) (d : TruncatedPrim.Dart m) :
    let e := edges.get d.1
    Incident (OriginalRows.graph edges) d.1 (if d.2 then e.right else e.left) e.weight
      (if d.2 then e.left else e.right) := by
  obtain ⟨id,flip⟩ := d
  cases flip
  · exact ⟨_,rfl,rfl,.inl ⟨rfl,rfl⟩⟩
  · exact ⟨_,rfl,rfl,.inr ⟨rfl,rfl⟩⟩

theorem physical_from_original (edges : Edges n m) (cache : Table n b) (p : Parameters)
    (detours : Vector ℝ≥0 m) (d : TruncatedPrim.Dart m) {e : Link n m} (found : physical edges cache p detours d=some e) :
    e.origin=.physical d ∧ Incident (OriginalRows.graph edges) d.1 e.tail (edges.get d.1).weight e.head ∧
      e.support=distance cache e.tail e.head (edges.get d.1).weight ∧
      eligible cache p e.tail e.head (edges.get d.1).weight (detours.get d.1)=true := by
  let row := edges.get d.1
  let x := if d.2 then row.right else row.left
  let y := if d.2 then row.left else row.right
  change (if eligible cache p x y row.weight (detours.get d.1) then
    some ⟨x,y,distance cache x y row.weight,.physical d⟩ else none) = some e at found
  split at found
  · cases Option.some.inj found
    exact ⟨rfl,dart_endpoints edges d,rfl,by assumption⟩
  · contradiction

theorem physical_for_operation (edges : Edges n m) (cache : Table n b) (p : Parameters)
    (detours : Vector ℝ≥0 m) (op : NativeRoles.Operation edges)
    (admit : eligible cache p op.tail.site op.head.site (edges.get op.id).weight (detours.get op.id)=true) :
    ∃ (d : TruncatedPrim.Dart m) (link : Link n m), d.1=op.id ∧ link ∈ links edges cache p detours ∧
      link.origin=.physical d ∧ link.tail=op.tail.site ∧ link.head=op.head.site ∧
      link.support=(NativeDelays.operation 0 p.strong cache op).support := by
  obtain ⟨row,atId,_,ends⟩ := op.original
  have eq : edges.get op.id=row := Option.some.inj atId
  rw [←eq] at ends
  have origin (flip : Bool) (l : (if flip then (edges.get op.id).right else (edges.get op.id).left)=op.tail.site)
      (r : (if flip then (edges.get op.id).left else (edges.get op.id).right)=op.head.site) : ∃ link,
      physical edges cache p detours (op.id,flip)=some link ∧ link.origin=.physical (op.id,flip) ∧
      link.tail=op.tail.site ∧ link.head=op.head.site ∧ link.support=(NativeDelays.operation 0 p.strong cache op).support := by
    refine ⟨⟨op.tail.site,op.head.site,distance cache op.tail.site op.head.site (edges.get op.id).weight,
      .physical (op.id,flip)⟩,?_,rfl,rfl,rfl,?_⟩
    · simp only [physical,l,r,admit,ite_true]
    · exact (NativeDelays.row_support ..).symm
  have lift (flip : Bool) (l : (if flip then (edges.get op.id).right else (edges.get op.id).left)=op.tail.site)
      (r : (if flip then (edges.get op.id).left else (edges.get op.id).right)=op.head.site) :
      ∃ (d : TruncatedPrim.Dart m) (link : Link n m), d.1=op.id ∧ link ∈ links edges cache p detours ∧
        link.origin=.physical d ∧ link.tail=op.tail.site ∧ link.head=op.head.site ∧
        link.support=(NativeDelays.operation 0 p.strong cache op).support := by
    obtain ⟨edge,found,left,tail,head,price⟩ := origin flip l r
    have dart : (op.id,flip)∈OriginalRows.darts m :=
      List.mem_flatMap.mpr ⟨op.id,List.mem_finRange _,by cases flip <;> simp⟩
    exact ⟨(op.id,flip),edge,rfl,List.mem_append_left _ (List.mem_filterMap.mpr ⟨_,dart,found⟩),left,tail,head,price⟩
  rcases ends with ⟨l,r⟩ | ⟨l,r⟩
  · exact lift false l r
  · exact lift true r l

theorem hard_terminal (edges : Edges n m) (cache : Table n b) (p : Parameters)
    (detours : Vector ℝ≥0 m) {e : Link n m} (found : e∈links edges cache p detours) :
    (cache.get e.tail).hard=false := by
  rcases List.mem_append.mp found with phy | virtual
  · obtain ⟨id,_,found⟩ := List.mem_filterMap.mp phy
    have valid := (physical_from_original edges cache p detours id found).2.2.2
    simp only [eligible, Bool.and_eq_true] at valid
    simpa using valid.1.1.1
  · obtain ⟨v,_,found⟩ := List.mem_filterMap.mp virtual
    change (if (cache.get v).hard then none else some ⟨v,(cache.get v).host,
      (cache.get v).radius+(cache.get v).radius,.host v⟩) = some e at found
    split at found
    · contradiction
    · cases Option.some.inj found
      simpa using ‹¬ (cache.get v).hard=true›

theorem consult_to_hard (g : HardeningPipeline.Geometry es p) (x : Fin n) {link : Link n m}
    (found : consult (NativeRoles.table g) x=some link) :
    link.head=((NativeRoles.table g).get x).host ∧ g.stage.hard.get link.head=true := by
  let a := (NativeRoles.table g).get x
  change (if a.hard then none else some ⟨x,a.host,a.radius+a.radius,.host x⟩) = some link at found
  split at found
  · contradiction
  · cases Option.some.inj found
    exact ⟨rfl,(NativeRoles.host_sound g x).1⟩

end

abbrev Rows (n : Nat) := Vector (List (Fin n)) n

def insertLink (rows : Rows n) (edge : Link n m) : Rows n :=
  rows.set edge.head.val (edge.tail::rows.get edge.head) edge.head.isLt

def reverseRows (edges : List (Link n m)) : Rows n :=
  edges.foldl insertLink (Vector.replicate n [])

private theorem get_set {T : Type*} (a : Vector T n) (j i : Fin n) (v : T) :
    (a.set j.val v j.isLt).get i=if j=i then v else a.get i := by
  change (a.set j.val v j.isLt)[i.val]=if j=i then v else a[i.val]
  simp only [Vector.getElem_set,Fin.val_inj]

@[simp] private theorem get_replicate {T : Type*} (v : T) (i : Fin n) :
    (Vector.replicate n v).get i=v :=
  Vector.getElem_replicate _

theorem reverseRows_arc (edges : List (Link n m)) (x y : Fin n) :
    x∈(reverseRows edges).get y ↔ ∃ e∈edges,e.tail=x ∧ e.head=y := by
  have aux (es : List (Link n m)) (a : Rows n) :
      x∈(es.foldl insertLink a).get y ↔ x∈a.get y ∨ ∃ e∈es,e.tail=x ∧ e.head=y := by
    induction es generalizing a with
    | nil => simp
    | cons e es ih =>
      rw [List.foldl_cons,ih,insertLink,get_set]
      by_cases h : e.head=y
      · simp only [h,ite_true,List.mem_cons,exists_eq_or_imp]
        aesop
      · simp only [h,ite_false,List.mem_cons,exists_eq_or_imp]
        aesop
  simpa [reverseRows] using aux edges (Vector.replicate n [])

def mass (rows : Rows n) : Nat := ∑ x : Fin n, (rows.get x).length

theorem reverseRows_mass (edges : List (Link n m)) :
    mass (reverseRows edges)=edges.length := by
  have grows (a : Rows n) (e : Link n m) : mass (insertLink a e)=mass a+1 := by
    unfold mass
    rw [←Finset.sum_erase_add _ _ (Finset.mem_univ e.head),
      ←Finset.sum_erase_add _ _ (Finset.mem_univ e.head)]
    have eq : (∑ x ∈ (Finset.univ : Finset (Fin n)).erase e.head, ((insertLink a e).get x).length) =
        ∑ x ∈ (Finset.univ : Finset (Fin n)).erase e.head, (a.get x).length := by
      apply Finset.sum_congr rfl
      intro x hx
      rw [insertLink,get_set,ite_eq_right (Ne.symm (Finset.ne_of_mem_erase hx))]
    rw [eq,insertLink,get_set,ite_eq_left rfl]
    simp only [List.length_cons]
    omega
  have aux (es : List (Link n m)) (a : Rows n) :
      mass (es.foldl insertLink a)=mass a+es.length := by
    induction es generalizing a with
    | nil => simp
    | cons e tail ih => rw [List.foldl_cons,ih,grows]; simp; omega
  rw [reverseRows,aux]
  simp [mass]

abbrev Step (a : Rows n) := fun x y => x∈a.get y
abbrev Task (n : Nat) := Fin n × Fin n
abbrev Owners (n : Nat) := Vector (Option (Fin n)) n

def children (rows : Rows n) (p : Task n) : List (Task n) :=
  (rows.get p.1).map (fun x => (x,p.2))

private theorem child_mem (rows : Rows n) (p : Task n) (q : Task n) :
    q∈children rows p ↔ q.1∈rows.get p.1 ∧ q.2=p.2 := by
  obtain ⟨x,j⟩ := q
  simp [children,eq_comm]

structure Search (n : Nat) where
  owners : Owners n
  queue : List (Task n)
  pops : Nat := 0
  scans : Nat := 0

def addOwner (a : Owners n) (p : Task n) : Owners n :=
  a.set p.1.val (some p.2) p.1.isLt

def advance (rows : Rows n) (a : Search n) : Search n :=
  match a.queue with
  | [] => a
  | p::tail =>
    if (a.owners.get p.1).isNone then
      { owners := addOwner a.owners p, queue := children rows p ++ tail,
        pops := a.pops+1, scans := a.scans+(rows.get p.1).length }
    else { a with queue := tail, pops := a.pops+1 }

def drain (rows : Rows n) : Nat → Search n → Search n
  | 0, a => a
  | fuel+1, a => if a.queue.isEmpty then a else drain rows fuel (advance rows a)

private def unseen (a : Owners n) : Finset (Fin n) :=
  Finset.univ.filter (fun x => (a.get x).isNone)

private def unscanned (rows : Rows n) (a : Owners n) : Nat :=
  ∑ x ∈ unseen a, (rows.get x).length

private def potential (rows : Rows n) (a : Search n) : Nat :=
  a.queue.length + unscanned rows a.owners

private theorem unseen_add (a : Owners n) (p : Task n) :
    unseen (addOwner a p)= (unseen a).erase p.1 := by
  ext x
  by_cases same : p.1=x
  · subst x
    simp [unseen,addOwner,get_set]
  · simp [unseen,addOwner,get_set,same,Ne.symm same]

private theorem advance_paid (rows : Rows n) (a : Search n) (active : a.queue ≠ []) :
    potential rows (advance rows a)+1=potential rows a ∧
      (advance rows a).pops=a.pops+1 ∧
      (advance rows a).scans+unscanned rows (advance rows a).owners =
        a.scans+unscanned rows a.owners := by
  cases h : a.queue with
  | nil => contradiction
  | cons p tail =>
    by_cases new : (a.owners.get p.1).isNone=true
    · have mem : p.1∈unseen a.owners := Finset.mem_filter.mpr ⟨Finset.mem_univ _,new⟩
      have sum := Finset.add_sum_erase (unseen a.owners) (fun x => (rows.get x).length) mem
      simp [advance,h,new,potential,children,unscanned,unseen_add,←sum]
      omega
    · simp [advance,h,new,potential]; omega

variable {D : Type*} [LinearOrder D]

def higher (seed : Vector D n) (p q : Task n) : Prop := seed.get q.2 ≤ seed.get p.2

def covered (seed : Vector D n) (a : Search n) (p : Task n) : Prop :=
  p∈a.queue ∨ ∃ w,a.owners.get p.1=some w ∧ seed.get p.2≤seed.get w

structure Valid (rows : Rows n) (seed : Vector D n) (a : Search n) : Prop where
  sorted : a.queue.Pairwise (higher seed)
  before : ∀ x w,a.owners.get x=some w → ∀ q∈a.queue,seed.get q.2≤seed.get w
  reached : ∀ x w,a.owners.get x=some w → Path (Step rows) x w
  queued : ∀ q∈a.queue,Path (Step rows) q.1 q.2
  root : ∀ x,covered seed a (x,x)
  closed : ∀ x w,a.owners.get x=some w → ∀ q∈children rows (x,w),covered seed a q

private theorem hold_preserves (rows : Rows n) (seed : Vector D n) (a : Search n)
    (old : Valid rows seed a) {p : Task n} {tail : List (Task n)} (h : a.queue=p::tail)
    (stale : (a.owners.get p.1).isNone≠true) : Valid rows seed {a with queue:=tail,pops:=a.pops+1} := by
  have persists (q : Task n) (cq : covered seed a q) :
      covered seed {a with queue:=tail,pops:=a.pops+1} q := by
    rcases cq with offered | win
    · rw [h,List.mem_cons] at offered
      rcases offered with rfl | later
      · cases ow : a.owners.get q.1 with
        | none => simp [ow] at stale
        | some w => exact .inr ⟨w,ow,old.before _ _ ow _ (h ▸ List.mem_cons_self)⟩
      · exact .inl later
    · exact .inr win
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · exact List.Pairwise.of_cons (h ▸ old.sorted)
  · exact fun x w hw q hq => old.before x w hw q (h ▸ List.mem_cons_of_mem _ hq)
  · exact old.reached
  · exact fun q hq => old.queued q (h ▸ List.mem_cons_of_mem _ hq)
  · exact fun x => persists _ (old.root x)
  · exact fun x w hw q hq => persists _ (old.closed x w hw q hq)

private theorem visit_preserves (rows : Rows n) (seed : Vector D n) (a : Search n)
    (old : Valid rows seed a) {p : Task n} {tail : List (Task n)} (h : a.queue=p::tail)
    (fresh : (a.owners.get p.1).isNone=true) :
    Valid rows seed ⟨addOwner a.owners p, children rows p ++ tail, a.pops+1,
      a.scans+(rows.get p.1).length⟩ := by
  let next : Search n := ⟨addOwner a.owners p,children rows p++tail,a.pops+1,
    a.scans+(rows.get p.1).length⟩
  have headMem : p∈a.queue := h ▸ List.mem_cons_self
  have tailMem : ∀ q∈tail,q∈a.queue := fun q hq => h ▸ List.mem_cons_of_mem _ hq
  have ordered := List.pairwise_cons.mp (h ▸ old.sorted)
  have keep {x w : Fin n} (owner : a.owners.get x=some w) : next.owners.get x=some w := by
    have diff : p.1≠x := by
      intro same
      rw [same,owner] at fresh
      contradiction
    simpa [next,addOwner,get_set,diff] using owner
  have classify {x w : Fin n} (owner : next.owners.get x=some w) :
      (x=p.1 ∧ w=p.2) ∨ a.owners.get x=some w := by
    change (addOwner a.owners p).get x=some w at owner
    rw [addOwner,get_set] at owner
    split at owner
    · exact .inl ⟨(show p.1=x by assumption).symm, (Option.some.inj owner).symm⟩
    · exact .inr owner
  have persists (q : Task n) (cq : covered seed a q) : covered seed next q := by
    rcases cq with offered | ⟨w,hw,le⟩
    · rw [h,List.mem_cons] at offered
      rcases offered with rfl | later
      · exact .inr ⟨_,by simp [next,addOwner,get_set],le_rfl⟩
      · exact .inl (List.mem_append_right _ later)
    · exact .inr ⟨w,keep hw,le⟩
  change Valid rows seed next
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · apply List.pairwise_append.mpr
    refine ⟨List.pairwise_iff_forall_sublist.mpr ?_,ordered.2,?_⟩
    · intro x y xy
      have hx := (child_mem _ _ _).mp (xy.subset (by simp : x∈[x,y]))
      have hy := (child_mem _ _ _).mp (xy.subset (by simp : y∈[x,y]))
      simp [higher,hx.2,hy.2]
    · intro x hx y hy
      unfold higher
      rw [((child_mem _ _ _).mp hx).2]
      exact ordered.1 y hy
  · intro x w owner q hq
    rcases classify owner with ⟨rfl,rfl⟩ | ow
    · rcases List.mem_append.mp hq with ch | later
      · rw [((child_mem _ _ _).mp ch).2]
      · exact ordered.1 _ later
    · rcases List.mem_append.mp hq with ch | later
      · rw [((child_mem _ _ _).mp ch).2]
        exact old.before _ _ ow _ headMem
      · exact old.before _ _ ow _ (tailMem _ later)
  · intro x w owner
    rcases classify owner with ⟨rfl,rfl⟩ | ow
    · exact old.queued _ headMem
    · exact old.reached _ _ ow
  · intro q hq
    rcases List.mem_append.mp hq with ch | later
    · obtain ⟨edge,eq⟩ := (child_mem _ _ _).mp ch
      exact eq ▸ Path.cons edge (old.queued _ headMem)
    · exact old.queued _ (tailMem _ later)
  · exact fun x => persists _ (old.root x)
  · intro x w owner q hq
    rcases classify owner with ⟨rfl,rfl⟩ | ow
    · exact .inl (List.mem_append_left _ hq)
    · exact persists _ (old.closed _ _ ow _ hq)

private theorem advance_preserves (rows : Rows n) (seed : Vector D n)
    (a : Search n) (old : Valid rows seed a) : Valid rows seed (advance rows a) := by
  cases h : a.queue with
  | nil => simpa [advance,h] using old
  | cons p tail =>
    by_cases fresh : (a.owners.get p.1).isNone=true
    · simpa only [advance,h,ite_eq_left fresh] using visit_preserves rows seed a old h fresh
    · simpa only [advance,h,ite_eq_right fresh] using hold_preserves rows seed a old h fresh

theorem drain_correct (rows : Rows n) (seed : Vector D n) (a : Search n) (fuel : Nat)
    (old : Valid rows seed a) (enough : potential rows a≤fuel) :
    let z := drain rows fuel a
    z.queue=[] ∧ Valid rows seed z ∧ z.pops≤a.pops+fuel ∧ z.scans≤a.scans+unscanned rows a.owners := by
  induction fuel generalizing a with
  | zero =>
    have empty : a.queue=[] := List.length_eq_zero_iff.mp (by unfold potential at enough; omega)
    simp [drain,empty,old]
  | succ f ih =>
    by_cases empty : a.queue=[]
    · simp [drain,empty,old]
    · have nonempty : a.queue.isEmpty=false := List.isEmpty_eq_false_iff.mpr empty
      have pay := advance_paid rows a empty
      have left : potential rows (advance rows a)≤f := by omega
      obtain ⟨done,valid,pops,scans⟩ := ih _ (advance_preserves rows seed a old) left
      simp only [drain,nonempty,Bool.false_eq_true,ite_false]
      exact ⟨done,valid,by omega,by omega⟩

def seedOrder (seed : Vector D n) (x y : Fin n) : Bool :=
  decide (seed.get y≤seed.get x)

def initial {n : Nat} (xs : List (Fin n)) : Search n :=
  ⟨Vector.replicate n none,xs.map (fun x => (x,x)),0,0⟩

private theorem initial_valid (rows : Rows n) (seed : Vector D n) :
    Valid rows seed (initial (Costs.sort (seedOrder seed) (List.finRange n)).1) := by
  rw [Costs.sort_correct]
  have sorted := List.pairwise_mergeSort (le:=seedOrder seed)
    (fun a b c ab bc => by simp [seedOrder] at *; exact le_trans bc ab)
    (fun a b => by simp [seedOrder]; exact le_total (seed.get b) (seed.get a)) (List.finRange n)
  have all := List.mergeSort_perm (List.finRange n) (seedOrder seed)
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · change (List.map _ _).Pairwise _
    rw [List.pairwise_map]
    simpa [seedOrder,higher] using sorted
  · simp [initial]
  · simp [initial]
  · intro q qmem
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp qmem
    exact .nil _
  · intro x
    exact .inl (List.mem_map.mpr ⟨x,all.mem_iff.mpr (List.mem_finRange _),rfl⟩)
  · simp [initial]

def search (rows : Rows n) (seed : Vector D n) : Search n × Nat :=
  let sorted := Costs.sort (seedOrder seed) (List.finRange n)
  (drain rows (n+mass rows) (initial sorted.1),sorted.2)

def winner (r : Search n) (x : Fin n) : Fin n := (r.owners.get x).getD x

def maximum (seed : Vector D n) (r : Search n) (x : Fin n) : D := seed.get (winner r x)

private theorem search_valid (rows : Rows n) (seed : Vector D n) :
    let r := (search rows seed).1
    r.queue=[] ∧ Valid rows seed r ∧ r.pops≤n+mass rows ∧ r.scans≤mass rows := by
  let sorted := Costs.sort (seedOrder seed) (List.finRange n)
  have same := List.Perm.length_eq (List.mergeSort_perm (List.finRange n) (seedOrder seed))
  have length : sorted.1.length=n := by simp [sorted,Costs.sort_correct]
  have count : unscanned rows (initial sorted.1).owners=mass rows := by
    have full : unseen (initial sorted.1).owners=Finset.univ := by
      ext x; simp [unseen,initial]
    simp [unscanned,full,mass]
  have enough : potential rows (initial sorted.1) ≤ n+mass rows := by
    simp [potential,initial,length,show unscanned rows (Vector.replicate n none)=mass rows from count]
  obtain ⟨done,valid,pops,scans⟩ :=
    drain_correct rows seed (initial sorted.1) (n+mass rows) (initial_valid rows seed) enough
  rw [count] at scans
  change (drain rows (n+mass rows) (initial sorted.1)).queue=[] ∧
    Valid rows seed (drain rows (n+mass rows) (initial sorted.1)) ∧
    (drain rows (n+mass rows) (initial sorted.1)).pops≤n+mass rows ∧
    (drain rows (n+mass rows) (initial sorted.1)).scans≤mass rows
  simp only [initial,Nat.zero_add] at pops scans ⊢
  exact ⟨done,valid,pops,scans⟩

private theorem committed {r : Search n} {rows : Rows n} {seed : Vector D n}
    (old : Valid rows seed r) (empty : r.queue=[]) (x : Fin n) :
    r.owners.get x=some (winner r x) := by
  obtain ⟨v,hv,_⟩ := (old.root x).resolve_left (by simp [empty])
  simp [winner,hv]

/-- The winner is a concrete seed at the end of a directed path. Its value
dominates every other seed reached by a directed path from the same site. -/
theorem search_exact (rows : Rows n) (seed : Vector D n) (x : Fin n) :
    let r := (search rows seed).1
    Path (Step rows) x (winner r x) ∧
      ∀ y, Path (Step rows) x y → seed.get y ≤ maximum seed r x := by
  obtain ⟨done,valid,_,_⟩ := search_valid rows seed
  let r := (search rows seed).1
  have owns : ∀ v,r.owners.get v=some (winner r v) := committed valid done
  have self (v : Fin n) : seed.get v≤maximum seed r v := by
    obtain ⟨w,hw,le⟩ := (valid.root v).resolve_left (by simp [done])
    unfold maximum
    rwa [←Option.some.inj (hw.symm.trans (owns v))]
  refine ⟨valid.reached _ _ (owns x),fun y route => ?_⟩
  induction route with
  | nil => exact self _
  | @cons x y z edge rest ih =>
    have member : (x,winner r y)∈children rows (y,winner r y) := (child_mem _ _ _).mpr ⟨edge,rfl⟩
    obtain ⟨w,hw,le⟩ := (valid.closed _ _ (owns y) _ member).resolve_left (by simp [done])
    have dom : maximum seed r y≤maximum seed r x := by
      unfold maximum
      rwa [←Option.some.inj (hw.symm.trans (owns x))]
    exact ih.trans dom

theorem search_cost (rows : Rows n) (seed : Vector D n) (height : Nat) (fit : n≤2^height) :
    (search rows seed).2≤n*height ∧
      (search rows seed).1.pops≤n+mass rows ∧ (search rows seed).1.scans≤mass rows := by
  obtain ⟨_,_,pops,scans⟩ := search_valid rows seed
  refine ⟨?_,pops,scans⟩
  simpa only [search,List.length_finRange] using
    Costs.sort_comparisons (seedOrder seed) height (List.finRange n) (by simpa using fit)

def Directed (edges : List (Link n m)) (x y : Fin n) : Prop :=
  ∃ e∈edges,e.tail=x ∧ e.head=y

theorem directed_iff (edges : List (Link n m)) (x y : Fin n) :
    Step (reverseRows edges) x y ↔ Directed edges x y :=
  reverseRows_arc edges x y

inductive SupportWalk (edges : List (Link n m)) : Fin n → Fin n → ℝ≥0 → Prop
  | nil (x) : SupportWalk edges x x 0
  | cons {e : Link n m} {z c} : e∈edges → SupportWalk edges e.head z c →
      SupportWalk edges e.tail z (e.support+c)

theorem SupportWalk.path {edges : List (Link n m)} {x y : Fin n} {c : ℝ≥0}
    (q : SupportWalk edges x y c) : Path (Directed edges) x y := by
  induction q with
  | nil => exact .nil _
  | cons e _ ih => exact .cons ⟨_,e,rfl,rfl⟩ ih

theorem exists_support {edges : List (Link n m)} {x y : Fin n}
    (q : Path (Directed edges) x y) : ∃ c, SupportWalk edges x y c := by
  induction q with
  | nil => exact ⟨0,.nil _⟩
  | cons link _ ih =>
    obtain ⟨e,he,rfl,rfl⟩ := link
    obtain ⟨c,hc⟩ := ih
    exact ⟨e.support+c,.cons he hc⟩

noncomputable section

theorem eligible_iff (cache : Table n b) (p : Parameters) (x y : Fin n) (w d : ℝ≥0) :
    eligible cache p x y w d=true ↔ (cache.get x).hard=false ∧ d≤p.eta*distance cache x y w ∧
      w<p.strong*((cache.get x).radius+(cache.get y).radius) ∧
      ((cache.get y).hard=true ∨ comparable p.comparable (cache.get x).radius (cache.get y).radius=true ∨
        (cache.get y).radius<(cache.get x).radius) := by
  unfold eligible NativeRoles.strong
  simp [and_assoc,or_assoc,not_le]

theorem hard_radius (g : HardeningPipeline.Geometry es p) (v : Fin n) (marked : g.stage.hard.get v=true) :
    ((NativeRoles.table g).get v).radius=0 :=
  NativeDelays.hard_radius_zero g v (by simpa only [NativeRoles.table_read] using marked)

theorem hard_host_self (g : HardeningPipeline.Geometry es p) (positive : ∀ i,0<(es i).cost)
    (v : Fin n) (marked : g.stage.hard.get v=true) : ((NativeRoles.table g).get v).host=v := by
  have nontrivial {x y : Fin n} {w : ℝ≥0}
      (route : OriginalWalk (OriginalRows.graph (HardeningPipeline.edges es)) x y w) (different : x≠y) :
      0<w := by
    cases route with
    | nil => exact (different rfl).elim
    | @snoc u v a weight id prior edge _ =>
      obtain ⟨row,hit,cost,_⟩ := edge
      have read : (HardeningPipeline.edges es).get id=row := Option.some.inj hit
      have step : 0<weight := by
        rw [←cost,←read]
        simpa using positive id
      exact add_pos_of_nonneg_of_pos zero_le step
  by_contra different
  have pos := nontrivial (NativeRoles.host_sound g v).2 different
  simp [hard_radius g v marked] at pos

/-- The literal natural support is attained by an original walk between the
cached hosts, also for a consultation, whose support uses the arm twice. -/
theorem support_lifts (g : HardeningPipeline.Geometry es p) (positive : ∀ i,0<(es i).cost)
    (params : Parameters) (detours : Vector ℝ≥0 m) {e : Link n m}
    (member : e∈links (HardeningPipeline.edges es) (NativeRoles.table g) params detours) :
    OriginalWalk (OriginalRows.graph (HardeningPipeline.edges es))
      ((NativeRoles.table g).get e.tail).host ((NativeRoles.table g).get e.head).host e.support := by
  rcases List.mem_append.mp member with original | host
  · obtain ⟨dart,_,found⟩ := List.mem_filterMap.mp original
    obtain ⟨_,inc,support,_⟩ := physical_from_original _ _ _ _ _ found
    have left := (NativeRoles.host_sound g e.tail).2
    have right := HostReference.reverse_walk (NativeRoles.host_sound g e.head).2
    rw [support,distance]
    exact (left.snoc inc trivial).append right
  · obtain ⟨v,_,found⟩ := List.mem_filterMap.mp host
    obtain ⟨head,hard⟩ := consult_to_hard g v found
    rw [hard_host_self g positive e.head hard,head]
    let a := (NativeRoles.table g).get v
    change (if a.hard then none else some ⟨v,a.host,a.radius+a.radius,.host v⟩)=some e at found
    split at found
    · contradiction
    · cases Option.some.inj found
      have arm := (NativeRoles.host_sound g v).2
      exact arm.append (HostReference.reverse_walk arm)

theorem head_radius_le_support (g : HardeningPipeline.Geometry es p)
    (params : Parameters) (detours : Vector ℝ≥0 m) {e : Link n m}
    (member : e∈links (HardeningPipeline.edges es) (NativeRoles.table g) params detours) :
    ((NativeRoles.table g).get e.head).radius≤e.support := by
  rcases List.mem_append.mp member with original | virtual
  · obtain ⟨dart,_,found⟩ := List.mem_filterMap.mp original
    obtain ⟨_,_,support,_⟩ := physical_from_original _ _ _ _ _ found
    rw [support,distance]
    exact le_add_of_nonneg_left zero_le
  · obtain ⟨v,_,found⟩ := List.mem_filterMap.mp virtual
    rw [hard_radius g _ (consult_to_hard g v found).2]
    exact zero_le

/-- A named auxiliary witness gives cost at most physical support plus its
detour. The literal cutoff turns this into the envelope's Lipschitz limit. -/
theorem named_lipschitz (g : HardeningPipeline.Geometry es p) (positive : ∀ i,0<(es i).cost)
    (params : Parameters) (detours : Vector ℝ≥0 m) (J : Fin n → ℝ≥0)
    (named : ∀ (id : Fin m) (x y : Fin n),
      Incident (OriginalRows.graph (HardeningPipeline.edges es)) id x ((HardeningPipeline.edges es).get id).weight y →
      detours.get id≤params.eta*distance (NativeRoles.table g) x y ((HardeningPipeline.edges es).get id).weight →
      J ((NativeRoles.table g).get y).host≤J ((NativeRoles.table g).get x).host+
        (distance (NativeRoles.table g) x y ((HardeningPipeline.edges es).get id).weight+detours.get id))
    {e : Link n m} (member : e∈links (HardeningPipeline.edges es) (NativeRoles.table g) params detours) :
    J ((NativeRoles.table g).get e.head).host≤J ((NativeRoles.table g).get e.tail).host+(1+params.eta)*e.support := by
  rcases List.mem_append.mp member with original | virtual
  · obtain ⟨dart,_,found⟩ := List.mem_filterMap.mp original
    obtain ⟨_,inc,support,accepted⟩ := physical_from_original _ _ _ _ _ found
    have cutoff := (eligible_iff _ _ _ _ _ _).mp accepted |>.2.1
    rw [support,add_mul,one_mul]
    exact (named _ _ _ inc cutoff).trans (add_le_add_right (add_le_add_right cutoff _) _)
  · obtain ⟨v,_,found⟩ := List.mem_filterMap.mp virtual
    obtain ⟨head,hard⟩ := consult_to_hard g v found
    rw [hard_host_self g positive e.head hard,head]
    let a := (NativeRoles.table g).get v
    change (if a.hard then none else some ⟨v,a.host,a.radius+a.radius,.host v⟩)=some e at found
    split at found
    · contradiction
    · cases Option.some.inj found
      exact le_add_of_nonneg_right zero_le

def seeds (cache : Table n b) (A : Fin n → ℝ≥0) (f : Vector ℝ≥0 n) : Vector ℝ≥0 n :=
  Vector.ofFn (fun x => A (cache.get x).host+f.get x)

@[simp] theorem seeds_get (cache : Table n b) (A : Fin n → ℝ≥0) (f : Vector ℝ≥0 n) (x : Fin n) :
    (seeds cache A f).get x=A (cache.get x).host+f.get x :=
  Vector.getElem_ofFn _

def rangedSearch (edges : Edges n m) (cache : Table n b) (params : Parameters)
    (detours : Vector ℝ≥0 m) (A : Fin n → ℝ≥0) (f : Vector ℝ≥0 n) : Search n × Nat :=
  search (reverseRows (links edges cache params detours)) (seeds cache A f)

def envelope (edges : Edges n m) (cache : Table n b) (params : Parameters)
    (detours : Vector ℝ≥0 m) (A : Fin n → ℝ≥0) (f : Vector ℝ≥0 n) : Vector ℝ≥0 n :=
  let r := (rangedSearch edges cache params detours A f).1
  Vector.ofFn (maximum (seeds cache A f) r)

theorem envelope_exact (edges : Edges n m) (cache : Table n b) (params : Parameters) (detours : Vector ℝ≥0 m)
    (A : Fin n → ℝ≥0) (f : Vector ℝ≥0 n) (x : Fin n) :
    let net := links edges cache params detours
    let Z := (envelope edges cache params detours A f).get x
    Path (Directed net) x (winner (rangedSearch edges cache params detours A f).1 x) ∧
      Z=(seeds cache A f).get (winner (rangedSearch edges cache params detours A f).1 x) ∧
      ∀ y,Path (Directed net) x y → (seeds cache A f).get y≤Z := by
  let net := links edges cache params detours
  let rows := reverseRows net
  let seed := seeds cache A f
  let r := (search rows seed).1
  obtain ⟨reached,dom⟩ := search_exact rows seed x
  have z : (envelope edges cache params detours A f).get x=maximum seed r x :=
    Vector.getElem_ofFn _
  refine ⟨reached.mono (fun a => (directed_iff net _ _).1 a),z,?_⟩
  intro y path
  rw [z]
  exact dom y (path.mono (fun a => (directed_iff net _ _).2 a))

theorem envelope_cost (edges : Edges n m) (cache : Table n b) (params : Parameters) (detours : Vector ℝ≥0 m)
    (A : Fin n → ℝ≥0) (f : Vector ℝ≥0 n) (height : Nat) (fit : n≤2^height) :
    let r := rangedSearch edges cache params detours A f
    r.2≤n*height ∧ r.1.pops≤2*n+2*m ∧ r.1.scans≤2*m+n := by
  obtain ⟨sort,pops,scans⟩ := search_cost (reverseRows (links edges cache params detours))
    (seeds cache A f) height fit
  rw [reverseRows_mass] at pops scans
  have size := links_size edges cache params detours
  dsimp [rangedSearch]
  exact ⟨sort,by omega,by omega⟩

theorem sandwiched (edges : Edges n m) (cache : Table n b) (params : Parameters) (detours : Vector ℝ≥0 m)
    (J A : Fin n → ℝ≥0) (f : Vector ℝ≥0 n) (D : ℝ≥0) (one : 1≤D)
    (bounds : ∀ q,J q≤A q ∧ A q≤D*J q) (x : Fin n) :
    let Z := (envelope edges cache params detours J f).get x
    let Zhat := (envelope edges cache params detours A f).get x
    Z≤Zhat ∧ Zhat≤D*Z := by
  obtain ⟨pathJ,foundJ,domJ⟩ := envelope_exact edges cache params detours J f x
  obtain ⟨pathA,foundA,domA⟩ := envelope_exact edges cache params detours A f x
  refine ⟨?_,?_⟩
  · rw [foundJ]
    apply le_trans _ (domA _ pathJ)
    simp only [seeds_get]
    exact add_le_add_left (bounds _).1 _
  · rw [foundA]
    apply le_trans _ (mul_le_mul_of_nonneg_left (domJ _ pathA) zero_le)
    simp only [seeds_get,mul_add]
    exact add_le_add (bounds _).2 (le_mul_of_one_le_left zero_le one)

theorem lipschitz_walk {edges : List (Link n m)} (cache : Table n b)
    (J : Fin n → ℝ≥0) (C : ℝ≥0)
    (Jstep : ∀ e∈edges, J (cache.get e.head).host≤J (cache.get e.tail).host+C*e.support)
    (radial : ∀ e∈edges, (cache.get e.head).radius≤e.support)
    {x y : Fin n} {cost : ℝ≥0} (walk : SupportWalk edges x y cost) :
    J (cache.get y).host≤J (cache.get x).host+C*cost ∧ (cache.get y).radius≤(cache.get x).radius+cost := by
  induction walk with
  | nil => simp
  | @cons e z c arc path ih =>
    rw [mul_add,←add_assoc,←add_assoc]
    exact ⟨ih.1.trans (add_le_add_left (Jstep e arc) _),
      ih.2.trans (add_le_add_left ((radial e arc).trans (le_add_of_nonneg_left zero_le)) _)⟩

/-- The upper bound uses the directed attenuation premise from the
manuscript. The supplied seed table need only bound the exact host prices. -/
theorem enclosure (g : HardeningPipeline.Geometry es p) (params : Parameters) (detours : Vector ℝ≥0 m)
    (J A : Fin n → ℝ≥0) (f : Vector ℝ≥0 n) (D P : ℝ≥0) (one : 1≤D)
    (bounds : ∀ q,J q≤A q ∧ A q≤D*J q)
    (base : ∀ v,f.get v≤((NativeRoles.table g).get v).radius)
    (lipschitz : ∀ e∈links (HardeningPipeline.edges es) (NativeRoles.table g) params detours,
      J ((NativeRoles.table g).get e.head).host≤J ((NativeRoles.table g).get e.tail).host+(1+params.eta)*e.support)
    (attenuation : ∀ x y,Path (Directed (links (HardeningPipeline.edges es) (NativeRoles.table g) params detours)) x y →
      ∃ cost, SupportWalk (links (HardeningPipeline.edges es) (NativeRoles.table g) params detours) x y cost ∧
        cost≤P*((NativeRoles.table g).get x).radius)
    (x : Fin n) :
    let z := (envelope (HardeningPipeline.edges es) (NativeRoles.table g) params detours J f).get x
    let zhat := (envelope (HardeningPipeline.edges es) (NativeRoles.table g) params detours A f).get x
    let host := J ((NativeRoles.table g).get x).host
    let r := ((NativeRoles.table g).get x).radius
    let F := (2+params.eta)*P+1
    host≤z ∧ z≤host+F*r ∧ z≤zhat ∧ zhat≤D*z := by
  let G := HardeningPipeline.edges es
  let cache := NativeRoles.table g
  obtain ⟨reach,eq,dom⟩ := envelope_exact G cache params detours J f x
  obtain ⟨cost,route,len⟩ := attenuation _ _ reach
  have changes := lipschitz_walk cache J (1+params.eta) lipschitz (fun _ e => head_radius_le_support g _ _ e) route
  refine ⟨?_,?_,sandwiched G cache params detours J A f D one bounds x⟩
  · exact (le_add_of_nonneg_right (show 0≤f.get x from zero_le)).trans (by simpa [cache] using dom x (.nil _))
  · rw [eq,seeds_get]
    have a := mul_le_mul_of_nonneg_left len (show 0≤2+params.eta from zero_le)
    let r := (cache.get x).radius
    let host := J (cache.get x).host
    calc
      _ ≤ (host+(1+params.eta)*cost)+(r+cost) := add_le_add changes.1 ((base _).trans changes.2)
      _ = host+((2+params.eta)*cost+r) := by ring
      _ ≤ host+((2+params.eta)*(P*r)+r) := add_le_add_right (add_le_add_left a r) host
      _ = host+((2+params.eta)*P+1)*r := by ring

structure WideBudgets (n : Nat) where
  base : Vector ℝ≥0 n
  prices : NativeShellBudgets.CachedPrices n
  sites : Vector NativeShellBudgets.Coordinate n

/-- The numerical stem compiler consumes the cached envelope and reuses
the same prefix budget table used to seed the search. -/
def compileBudgets (g : HardeningPipeline.Geometry es p) (params : Parameters) (detours : Vector ℝ≥0 m)
    (arm bottleneck : Vector ℝ≥0 n) (D : ℝ≥0) : WideBudgets n :=
  let cache := NativeRoles.table g
  let f := NativeShellBudgets.baseTable cache
  let prices : NativeShellBudgets.CachedPrices n :=
    ⟨arm,envelope (HardeningPipeline.edges es) cache params detours arm.get f,bottleneck⟩
  ⟨f,prices,Vector.ofFn (fun v => NativeShellBudgets.coordinates D (NativeShellBudgets.siteInput cache f prices v))⟩

theorem compiled_read (g : HardeningPipeline.Geometry es p) (params : Parameters) (detours : Vector ℝ≥0 m)
    (arm bottleneck : Vector ℝ≥0 n) (D : ℝ≥0) (v : Fin n) :
    let out := compileBudgets g params detours arm bottleneck D
    out.sites.get v=NativeShellBudgets.coordinates D
      (NativeShellBudgets.siteInput (NativeRoles.table g) out.base out.prices v) :=
  Vector.getElem_ofFn v.isLt

theorem compiled_bounds (g : HardeningPipeline.Geometry es p) (params : Parameters) (detours : Vector ℝ≥0 m)
    (arm bottleneck : Vector ℝ≥0 n) (J : Fin n → ℝ≥0) (D h P : ℝ≥0) (one : 1≤D)
    (bounds : ∀ q,J q≤arm.get q ∧ arm.get q≤D*J q)
    (armBounds : ∀ q,bottleneck.get q≤arm.get q ∧ arm.get q≤D*h*bottleneck.get q)
    (base : ∀ v,(NativeShellBudgets.baseTable (NativeRoles.table g)).get v≤((NativeRoles.table g).get v).radius)
    (lipschitz : ∀ e∈links (HardeningPipeline.edges es) (NativeRoles.table g) params detours,
      J ((NativeRoles.table g).get e.head).host≤J ((NativeRoles.table g).get e.tail).host+(1+params.eta)*e.support)
    (attenuation : ∀ x y,Path (Directed (links (HardeningPipeline.edges es) (NativeRoles.table g) params detours)) x y →
      ∃ cost, SupportWalk (links (HardeningPipeline.edges es) (NativeRoles.table g) params detours) x y cost ∧
        cost≤P*((NativeRoles.table g).get x).radius)
    (v : Fin n) :
    let F := (2+params.eta)*P+1
    let out := compileBudgets g params detours arm bottleneck D
    let x := NativeShellBudgets.siteInput (NativeRoles.table g) out.base out.prices v
    let r := out.sites.get v
    x.base≤r.g ∧ r.g≤x.radius ∧ r.rStar≤r.X ∧ r.X≤3*x.envelope ∧
      r.X≤(D*h+2)*r.rStar ∧ x.envelope≤2*D*F*r.X := by
  intro F out x r
  let cache := NativeRoles.table g
  let f := NativeShellBudgets.baseTable cache
  let edges := HardeningPipeline.edges es
  have seed : x.arm+x.base≤x.envelope := by
    change arm.get (cache.get v).host+f.get v≤(envelope edges cache params detours arm.get f).get v
    simpa only [seeds_get] using (envelope_exact edges cache params detours arm.get f v).2.2 v (.nil _)
  obtain ⟨_,Zbound,_,factor⟩ := enclosure g params detours J arm.get f D P one bounds base lipschitz attenuation v
  have upper : x.envelope≤D*x.arm+D*F*x.radius := calc
    x.envelope ≤ _ := factor
    _ ≤ D*(x.arm+F*x.radius) :=
      mul_le_mul_of_nonneg_left (Zbound.trans (add_le_add_left (bounds _).1 _)) zero_le
    _ = D*x.arm+D*F*x.radius := by ring
  have fone : 1≤F := le_add_of_nonneg_left zero_le
  obtain ⟨gmin,gmax⟩ := NativeShellBudgets.g_bounds D x (base v) (NativeShellBudgets.base_hard cache v)
  obtain ⟨rmin,Xmax,rmax⟩ := NativeShellBudgets.span D h x seed (armBounds _).1 (armBounds _).2
  have hatMax := NativeShellBudgets.envelope_X D F one fone x (NativeDelays.hard_radius_zero g v) upper
  have rDef : r=NativeShellBudgets.coordinates D x := compiled_read g params detours arm bottleneck D v
  rw [rDef]
  exact ⟨gmin,gmax,rmin,Xmax,rmax,hatMax⟩

end

end UndirectedSSSP.NativeRadialEnvelope
