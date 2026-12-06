import ReferenceDetours

/-! Recover actual owner arms by one multi-root traversal of the retained
reference tree after removing the selected corridor cuts. The traversal
carries the exact path price and maximum edge from its own pivot. -/

noncomputable section

namespace UndirectedSSSP.ReferenceOwners

open scoped NNReal
open OriginalOutput (Incident OriginalWalk)
open ReferenceDetours (Arm Arms Host Pivot)
open ReferenceCorridors (EdgeId)
open Discovery (Record)

variable {n m k : Nat} {s : Fin n} {es : OriginalMarks.Original n m}
  {p : OriginalMarks.Prepared es s k} {g : HardeningPipeline.Geometry es p}
  {included : ∀ x, OriginalMarks.selected p x=true → g.stage.hard.get x=true}

local notation "Result" => ReferencePivots.Result g included

private abbrev reduced (out : Result) := HostReferencePairs.reduce out.reference.edges

def cutIds (out : Result) : List (EdgeId out) :=
  (ReferenceCorridors.compile out).map (fun cut => cut.edge.1)

private def namedIdsInto {n m : Nat} : MSTTreeBuilder.Named n m → List (Fin m) → List (Fin m)
  | .vertex _, tail => tail
  | .join l d r, tail => d.1::namedIdsInto l (namedIdsInto r tail)

private theorem named_ids_exact {n m : Nat} (t : MSTTreeBuilder.Named n m) (tail : List (Fin m)) :
    namedIdsInto t tail=t.ids++tail := by
  induction t generalizing tail with
  | vertex => rfl
  | join l d r il ir => simp [namedIdsInto,MSTTreeBuilder.Named.ids,il,ir,List.append_assoc]

/-- Keep actual rooted-tree IDs except the selected maximum on each pivot
corridor. Both orientations are subsequently read from these same IDs. -/
def uncut (out : Result) : List (EdgeId out) :=
  let cut := MSTTreeBuilder.flagIds _ (cutIds out)
  (namedIdsInto out.tree.tree []).filter (fun id => !(cut.get id))

theorem uncut_iff (out : Result) (id : EdgeId out) :
    id∈uncut out ↔ id∈out.tree.tree.ids ∧ id∉cutIds out := by
  change id∈(namedIdsInto out.tree.tree []).filter
      (fun i => !(MSTTreeBuilder.flagIds _ (cutIds out))[i.val]'i.isLt) ↔ _
  rw [List.mem_filter,named_ids_exact,List.append_nil]
  have flip (b : Bool) : (!b)=true ↔ ¬b=true := by cases b <;> decide
  rw [flip,MSTTreeBuilder.flagged]

private theorem named_edge_count {h e : Nat} {W : Type*} {G : TruncatedPrim.Graph h e W}
    {chosen : List (Fin e)} {tree : MSTTreeBuilder.Named h e}
    (valid : MSTTreeBuilder.Good G chosen tree) : tree.ids.length+1=tree.sites.card := by
  induction valid with
  | vertex v => simp [MSTTreeBuilder.Named.ids,MSTTreeBuilder.Named.sites]
  | join _ _ dart _ _ _ separate ihLeft ihRight =>
    simp only [MSTTreeBuilder.Named.ids,MSTTreeBuilder.Named.sites,List.length_cons,List.length_append,
      Finset.card_union_of_disjoint separate]
    omega

/-- The actual uncut row list has at most one edge slot per hard site. -/
theorem uncut_length_le (out : Result) : (uncut out).length≤out.reference.index.size := by
  have edges := named_edge_count out.tree.valid
  rw [out.tree.allSites,Finset.card_univ,Fintype.card_fin] at edges
  change ((namedIdsInto out.tree.tree []).filter _).length≤_
  rw [named_ids_exact,List.append_nil]
  exact (List.length_filter_le _ _).trans (by omega)

def adjacency (out : Result) : Host out → List (Host out × EdgeId out) :=
  ReferenceMarkedForest.selectedRows (reduced out) (uncut out) (ReferenceCorridors.pivotBits out)

private theorem full_incidence (out : Result) {j : EdgeId out} {x y : Host out} {w : ℝ≥0}
    (edge : Incident (OriginalRows.graph (reduced out)) j x w y) :
    Incident out.reference.graph (ReferenceCorridors.fullId out j) x w y := by
  obtain ⟨e,read,weight,ends⟩ := edge
  have same : out.reference.edges.get (ReferenceCorridors.fullId out j)=e :=
    (HostReferencePairs.reduced_row out.reference.edges j).symm.trans (Option.some.inj read)
  exact ⟨e,congrArg some same,weight,ends⟩

structure Item (out : Result) where
  record : Record (Host out) (EdgeId out)
  arm : Arm out record.site
  radius : ℝ≥0
  length_bound : arm.length≤record.depth*radius

private def grow (out : Result) (edges : OriginalRows.Input out.reference.index.size
    (HostReferencePairs.representatives out.reference.edges).length ℝ≥0)
    (actual : edges=reduced out) (p : Item out)
    (next : Host out × EdgeId out)
    (edge : Incident (OriginalRows.graph edges) next.2 p.record.site (edges.get next.2).weight next.1) :
    Item out :=
  let w := (edges.get next.2).weight
  let r := max p.radius w
  have physical : Incident out.reference.graph (ReferenceCorridors.fullId out next.2) p.record.site w next.1 :=
    full_incidence out (actual ▸ edge)
  ⟨⟨next.1,some (p.record.site,next.2),p.record.depth+1⟩,
    ⟨p.arm.owner,p.arm.length+w,.snoc p.arm.attained physical trivial⟩,r,by
      have old : p.arm.length ≤ p.record.depth*r :=
        p.length_bound.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) zero_le)
      have one : w≤r := le_max_right _ _
      simpa only [Nat.cast_succ,add_mul,one_mul] using add_le_add old one⟩

private def children (out : Result) (edges : OriginalRows.Input out.reference.index.size
    (HostReferencePairs.representatives out.reference.edges).length ℝ≥0)
    (actual : edges=reduced out) (rows : Host out → List (Host out × EdgeId out))
    (same : rows=adjacency out) (p : Item out) : List (Item out) :=
  (rows p.record.site).pmap (fun e found => grow out edges actual p e (by
    rw [same] at found
    rw [actual]
    exact ((ReferenceMarkedForest.selected_row _ _ _ _ _ _).mp found).1)) (fun _ h => h)

def seeds (out : Result) : List (Item out) :=
  let host := ReferenceDetours.pivotHost out
  (List.finRange out.selection.pivots.length).map fun pivot =>
    ⟨⟨host pivot,none,0⟩,⟨pivot,0,.nil⟩,0,by simp⟩

abbrev Bank (out : Result) := Vector (Option (Item out)) out.reference.index.size

structure Trace (out : Result) where
  bank : Bank out
  items : List (Item out)

private def visit (out : Result) (descend : Item out → List (Item out)) :
    Nat → Bank out → List (Item out) → Trace out
  | 0, bank, _ => ⟨bank,[]⟩
  | _+1, bank, [] => ⟨bank,[]⟩
  | fuel+1, bank, p::pending =>
    let x := p.record.site
    if (bank.get x).isSome then visit out descend fuel bank pending
    else
      let next := visit out descend fuel (bank.set x.val (some p) x.isLt) (descend p++pending)
      ⟨next.bank,p::next.items⟩

private def fuel (out : Result) :=
  out.reference.index.size+2*(HostReferencePairs.representatives out.reference.edges).length

def trace (out : Result) : Trace out :=
  let edges := reduced out
  let rows := adjacency out
  let descend := children out edges rfl rows rfl
  visit out descend (fuel out) (Vector.replicate _ none) (seeds out)

def recover (out : Result) : Bank out := (trace out).bank

private def WellIndexed (out : Result) (bank : Bank out) : Prop :=
  ∀ x p, bank.get x=some p → p.record.site=x

private theorem visit_indexed (out : Result) (descend : Item out → List (Item out))
    (fuel : Nat) (bank : Bank out) (todo : List (Item out)) (good : WellIndexed out bank) :
    WellIndexed out (visit out descend fuel bank todo).bank := by
  induction fuel generalizing bank todo with
  | zero => exact good
  | succ fuel ih =>
    cases todo with
    | nil => exact good
    | cons item rest =>
      simp only [visit]
      split
      · exact ih _ _ good
      · apply ih
        intro x p atX
        by_cases here : item.record.site=x
        · subst x
          have read : some item=some p := (Vector.getElem_set_self _).symm.trans atX
          cases Option.some.inj read
          rfl
        · have read : (bank.set item.record.site.val (some item) item.record.site.isLt).get x=bank.get x :=
            Vector.getElem_set_ne _ _ (fun e => here (Fin.ext e))
          exact good x p (read ▸ atX)

theorem recover_indexed (out : Result) {x : Host out} {item : Item out} (found : (recover out).get x=some item) :
    item.record.site=x := by
  apply visit_indexed _ _ _ _ _ _ x item found
  intro x p read
  have away : (Vector.replicate out.reference.index.size (none : Option (Item out))).get x=none :=
    Vector.getElem_replicate x.isLt
  rw [away] at read
  contradiction

private theorem child_records (out : Result) (p : Item out) :
    (children out (reduced out) rfl (adjacency out) rfl p).map Item.record=
      Discovery.children (adjacency out) p.record := by
  simp [children,Discovery.children,List.map_pmap,grow]

private theorem marked_set (out : Result) (bank : Bank out) (p : Item out) :
    (bank.set p.record.site.val (some p) p.record.site.isLt).map Option.isSome =
      (bank.map Option.isSome).set p.record.site.val true p.record.site.isLt := by
  apply Vector.ext
  intro i isLt
  by_cases same : i=p.record.site.val
  · subst i
    simp
  · simp [Ne.symm same]

private theorem visit_projects (out : Result) (steps : Nat) (bank : Bank out) (todo : List (Item out)) :
    (visit out (children out (reduced out) rfl (adjacency out) rfl) steps bank todo).items.map Item.record =
      (TightTreeRecovery.runFor (adjacency out) steps (bank.map Option.isSome) (todo.map Item.record)).records := by
  induction steps generalizing bank todo with
  | zero => rfl
  | succ f ih =>
    cases todo with
    | nil => rfl
    | cons p rest =>
      simp only [visit,List.map_cons,TightTreeRecovery.runFor]
      have marked : (bank.map Option.isSome).get p.record.site=(bank.get p.record.site).isSome :=
        Vector.getElem_map _ p.record.site.isLt
      rw [marked]
      split
      · exact ih _ _
      · simp only [List.map_cons,ih,List.map_append,marked_set,child_records]

theorem trace_records (out : Result) :
    (trace out).items.map Item.record =
      Discovery.run (adjacency out) Finset.univ ((seeds out).map Item.record) := by
  let empty : Bank out := Vector.replicate _ none
  change (visit out (children out (reduced out) rfl (adjacency out) rfl) (fuel out)
    empty (seeds out)).items.map Item.record = _
  rw [visit_projects]
  have initiates : ∀ x, (empty.map Option.isSome).get x=false ↔ x∈Finset.univ := by
    intro x
    have atX : (Vector.replicate out.reference.index.size false).get x=false :=
      Vector.getElem_replicate x.isLt
    simp [empty,atX]
  have budget : TightTreeRecovery.pendingWork (adjacency out) Finset.univ ((seeds out).map Item.record)≤fuel out := by
    unfold TightTreeRecovery.pendingWork fuel
    apply Nat.add_le_add
    · have short := (List.length_filter_le (ReferenceCorridors.pivotBits out) (List.finRange out.reference.index.size))
      rw [List.length_finRange] at short
      have pivotCap : out.selection.pivots.length≤out.reference.index.size := by
        have uniq : out.selection.pivots.Nodup := by
          rw [out.selection_exact]
          exact ReferencePivots.nodes_nodup _ _
        let xs := (List.finRange out.selection.pivots.length).map (ReferenceDetours.pivotHost out)
        have ineq : xs.Nodup := by
          apply (List.nodup_finRange _).map
          intro a b same
          have sites := congrArg (HostReference.site out.reference.index) same
          simp only [ReferenceDetours.pivot_host_site] at sites
          exact Fin.ext (uniq.getElem_inj_iff.mp sites)
        have card := Finset.card_le_univ xs.toFinset
        rw [List.toFinset_card_of_nodup ineq] at card
        simpa [xs] using card
      simpa [seeds] using pivotCap
    · rw [←OriginalRows.row_mass (reduced out)]
      exact Finset.sum_le_sum (fun x _ => List.length_filter_le _ _)
  exact (TightTreeRecovery.runFor_spec _ _ _ _ _ initiates budget).1

theorem trace_nodup (out : Result) :
    ((trace out).items.map (fun item => item.record.site)).Nodup := by
  have siteList : Discovery.sites ((trace out).items.map Item.record)=
      (trace out).items.map (fun item => item.record.site) := by
    rw [Discovery.sites,List.map_map]
    rfl
  rw [←siteList,trace_records]
  exact Discovery.unique _ _ _

private theorem parent_order {hn : Nat} {I : Type*} (adj : Fin hn → List (Fin hn × I))
    (unseen : Finset (Fin hn)) (todo : List (Record (Fin hn) I))
    (ready : ∀ q∈todo, ∀ p d, q.parent=some (p,d) → p∉unseen) :
    (Discovery.run adj unseen todo).Pairwise (fun a b => ∀ d,a.parent≠some (b.site,d)) := by
  induction unseen,todo using Discovery.run.induct adj with
  | case1 => simp [Discovery.run]
  | case2 available head rest fresh ih =>
    rw [Discovery.run,dite_eq_left fresh,List.pairwise_cons]
    constructor
    · intro b later d parent
      have belongs := Discovery.fresh adj (available.erase head.site) (Discovery.children adj head++rest) b.site
        (List.mem_map.mpr ⟨b,later,rfl⟩)
      exact ready head List.mem_cons_self b.site d parent (Finset.mem_of_mem_erase belongs)
    · apply ih
      intro q h v d parent
      rcases List.mem_append.mp h with new | old
      · obtain ⟨⟨y,i⟩,_,rfl⟩ := List.mem_map.mp new
        have eq : head.site=v := congrArg Prod.fst (Option.some.inj parent)
        exact eq ▸ Finset.notMem_erase head.site available
      · intro available
        exact ready q (List.mem_cons_of_mem _ old) v d parent (Finset.mem_of_mem_erase available)
  | case3 available head rest stale ih =>
    rw [Discovery.run,dite_eq_right stale]
    exact ih (fun q h _ _ => ready q (List.mem_cons_of_mem _ h) _ _)

theorem trace_parent_order (out : Result) :
    ((trace out).items.map Item.record).Pairwise (fun a b => ∀ d,a.parent≠some (b.site,d)) := by
  rw [trace_records]
  apply parent_order
  intro q member v d parent
  obtain ⟨item,h,rfl⟩ := List.mem_map.mp member
  obtain ⟨pivot,present,rfl⟩ := List.mem_map.mp h
  contradiction

theorem trace_parent (out : Result) {row : Item out} (member : row∈(trace out).items)
    {x i} (parent : row.record.parent=some (x,i)) :
    ∃ earlier∈(trace out).items, earlier.record.site=x ∧ (row.record.site,i)∈adjacency out x := by
  have used : row.record∈(trace out).items.map Item.record := List.mem_map.mpr ⟨row,member,rfl⟩
  rw [trace_records] at used
  rcases Discovery.provenance _ _ _ _ used with seed | ⟨prior,shown,child⟩
  · obtain ⟨initial,here,eq⟩ := List.mem_map.mp seed
    obtain ⟨pivot,present,rfl⟩ := List.mem_map.mp here
    rw [←eq] at parent
    contradiction
  · rw [←trace_records] at shown
    obtain ⟨earlier,saved,rfl⟩ := List.mem_map.mp shown
    obtain ⟨⟨y,j⟩,edge,new⟩ := List.mem_map.mp child
    have link : (earlier.record.site,j)=(x,i) := Option.some.inj ((congrArg Record.parent new).trans parent)
    have next : y=row.record.site := congrArg Record.site new
    obtain ⟨source,edgeId⟩ := Prod.mk.inj link
    exact ⟨earlier,saved,source,next ▸ edgeId ▸ source ▸ edge⟩

private theorem visit_saves (out : Result) (children : Item out → List (Item out))
    (steps : Nat) (bank : Bank out) (todo : List (Item out)) (x : Host out) (p : Item out) :
    (visit out children steps bank todo).bank.get x=some p ↔
      bank.get x=some p ∨ (p∈(visit out children steps bank todo).items ∧ p.record.site=x) := by
  induction steps generalizing bank todo with
  | zero => simp [visit]
  | succ steps ih =>
    cases todo with
    | nil => simp [visit]
    | cons q rest =>
      simp only [visit]
      split <;> rename_i present
      · exact ih _ _
      · rw [ih]
        simp only [List.mem_cons]
        by_cases same : q.record.site=x
        · subst x
          have read : (bank.set q.record.site.val (some q) q.record.site.isLt).get q.record.site=some q :=
            Vector.getElem_set_self _
          have empty : bank.get q.record.site=none := by
            cases b : bank.get q.record.site with
            | none => rfl
            | some item => exact (present (b ▸ rfl)).elim
          rw [read,empty]
          simp only [Option.some.injEq,reduceCtorEq,false_or,or_and_right]
          exact or_congr_left ⟨fun eq => ⟨eq.symm,congrArg (fun i => i.record.site) eq.symm⟩,
            fun both => both.1.symm⟩
        · have read : (bank.set q.record.site.val (some q) q.record.site.isLt).get x=bank.get x :=
            Vector.getElem_set_ne _ _ (fun e => same (Fin.ext e))
          rw [read]
          apply or_congr_right
          constructor
          · intro later
            exact ⟨.inr later.1,later.2⟩
          · rintro ⟨rfl | later,site⟩
            · exact (same site).elim
            · exact ⟨later,site⟩

theorem recovered (out : Result) (x : Host out) (p : Item out) :
    (recover out).get x=some p ↔ p∈(trace out).items ∧ p.record.site=x := by
  let empty : Bank out := Vector.replicate _ none
  have absent : empty.get x=none := Vector.getElem_replicate x.isLt
  simpa only [recover,trace,absent,reduceCtorEq,false_or] using
    visit_saves out (children out (reduced out) rfl (adjacency out) rfl) (fuel out) empty (seeds out) x p

/-- All actual sites reachable from the selected pivots in the post-cut
adjacency get a certificate. The result uses exactly the bounded native run. -/
theorem covered (out : Result) (root : Pivot out) (x : Host out)
    (route : Bottleneck.Path (fun a b => ∃ j,(b,j)∈adjacency out a)
      (ReferenceDetours.pivotHost out root) x) :
    ∃ p, (recover out).get x=some p := by
  let pending := (seeds out).map Item.record
  let rs := Discovery.run (adjacency out) Finset.univ pending
  have starts : ReferenceDetours.pivotHost out root∈Discovery.sites rs := by
    let record : Record (Host out) (EdgeId out) := ⟨ReferenceDetours.pivotHost out root,none,0⟩
    have member : record∈pending := by
      simp only [pending,seeds,List.map_map]
      exact List.mem_map.mpr ⟨root,List.mem_finRange _,rfl⟩
    exact Discovery.pending (adjacency out) Finset.univ pending record member (Finset.mem_univ _)
  have closed : ∀ {a b}, Bottleneck.Path (fun a b => ∃ j,(b,j)∈adjacency out a) a b →
      a∈Discovery.sites rs → b∈Discovery.sites rs := by
    intro a b path
    induction path with
    | nil => exact id
    | @cons a b c next longer ih =>
      intro haveA
      obtain ⟨j,move⟩ := next
      obtain ⟨record,occurs,identified⟩ := List.mem_map.mp haveA
      exact ih (Discovery.closed _ _ _ record occurs b j (identified ▸ move) (Finset.mem_univ _))
  have found := closed route starts
  change x∈Discovery.sites (Discovery.run (adjacency out) Finset.univ ((seeds out).map Item.record)) at found
  rw [←trace_records] at found
  obtain ⟨record,haveRecord,eq⟩ := List.mem_map.mp found
  obtain ⟨p,saved,rfl⟩ := List.mem_map.mp haveRecord
  exact ⟨p,(recovered out x p).mpr ⟨saved,eq⟩⟩

/-- Proof-only witness of the simple retained path of an actual owner item.
The recorded radius is the maximum of exactly its traversed row prices. -/
inductive PaidRoute (out : Result) (root : Host out) :
    Host out → List (Host out) → List (EdgeId out) → ℝ≥0 → Prop
  | seed : PaidRoute out root root [root] [] 0
  | step {x y vertices ids radius} {id : EdgeId out} (prior : PaidRoute out root x vertices ids radius)
      (edge : (y,id)∈adjacency out x) (fresh : y∉vertices) :
      PaidRoute out root y (y::vertices) (id::ids) (max radius ((reduced out).get id).weight)

private def PendingPaid (out : Result) (bank : Bank out) (item : Item out) : Prop :=
  (bank.get item.record.site).isSome=false →
    ∃ vs ids, PaidRoute out (ReferenceDetours.pivotHost out item.arm.owner) item.record.site vs ids item.radius ∧
      ids.length=item.record.depth ∧
      (ids.map (fun i => ((reduced out).get i).weight)).sum=item.arm.length ∧
      ∀ x∈vs, x≠item.record.site → (bank.get x).isSome=true

private theorem saved_marks (out : Result) (bank : Bank out) (item : Item out) (x : Host out) :
    ((bank.set item.record.site.val (some item) item.record.site.isLt).get x).isSome =
      (decide (x=item.record.site) || (bank.get x).isSome) := by
  by_cases same : x=item.record.site
  · subst x
    have read : (bank.set item.record.site.val (some item) item.record.site.isLt).get item.record.site=some item :=
      Vector.getElem_set_self _
    simp [read]
  · have read : (bank.set item.record.site.val (some item) item.record.site.isLt).get x=bank.get x :=
      Vector.getElem_set_ne _ _ (fun eq => same (Fin.ext eq.symm))
    simp [read,same]

private theorem pending_preserved (out : Result) (bank : Bank out) (added item : Item out)
    (ready : PendingPaid out bank item) :
    PendingPaid out (bank.set added.record.site.val (some added) added.record.site.isLt) item := by
  intro absent
  have oldAbsent : (bank.get item.record.site).isSome=false := by
    rw [saved_marks,Bool.or_eq_false_iff] at absent
    exact absent.2
  obtain ⟨vs,ids,route,depth,length,past⟩ := ready oldAbsent
  refine ⟨vs,ids,route,depth,length,fun x used early => ?_⟩
  rw [saved_marks,past x used early]
  exact Bool.or_true _

private theorem pending_children (out : Result) (bank : Bank out) (item : Item out)
    (ready : PendingPaid out bank item) (fresh : (bank.get item.record.site).isSome=false)
    {next : Item out}
    (new : next∈children out (reduced out) rfl (adjacency out) rfl item) :
    PendingPaid out (bank.set item.record.site.val (some item) item.record.site.isLt) next := by
  obtain ⟨vs,ids,route,depth,length,past⟩ := ready fresh
  obtain ⟨⟨y,id⟩,edge,rfl⟩ := List.mem_pmap.mp new
  intro absent
  change ((bank.set item.record.site.val (some item) item.record.site.isLt).get y).isSome=false at absent
  have absentY := absent
  rw [saved_marks,Bool.or_eq_false_iff,decide_eq_false_iff_not] at absentY
  have markAll : ∀ h∈vs, ((bank.set item.record.site.val (some item) item.record.site.isLt).get h).isSome=true := by
    intro h prior
    rw [saved_marks]
    by_cases same : h=item.record.site
    · simp [same]
    · simp [past h prior same]
  have newSite : y∉vs := fun prior => Bool.false_ne_true (absent.symm.trans (markAll y prior))
  refine ⟨y::vs,id::ids,.step route edge newSite,?_,?_,?_⟩
  · exact congrArg Nat.succ depth
  · change ((reduced out).get id).weight+(ids.map (fun i => ((reduced out).get i).weight)).sum=
      item.arm.length+((reduced out).get id).weight
    rw [length,add_comm]
  intro x used different
  rcases List.mem_cons.mp used with rfl | before
  · exact (different rfl).elim
  · exact markAll x before

private theorem visit_paid (out : Result) (steps : Nat) (bank : Bank out) (todo : List (Item out))
    (ready : ∀ item∈todo,PendingPaid out bank item) :
    ∀ item∈(visit out (children out (reduced out) rfl (adjacency out) rfl) steps bank todo).items,
      ∃ vs ids, PaidRoute out (ReferenceDetours.pivotHost out item.arm.owner) item.record.site vs ids item.radius ∧
        ids.length=item.record.depth ∧
        (ids.map (fun i => ((reduced out).get i).weight)).sum=item.arm.length := by
  induction steps generalizing bank todo with
  | zero => simp [visit]
  | succ steps ih =>
    cases todo with
    | nil => simp [visit]
    | cons p rest =>
      simp only [visit]
      split <;> rename_i status
      · exact ih _ _ (fun item h => ready item (List.mem_cons_of_mem _ h))
      · have fresh := Bool.eq_false_of_not_eq_true status
        intro item found
        rcases List.mem_cons.mp found with rfl | retained
        · obtain ⟨vs,ids,route,depth,length,_⟩ := ready item List.mem_cons_self fresh
          exact ⟨vs,ids,route,depth,length⟩
        · apply ih _ _ _ item retained
          intro other scheduled
          rcases List.mem_append.mp scheduled with new | old
          · exact pending_children out bank p (ready p List.mem_cons_self) fresh new
          · exact pending_preserved out bank p other (ready other (List.mem_cons_of_mem _ old))

theorem trace_paid_route_exact (out : Result) {item : Item out} (found : item∈(trace out).items) :
    ∃ vs ids, PaidRoute out (ReferenceDetours.pivotHost out item.arm.owner) item.record.site vs ids item.radius ∧
      ids.length=item.record.depth ∧ (ids.map (fun i => ((reduced out).get i).weight)).sum=item.arm.length := by
  apply visit_paid _ _ _ _ _ item found
  intro pending seed _
  obtain ⟨pivot,live,rfl⟩ := List.mem_map.mp seed
  refine ⟨[ReferenceDetours.pivotHost out pivot],[],.seed,rfl,rfl,?_⟩
  intro x here other
  exact (other (List.mem_singleton.mp here)).elim

theorem trace_paid_route (out : Result) {item : Item out} (found : item∈(trace out).items) :
    ∃ vs ids, PaidRoute out (ReferenceDetours.pivotHost out item.arm.owner) item.record.site vs ids item.radius := by
  obtain ⟨vs,ids,route,_,_⟩ := trace_paid_route_exact out found
  exact ⟨vs,ids,route⟩

theorem recovered_paid_route (out : Result) {x : Host out} {item : Item out}
    (read : (recover out).get x=some item) :
    ∃ vs ids, PaidRoute out (ReferenceDetours.pivotHost out item.arm.owner) x vs ids item.radius := by
  obtain ⟨found,site⟩ := (recovered out x item).mp read
  exact site ▸ trace_paid_route out found

/-- The actual recovered path has exactly the recorded depth and cost in
addition to its recorded bottleneck. These witnesses are erased. -/
theorem recovered_paid_route_exact (out : Result) {x : Host out} {item : Item out}
    (read : (recover out).get x=some item) :
    ∃ vs ids, PaidRoute out (ReferenceDetours.pivotHost out item.arm.owner) x vs ids item.radius ∧
      ids.length=item.record.depth ∧ (ids.map (fun i => ((reduced out).get i).weight)).sum=item.arm.length := by
  obtain ⟨found,site⟩ := (recovered out x item).mp read
  exact site ▸ trace_paid_route_exact out found

/-- Every populated arm derives from the actual post-cut traversal. The
size bound on its price is obtained during traversal. -/
def arms (out : Result) : Arms out :=
  let cache := recover out
  fun x => match got : cache.get x with
    | none => none
    | some item => some ((recover_indexed out got) ▸ item.arm)

def compileDetours (out : Result) (positive : ∀ i, 0<(es i).cost) : ReferenceDetours.Batch out :=
  ReferenceDetours.prepare out (arms out) positive

end UndirectedSSSP.ReferenceOwners
