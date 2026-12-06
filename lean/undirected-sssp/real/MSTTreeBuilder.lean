import TruncatedPrim
import Discovery
import NearGraph

/-! Root the selected original-ID forest by DFS. Reverse discovery order joins
each completed child subtree to its parent at a direct original-vertex slot.
The graph keys and the physical vertex and incidence IDs remain distinct. -/
namespace UndirectedSSSP.MSTTreeBuilder
open TruncatedPrim
open Finset

inductive Named (n m : Nat) where
  | vertex (v : Site n)
  | join (left : Named n m) (edge : Dart m) (right : Named n m)
  deriving Repr

def Named.root : Named n m→Site n
  | .vertex v => v
  | .join l _ _ => l.root

def Named.sites : Named n m→Finset (Site n)
  | .vertex v => {v}
  | .join l _ r => l.sites∪r.sites

def Named.ids : Named n m→List (Fin m)
  | .vertex _ => []
  | .join l d r => d.1::(l.ids++r.ids)

theorem root_mem (t : Named n m) : t.root∈t.sites := by
  induction t with
  | vertex v => simp [Named.root,Named.sites]
  | join l d r il ir => exact Finset.mem_union_left _ il

inductive Good (g : Graph n m W) (selected : List (Fin m)) : Named n m→Prop
  | vertex v : Good g selected (.vertex v)
  | join {l r : Named n m} (a : Good g selected l) (b : Good g selected r) (d : Dart m)
      (physical : d.1∈selected) (parent : tail g d=l.root) (child : head g d=r.root)
      (separate : Disjoint l.sites r.sites) : Good g selected (.join l d r)

/-- The array slots are named by their current subtree roots. Active slots
partition the physical vertex universe, including initially isolated sites. -/
structure Forest (g : Graph n m W) (selected : List (Fin m)) where
  bank : Vector (Named n m) n
  live : Finset (Site n)
  valid : ∀p∈live, Good g selected (bank[p.val]'p.isLt)
  rooted : ∀p∈live, (bank[p.val]'p.isLt).root=p
  disjoint : ∀p∈live,∀q∈live,p≠q→Disjoint (bank[p.val]'p.isLt).sites (bank[q.val]'q.isLt).sites
  covered : ∀x,∃p∈live,x∈(bank[p.val]'p.isLt).sites

def initForest (g : Graph n m W) (selected : List (Fin m)) : Forest g selected where
  bank := Vector.ofFn Named.vertex
  live := univ
  valid := by intro p _; simpa using (Good.vertex (g:=g) (selected:=selected) p)
  rooted := by intro p _; simp [Named.root]
  disjoint := by intro p _ q _ ne; simpa [Named.sites] using ne
  covered := by intro x; exact ⟨x,by simp,by simp [Named.sites]⟩

/-- Join roots `p` and `v` using the supplied selected incidence. The left
slot stays rooted at `p`; retire `v` after reading its completed subtree. -/
def joinSlot (g : Graph n m W) (selected : List (Fin m)) (f : Forest g selected)
    (p v : Site n) (d : Dart m) (lp : p∈f.live) (lv : v∈f.live) (ne : p≠v)
    (src : tail g d=p) (dst : head g d=v) (used : d.1∈selected) : Forest g selected := by
  let old (x : Site n) := f.bank[x.val]'x.isLt
  let t := Named.join (old p) d (old v)
  let table := f.bank.set p.val t p.isLt
  have view (x : Site n) : table[x.val]'x.isLt=if x=p then t else old x := by
    simp only [table,Vector.getElem_set]
    by_cases eq : x=p
    · subst x; simp
    · have neq : p.val≠x.val := fun h => eq (Fin.ext h.symm)
      simp [eq,neq,old]
  have hp : (old p).root=p := f.rooted p lp
  have hv : (old v).root=v := f.rooted v lv
  have preserved : p∈f.live.erase v := Finset.mem_erase.mpr ⟨ne,lp⟩
  have sep (x : Site n) (outside : x∈f.live.erase v) (neq : p≠x) : Disjoint t.sites (old x).sites := by
    obtain ⟨xv,xlive⟩ := Finset.mem_erase.mp outside
    exact Finset.disjoint_union_left.mpr ⟨f.disjoint p lp x xlive neq,f.disjoint v lv x xlive xv.symm⟩
  refine ⟨table,f.live.erase v,?_,?_,?_,?_⟩
  · intro x live
    by_cases eq : x=p
    · subst x; rw [view,if_pos rfl]
      exact .join (f.valid p lp) (f.valid v lv) d used (src.trans hp.symm) (dst.trans hv.symm) (f.disjoint p lp v lv ne)
    · rw [view,if_neg eq]; exact f.valid x (Finset.mem_of_mem_erase live)
  · intro x live
    by_cases eq : x=p
    · subst x; rw [view,if_pos rfl]; exact hp
    · rw [view,if_neg eq]; exact f.rooted x (Finset.mem_of_mem_erase live)
  · intro x xl y yl xy
    by_cases xp : x=p
    · subst x; rw [view,if_pos rfl,view,if_neg xy.symm]; exact sep _ yl xy
    · by_cases yp : y=p
      · subst y; rw [view,if_neg xp,view,if_pos rfl]; exact (sep _ xl (Ne.symm xp)).symm
      · rw [view,if_neg xp,view,if_neg yp]; exact f.disjoint _ (Finset.mem_of_mem_erase xl) _ (Finset.mem_of_mem_erase yl) xy
  · intro z; obtain ⟨x,live,within⟩ := f.covered z
    by_cases xp : x=p
    · subst x; exact ⟨p,preserved,by rw [view,if_pos rfl]; exact Finset.mem_union_left _ within⟩
    · by_cases xv : x=v
      · subst x; exact ⟨p,preserved,by rw [view,if_pos rfl]; exact Finset.mem_union_right _ within⟩
      · exact ⟨x,Finset.mem_erase.mpr ⟨xv,live⟩,by rw [view,if_neg xp]; exact within⟩

abbrev Record (n m : Nat) := Discovery.Record (Site n) (Dart m)

def flagIds (m : Nat) : List (Fin m)→Vector Bool m
  | [] => Vector.replicate m false
  | i::is => (flagIds m is).set i.val true i.isLt

theorem flagged (ids : List (Fin m)) (i : Fin m) :
    (flagIds m ids)[i.val]'i.isLt=true ↔ i∈ids := by
  induction ids with
  | nil => simp [flagIds]
  | cons j js ih =>
    rw [flagIds,Vector.getElem_set,List.mem_cons]
    by_cases eq : i=j
    · subst j; simp
    · have ne : j.val≠i.val := fun h => eq (Fin.ext h.symm)
      simp [eq,ne,ih]

def physicalRow (g : Graph n m W) (A : Rows g) (selected : List (Fin m)) (x : Site n) :
    List (Site n×Dart m) :=
  ((A.row x).filter (fun d => (flagIds m selected)[d.1.val]'d.1.isLt)).map (fun d => (head g d,d))

theorem row_iff (g : Graph n m W) (A : Rows g) (ids : List (Fin m)) (x y : Site n) (d : Dart m) :
    (y,d)∈physicalRow g A ids x ↔ d.1∈ids ∧ tail g d=x ∧ head g d=y := by
  simp only [physicalRow,List.mem_map,List.mem_filter,flagged,A.belongs,Prod.mk.injEq]
  constructor
  · rintro ⟨q,⟨src,mem⟩,t,rfl⟩; exact ⟨mem,src,t⟩
  · rintro ⟨used,s,t⟩; exact ⟨d,⟨s,used⟩,t,rfl⟩

def search (g : Graph n m W) (A : Rows g) (ids : List (Fin m)) (s : Site n) :=
  Discovery.run (physicalRow g A ids) univ [⟨s,none,0⟩]

/-- Output records are parent before child. The active DFS queue contains only
records whose parent was scanned earlier, including after stale task pops. -/
private theorem order_run (adj : Site n→List (Site n×Dart m)) (U : Finset (Site n)) (todo : List (Record n m))
    (ready : ∀q∈todo,∀p d,q.parent=some (p,d)→p∉U) :
    (Discovery.run adj U todo).Pairwise (fun a b => ∀d,a.parent≠some (b.site,d)) := by
  induction U,todo using Discovery.run.induct adj with
  | case1 => simp [Discovery.run]
  | case2 old p ps fresh ih =>
    rw [Discovery.run,dif_pos fresh,List.pairwise_cons]
    constructor
    · intro b later d par
      have belongs := Discovery.fresh adj (old.erase p.site) (Discovery.children adj p++ps) b.site
        (List.mem_map.mpr ⟨b,later,rfl⟩)
      exact ready p List.mem_cons_self b.site d par (Finset.mem_of_mem_erase belongs)
    · apply ih
      intro q h v d parent
      rcases List.mem_append.mp h with new | existing
      · obtain ⟨⟨y,i⟩,_,eq⟩ := List.mem_map.mp new; subst q
        have eq : p.site=v := congrArg Prod.fst (Option.some.inj parent)
        exact (eq ▸ Finset.notMem_erase p.site old)
      · intro available
        exact ready q (List.mem_cons_of_mem _ existing) v d parent (Finset.mem_of_mem_erase available)
  | case3 old p ps stale ih =>
    rw [Discovery.run,dif_neg stale]
    exact ih (fun q h _ _ => ready q (List.mem_cons_of_mem _ h) _ _)

private theorem no_self (adj : Site n→List (Site n×Dart m)) (U : Finset (Site n)) (todo : List (Record n m))
    (ready : ∀q∈todo,∀p d,q.parent=some (p,d)→p∉U) :
    ∀q∈Discovery.run adj U todo,∀d,q.parent≠some (q.site,d) := by
  induction U,todo using Discovery.run.induct adj with
  | case1 => simp [Discovery.run]
  | case2 old p ps fresh ih =>
    rw [Discovery.run,dif_pos fresh]
    intro q present d parent
    rcases List.mem_cons.mp present with rfl | future
    · exact ready q List.mem_cons_self q.site d parent fresh
    · apply ih _ q future d parent
      intro task ht v i par
      rcases List.mem_append.mp ht with newest | pending
      · obtain ⟨⟨y,j⟩,_,eq⟩ := List.mem_map.mp newest; subst task
        have eq : p.site=v := congrArg Prod.fst (Option.some.inj par)
        exact (eq ▸ Finset.notMem_erase p.site old)
      · intro available; exact ready task (List.mem_cons_of_mem _ pending) v i par (Finset.mem_of_mem_erase available)
  | case3 old p ps stale ih =>
    rw [Discovery.run,dif_neg stale]
    exact ih (fun q h _ _ => ready q (List.mem_cons_of_mem _ h) _ _)

/-- `Removed` lists sites whose completed subtree has already been attached to
its parent during the reverse traversal. -/
def Removed (rs : List (Record n m)) (v : Site n) :=
  ∃q∈rs,q.site=v ∧ q.parent.isSome=true

private theorem removed_cons (r : Record n m) (rs : List (Record n m)) (x : Site n) :
    Removed (r::rs) x ↔ (r.site=x ∧ r.parent.isSome=true) ∨ Removed rs x := by
  constructor
  · rintro ⟨q,mem,h⟩; rcases List.mem_cons.mp mem with rfl | before; exact Or.inl h; exact Or.inr ⟨q,before,h⟩
  · rintro (this | ⟨q,mem,that⟩); exact ⟨r,List.mem_cons_self,this⟩; exact ⟨q,List.mem_cons_of_mem _ mem,that⟩

structure Plan (g : Graph n m W) (ids : List (Fin m)) (rs : List (Record n m)) : Prop where
  distinct : (Discovery.sites rs).Nodup
  ordered : rs.Pairwise (fun a b => ∀d,a.parent≠some (b.site,d))
  outward : ∀q∈rs,∀p d,q.parent=some (p,d)→p≠q.site ∧ tail g d=p ∧ head g d=q.site ∧ d.1∈ids

private theorem search_plan (g : Graph n m W) (A : Rows g) (ids : List (Fin m)) (s : Site n) :
    Plan g ids (search g A ids s) := by
  let adj := physicalRow g A ids
  let root : Record n m := ⟨s,none,0⟩
  have ready : ∀q∈[root],∀p d,q.parent=some (p,d)→p∉(univ : Finset (Site n)) := by simp [root]
  refine ⟨Discovery.unique adj _ _,order_run adj _ _ ready,?_⟩
  intro q present p d parent
  change q∈Discovery.run adj univ [root] at present
  have own := no_self adj _ _ ready q present d
  have ne : p≠q.site := fun eq => own (eq ▸ parent)
  rcases Discovery.provenance adj univ [root] q present with given | ⟨a,_,fromA⟩
  · have e : q=root := List.mem_singleton.mp given; subst q; contradiction
  · obtain ⟨⟨y,e⟩,hit,record⟩ := List.mem_map.mp fromA
    subst q
    have same : (a.site,e)=(p,d) := Option.some.inj parent
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj same
    obtain ⟨used,src,dst⟩ := (row_iff g A ids a.site y e).mp hit
    exact ⟨ne,src,dst,used⟩

structure Built (g : Graph n m W) (ids : List (Fin m)) (rs : List (Record n m)) where
  forest : Forest g ids
  active : ∀v,v∈forest.live ↔ ¬Removed rs v

/-- Unwind discovery order. Each successful attachment is two input-ID vector
reads and one subtree-slot write. Each tree node stores its original dart. -/
def assemble (g : Graph n m W) (ids : List (Fin m)) (rs : List (Record n m))
    (cert : Plan g ids rs) : Built g ids rs := by
  cases rs with
  | nil => exact ⟨initForest g ids,by simp [initForest,Removed]⟩
  | cons r rs =>
    have nd : (r.site::Discovery.sites rs).Nodup := cert.distinct
    have order := List.pairwise_cons.mp cert.ordered
    let before := assemble g ids rs ⟨(List.nodup_cons.mp nd).2,order.2,fun q yes => cert.outward q (List.mem_cons_of_mem _ yes)⟩
    cases par : r.parent with
    | none =>
      exact ⟨before.forest,by intro x; simp only [removed_cons,par,Option.isSome_none,Bool.false_eq_true,and_false,false_or]; exact before.active x⟩
    | some pair =>
      obtain ⟨p,d⟩ := pair
      obtain ⟨ne,src,dst,used⟩ := cert.outward r List.mem_cons_self p d par
      have liveR := (before.active r.site).mpr (by
        rintro ⟨later,member,eq,_⟩
        exact (List.nodup_cons.mp nd).1 (List.mem_map.mpr ⟨later,member,eq⟩))
      have liveP := (before.active p).mpr (by
        rintro ⟨later,member,eq,_⟩
        exact order.1 later member d (eq ▸ par))
      let f := joinSlot g ids before.forest p r.site d liveP liveR ne src dst used
      refine ⟨f,?_⟩
      intro x
      change x∈before.forest.live.erase r.site ↔ _
      rw [Finset.mem_erase,removed_cons,before.active x]
      simp only [par,Option.isSome_some,Bool.true_eq,and_true,not_or]
      exact and_congr_left (fun _ => ne_comm)
termination_by rs.length

private theorem source_record (g : Graph n m W) (A : Rows g) (ids : List (Fin m)) (s : Site n) :
    (⟨s,none,0⟩ : Record n m)∈search g A ids s := by
  simp [search,Discovery.run]

private theorem covers_search (g : Graph n m W) (A : Rows g) (ids : List (Fin m)) (s : Site n)
    {x : Site n} (path : TruncatedPrim.Walk g ids s x) : x∈Discovery.sites (search g A ids s) := by
  let tree := search g A ids s
  let adj := physicalRow g A ids
  have there : s∈Discovery.sites tree := List.mem_map.mpr ⟨_,source_record g A ids s,rfl⟩
  have extend (a b : Site n) (old : a∈Discovery.sites tree) (arc : TruncatedPrim.arc g ids a b) : b∈Discovery.sites tree := by
    obtain ⟨r,used,eq⟩ := List.mem_map.mp old
    obtain ⟨d,kept,src,dst⟩ := arc
    exact Discovery.closed adj univ [⟨s,none,0⟩] r used b d ((row_iff _ _ _ _ _ _).mpr ⟨kept,src.trans eq.symm,dst⟩) (Finset.mem_univ _)
  have onward {a b : Site n} (p : TruncatedPrim.Walk g ids a b) : a∈Discovery.sites tree → b∈Discovery.sites tree := by
    induction p with
    | nil => exact id
    | cons ed _ ih => exact fun h => ih (extend _ _ h ed)
  exact onward path there

/-- A fully assembled selected tree carries its original vertex IDs and exact
incidences. No supplied output tree or graph/tree agreement is required. -/
structure Rooted (g : Graph n m W) (selected : List (Fin m)) (s : Site n) where
  tree : Named n m
  valid : Good g selected tree
  root : tree.root=s
  allSites : tree.sites=univ

def rooted (g : Graph n m W) (A : Rows g) (ids : List (Fin m)) (s : Site n)
    (reaches : ∀x,TruncatedPrim.Walk g ids s x) : Rooted g ids s := by
  let rs := search g A ids s
  let plan : Plan g ids rs := search_plan _ _ _ _
  let built := assemble g ids rs plan
  let origin : Record n m := ⟨s,none,0⟩
  have rootMember : origin∈rs := source_record _ _ _ _
  have survives : s∈built.forest.live := (built.active s).mpr (by
    rintro ⟨q,mem,eq,flag⟩
    have same : q=origin := List.inj_on_of_nodup_map plan.distinct mem rootMember eq
    simp [same,origin] at flag)
  have single (v : Site n) (live : v∈built.forest.live) : v=s := by
    by_contra ne
    have seen := covers_search g A ids s (reaches v)
    obtain ⟨q,mem,loc⟩ := List.mem_map.mp seen
    by_cases flag : q.parent.isSome
    · exact ((built.active v).mp live) ⟨q,mem,loc,flag⟩
    · rcases Discovery.provenance (physicalRow g A ids) univ [origin] q mem with old | ⟨p,_,child⟩
      · have same : q=origin := List.mem_singleton.mp old
        exact ne (loc.symm.trans (congrArg Discovery.Record.site same))
      · obtain ⟨⟨_,_⟩,_,eq⟩ := List.mem_map.mp child
        subst q; exact flag rfl
  refine ⟨built.forest.bank[s.val]'s.isLt,built.forest.valid _ survives,built.forest.rooted _ survives,?_⟩
  apply Finset.eq_univ_iff_forall.mpr
  intro v
  obtain ⟨p,live,within⟩ := built.forest.covered v
  simpa [single p live] using within


/-- The rooted tree of one reachable component, retaining all selected IDs
used by its discovery and all reachable sites. -/
structure RootedComponent (g : Graph n m W) (selected : List (Fin m)) (s : Site n) where
  tree : Named n m
  valid : Good g selected tree
  root : tree.root=s
  covers : ∀ x, TruncatedPrim.Walk g selected s x → x∈tree.sites

private theorem good_reaches {g : Graph n m W} {ids : List (Fin m)} {t : Named n m}
    (good : Good g ids t) {x : Site n} (site : x∈t.sites) :
    TruncatedPrim.Walk g ids t.root x := by
  induction good with
  | vertex v =>
    have eq : x=v := Finset.mem_singleton.mp site
    subst x
    exact .nil _
  | @join l r left right d kept src dst _ il ir =>
    rcases Finset.mem_union.mp site with onLeft | onRight
    · exact il onLeft
    · exact (.cons ⟨d,kept,src,dst⟩ (.nil _) : TruncatedPrim.Walk g ids l.root r.root).append (ir onRight)

private theorem good_reverse {g : Graph n m W} {ids : List (Fin m)} {x y : Site n}
    (path : TruncatedPrim.Walk g ids x y) : TruncatedPrim.Walk g ids y x := by
  apply Kruskal.reverse_path (r := TruncatedPrim.arc g ids) ?_ path
  rintro a b ⟨⟨i,face⟩,kept,rfl,rfl⟩
  exact ⟨(i,!face),kept,by cases face <;> rfl,by cases face <;> rfl⟩

/-- Root only the component found in the selected original-ID graph. Other
array slots remain available as untouched singleton components. -/
def rootedComponent (g : Graph n m W) (A : Rows g) (ids : List (Fin m)) (s : Site n) :
    RootedComponent g ids s := by
  let rs := search g A ids s
  let plan : Plan g ids rs := search_plan _ _ _ _
  let built := assemble g ids rs plan
  let origin : Record n m := ⟨s,none,0⟩
  have rootMember : origin∈rs := source_record _ _ _ _
  have survives : s∈built.forest.live := (built.active s).mpr (by
    rintro ⟨r,found,site,parent⟩
    have same : r=origin := List.inj_on_of_nodup_map plan.distinct found rootMember site
    simp [same,origin] at parent)
  refine ⟨built.forest.bank[s.val]'s.isLt,built.forest.valid _ survives,built.forest.rooted _ survives,?_⟩
  intro x reached
  obtain ⟨root,active,here⟩ := built.forest.covered x
  have fromRoot := good_reaches (built.forest.valid root active) here
  rw [built.forest.rooted root active] at fromRoot
  obtain ⟨r,found,site⟩ := List.mem_map.mp
    (covers_search _ _ _ _ (reached.append (good_reverse fromRoot)))
  by_cases parent : r.parent.isSome
  · exact False.elim ((built.active root).mp active ⟨r,found,site,parent⟩)
  · rcases Discovery.provenance (physicalRow g A ids) univ [origin] r found with seed | ⟨p,_,child⟩
    · have same : r=origin := List.mem_singleton.mp seed
      have atSource : root=s := site.symm.trans (congrArg Discovery.Record.site same)
      simpa [atSource] using here
    · obtain ⟨⟨_,_⟩,_,eq⟩ := List.mem_map.mp child
      subst r
      exact False.elim (parent rfl)

theorem RootedComponent.reachable {g : Graph n m W} {ids : List (Fin m)} {s : Site n}
    (t : RootedComponent g ids s) {x : Site n} (site : x∈t.tree.sites) :
    TruncatedPrim.Walk g ids s x :=
  t.root ▸ good_reaches t.valid site

end UndirectedSSSP.MSTTreeBuilder
