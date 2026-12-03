import ReferenceFineForest
import ReferenceFineMetrics

/-! Fine owner bottlenecks are minimized on the original retained radial
tree. Compare original tree paths to the quotient cut for each actual
selected fine parent edge, including equal numerical edge keys. -/

noncomputable section

namespace UndirectedSSSP.ReferenceFineMinimax

open scoped NNReal
open OriginalOutput (Incident)
open ReferenceFineMetrics (Entry Trail)
open ReferenceMarkedForest (initialName initialNumber firstGraph)
open ReferenceOwnerSeparation (Fundamental)
open TruncatedPrim (Walk tail head)

variable {n m : Nat} {E : OriginalSSSP.Edges n m} {marks : Fin n→Bool} {source : Fin n}
  {ids : List (Fin m)}

private abbrev Q (E : OriginalSSSP.Edges n m) (marks : Fin n→Bool) (source : Fin n) :=
  firstGraph E marks source

private abbrev name (marks : Fin n→Bool) (source : Fin n) :=
  initialNumber marks source

private theorem arc_endpoints {p : Entry n m} {x id}
    (row : Incident (OriginalSSSP.Graph E) id p.item.record.site (E.get id).weight x) :
    ((E.get id).left=p.item.record.site ∧ (E.get id).right=x) ∨
    ((E.get id).left=x ∧ (E.get id).right=p.item.record.site) := by
  obtain ⟨edge,read,_,ends⟩ := row
  have actual : E.get id=edge := Option.some.inj read
  subst edge
  exact ends

private theorem touches {r : Entry n m} {vs ds}
    (trail : Trail E ids marks r vs ds) {i} (used : i∈ds) :
    (E.get i).left∈vs ∧ (E.get i).right∈vs := by
  induction trail with
  | root => contradiction
  | @step p vs es x j prior row _ _ ih =>
    rcases List.mem_cons.mp used with rfl | earlier
    · obtain ⟨rest,layout⟩ := prior.head
      have located : p.item.record.site ∈ x::vs := List.mem_cons_of_mem _ (layout ▸ List.mem_cons_self)
      have current : x∈x::vs := List.mem_cons_self
      rcases arc_endpoints row with ⟨a,b⟩ | ⟨a,b⟩
      · exact ⟨a ▸ located,b ▸ current⟩
      · exact ⟨a ▸ current,b ▸ located⟩
    · obtain ⟨a,b⟩ := ih earlier
      exact ⟨List.mem_cons_of_mem _ a,List.mem_cons_of_mem _ b⟩

private theorem same_except {i j : Fin m} (part : Fundamental (Q E marks source) ids i)
    {p : Entry n m} {x} (row : Incident (OriginalSSSP.Graph E) j p.item.record.site (E.get j).weight x)
    (kept : j∈ids) (apart : j≠i) :
    part.side (name marks source p.item.record.site) = part.side (name marks source x) := by
  have eq : part.side (name marks source (E.get j).left) =
      part.side (name marks source (E.get j).right) :=
    by_contra (fun cross => apart (part.only j kept cross))
  rcases arc_endpoints row with ⟨a,b⟩ | ⟨a,b⟩
  · exact a ▸ b ▸ eq
  · exact (a ▸ b ▸ eq).symm

private theorem no_cut_cross {i : Fin m} (part : Fundamental (Q E marks source) ids i)
    {r : Entry n m} {vs ds} (trail : Trail E ids marks r vs ds) (closed : i∉ds) :
    part.side (name marks source r.item.host) = part.side (name marks source r.item.record.site) := by
  induction trail with
  | root => rfl
  | @step p vs ds x j _ row kept _ ih =>
    have old := ih (fun found => closed (List.mem_cons_of_mem _ found))
    exact old.trans (same_except part row kept (fun eq => closed (eq ▸ List.mem_cons_self)))

private theorem cut_cross {i : Fin m} (part : Fundamental (Q E marks source) ids i)
    {r : Entry n m} {vs ds} (trail : Trail E ids marks r vs ds) (simple : vs.Nodup) (crossing : i∈ds) :
    part.side (name marks source r.item.host) ≠ part.side (name marks source r.item.record.site) := by
  induction trail with
  | root => contradiction
  | @step p vs ds x j prior row kept _ ih =>
    obtain ⟨fresh,oldSimple⟩ := List.nodup_cons.mp simple
    have unused : j∉ds := by
      intro earlier
      obtain ⟨left,right⟩ := touches prior earlier
      rcases arc_endpoints row with ⟨_,x0⟩ | ⟨x0,_⟩
      · exact fresh (x0 ▸ right)
      · exact fresh (x0 ▸ left)
    rcases List.mem_cons.mp crossing with same | earlier
    · subst i
      have before := no_cut_cross part prior unused
      have across : part.side (name marks source p.item.record.site) ≠ part.side (name marks source x) := by
        have sep := part.separates
        change part.side (name marks source (E.get j).left) ≠ part.side (name marks source (E.get j).right) at sep
        rcases arc_endpoints row with ⟨a,b⟩ | ⟨a,b⟩
        · exact a ▸ b ▸ sep
        · exact (a ▸ b ▸ sep).symm
      exact fun eq => across (before.symm.trans eq)
    · have same := same_except part row kept (fun eq => unused (eq.symm ▸ earlier))
      exact fun eq => ih oldSimple earlier (eq.trans same.symm)

private theorem weight_key_lt {a b : Fin m} (cheap : (E.get a).weight < (E.get b).weight) :
    ((Q E marks source).edge a).cost < ((Q E marks source).edge b).cost := by
  exact Prod.Lex.left _ _ cheap

private theorem cheap_row {i j : Fin m} (conn : TruncatedPrim.Connected (Q E marks source))
    (part : Fundamental (Q E marks source) (HandledPrimMST.four (Q E marks source) conn).kept i)
    (cheap : (E.get j).weight < (E.get i).weight) :
    part.side (name marks source (E.get j).left) = part.side (name marks source (E.get j).right) := by
  let graph := Q E marks source
  let run := HandledPrimMST.four graph conn
  have path := HandledPrimMST.spanning graph conn (graph.edge j).x (graph.edge j).y
  let allowed := run.kept.filter (fun z => decide ((graph.edge z).cost≤(graph.edge j).cost))
  have shortPath : Walk graph allowed (graph.edge j).x (graph.edge j).y := by
    have step := MSTCutReplacement.replacement graph run.kept.toFinset j
      (fun id kept => run.witnessed id (List.mem_toFinset.mp kept))
      (path.mono (fun ⟨d,k,s,t⟩ => ⟨d,List.mem_toFinset.mpr k,s,t⟩))
    apply step.mono
    intro u v edge
    obtain ⟨d,retained,s,t⟩ := edge
    obtain ⟨keep,key⟩ := Finset.mem_filter.mp retained
    exact ⟨d,List.mem_filter.mpr ⟨List.mem_toFinset.mp keep,decide_eq_true_eq.mpr key⟩,s,t⟩
  have subset : allowed ⊆ run.kept := fun _ h => (List.mem_filter.mp h).1
  have excludes : i∉allowed := fun h =>
    (not_le_of_gt (weight_key_lt (marks := marks) (source := source) cheap))
      (decide_eq_true_eq.mp (List.mem_filter.mp h).2)
  exact part.constant subset excludes shortPath

/-- Each recovered fine radius lower-bounds the bottleneck of any path
from that site to any fine mark on the actual owner tree. -/
theorem route_radius_le (conn : TruncatedPrim.Connected (Q E marks source))
    {r : Entry n m} {vs ds}
    (trail : Trail E (HandledPrimMST.four (Q E marks source) conn).kept marks r vs ds)
    (simple : vs.Nodup) {bound : ℝ≥0} {root : Fin n} (atMark : marks root=true)
    (path : Bottleneck.Path (fun a b => ∃ j : Fin m, (E.get j).weight≤bound ∧
      Incident (OriginalSSSP.Graph E) j a (E.get j).weight b) r.item.record.site root) :
    r.radius≤bound := by
  apply trail.radius_le
  intro i belongs
  by_contra! cheap
  let run := HandledPrimMST.four (Q E marks source) conn
  obtain ⟨part⟩ := ReferenceOwnerSeparation.fundamental (Q E marks source) run.kept
    (fun j h => (HandledPrimMST.exact_forest (Q E marks source) conn j).mp h)
    (trail.all_edges belongs).1
  have same (x : Fin n) (marked : marks x=true) : name marks source x=name marks source source := by
    apply (ReferenceMarkedForest.number_eq (initialName marks source) x source).mpr
    simp [initialName,marked]
  have all {x y : Fin n} (route : Bottleneck.Path (fun a b => ∃ j : Fin m, (E.get j).weight≤bound ∧
      Incident (OriginalSSSP.Graph E) j a (E.get j).weight b) x y) :
      part.side (name marks source x) = part.side (name marks source y) := by
    induction route with
    | nil => rfl
    | cons row _ ih =>
      obtain ⟨i,price,edge,read,_,ends⟩ := row
      have actual : E.get i=edge := Option.some.inj read
      subst edge
      have side := cheap_row conn part (price.trans_lt cheap)
      rcases ends with ⟨a,b⟩ | ⟨a,b⟩
      · exact (a ▸ b ▸ side).trans ih
      · exact (a ▸ b ▸ side).symm.trans ih
  exact cut_cross part trail simple belongs
    (by rw [same _ trail.marked,← same _ atMark,all path])


private theorem marked_name {x : Fin n} (hit : marks x=true) :
    name marks source x = name marks source source := by
  apply (ReferenceMarkedForest.number_eq (initialName marks source) x source).mpr
  simp [initialName,hit]

private theorem marked_walk_unique (conn : TruncatedPrim.Connected (Q E marks source))
    {x y : Fin n} (atX : marks x=true) (atY : marks y=true)
    (walk : Walk (ReferenceMarkedForest.graph E) (HandledPrimMST.four (Q E marks source) conn).kept x y) :
    x=y := by
  let graph := ReferenceMarkedForest.graph E
  let run := HandledPrimMST.four (Q E marks source) conn
  let step := TruncatedPrim.arc graph run.kept
  have reaches : Relation.ReflTransGen step x y := by
    clear atX atY
    induction walk with
    | nil => exact .refl
    | cons arc _ ih => exact (Relation.ReflTransGen.single arc).trans ih
  obtain ⟨simple,single⟩ := NearestMarks.reach_simple reaches
  cases simple with
  | nil => rfl
  | @cons x next y edge rest =>
    obtain ⟨⟨i,dir⟩,kept,src,dst⟩ := edge
    obtain ⟨part⟩ := ReferenceOwnerSeparation.fundamental (Q E marks source) run.kept
      (fun j h => (HandledPrimMST.exact_forest _ conn j).mp h) kept
    have unusual : x ∉ rest.support := (List.nodup_cons.mp single).1
    have fixed {a b : Fin n} (route : NearestMarks.Walk step a b) (without : x∉route.support) :
        part.side (name marks source a) = part.side (name marks source b) := by
      induction route with
      | nil => rfl
      | @cons a c b arc rest ih =>
        obtain ⟨⟨j,face⟩,here,leftEnd,rightEnd⟩ := arc
        have cIn : c ∈ rest.support := by cases rest <;> exact List.mem_cons_self
        have other : j≠i := by
          intro same
          subst j
          have place : x=a ∨ x=c := by
            cases dir <;> cases face
            · exact .inl (src.symm.trans leftEnd)
            · exact .inr (src.symm.trans rightEnd)
            · exact .inr (src.symm.trans rightEnd)
            · exact .inl (src.symm.trans leftEnd)
          rcases place with rfl | rfl
          · exact without List.mem_cons_self
          · exact without (List.mem_cons_of_mem _ cIn)
        have endpoints : part.side (name marks source (E.get j).left) =
            part.side (name marks source (E.get j).right) :=
          by_contra (fun different => other (part.only _ here different))
        have same : part.side (name marks source a) = part.side (name marks source c) := by
          cases face
          · exact leftEnd ▸ rightEnd ▸ endpoints
          · change (E.get j).right=a at leftEnd
            change (E.get j).left=c at rightEnd
            exact (leftEnd ▸ rightEnd ▸ endpoints).symm
        exact same.trans (ih (fun h => without (List.mem_cons_of_mem _ h)))
    have opposite : part.side (name marks source x) ≠ part.side (name marks source next) := by
      have cut := part.separates
      change part.side (name marks source (E.get i).left) ≠ part.side (name marks source (E.get i).right) at cut
      cases dir
      · exact src ▸ dst ▸ cut
      · change (E.get i).right=x at src
        change (E.get i).left=next at dst
        exact (src ▸ dst ▸ cut).symm
    have sameSide : part.side (name marks source x) = part.side (name marks source y) := by
      rw [marked_name atX,marked_name atY]
    exact False.elim (opposite (sameSide.trans (fixed rest unusual).symm))

private theorem trail_reaches {r : Entry n m} {vs ds} (trail : Trail E ids marks r vs ds)
    {x : Fin n} (site : x∈vs) :
    Walk (ReferenceMarkedForest.graph E) ids r.item.host x := by
  induction trail generalizing x with
  | root =>
    have same := List.mem_singleton.mp site
    subst x
    exact .nil _
  | @step prior vs ds x id route row kept _ ih =>
    rcases List.mem_cons.mp site with rfl | earlier
    · obtain ⟨suffix,layout⟩ := route.head
      have here : prior.item.record.site∈vs := layout ▸ List.mem_cons_self
      have arc : TruncatedPrim.arc (ReferenceMarkedForest.graph E) ids prior.item.record.site x := by
        rcases arc_endpoints row with ⟨a,b⟩ | ⟨a,b⟩
        · exact ⟨(id,false),kept,a,b⟩
        · exact ⟨(id,true),kept,b,a⟩
      exact (ih here).append (.cons arc (.nil _))
    · exact ih earlier

private theorem reverse {G : TruncatedPrim.Graph n m W} {ids : List (Fin m)} {x y : Fin n}
    (path : Walk G ids x y) : Walk G ids y x := by
  apply Kruskal.reverse_path (r := TruncatedPrim.arc G ids) ?_ path
  rintro a b ⟨⟨i,face⟩,kept,rfl,rfl⟩
  exact ⟨(i,!face),kept,by cases face <;> rfl,by cases face <;> rfl⟩

/-- A retained-tree path at threshold b that changes the actual fine owner
must pay the entire fine radius at its starting endpoint. -/
theorem crossing_radius (conn : TruncatedPrim.Connected (Q E marks source))
    {r u : Entry n m} {vs ds ws es}
    (left : Trail E (HandledPrimMST.four (Q E marks source) conn).kept marks r vs ds)
    (right : Trail E (HandledPrimMST.four (Q E marks source) conn).kept marks u ws es)
    (simple : vs.Nodup) {bound : ℝ≥0}
    (different : r.item.host≠u.item.host)
    (path : Bottleneck.Path (fun a b => ∃ j : Fin m, (E.get j).weight≤bound ∧
      Incident (OriginalSSSP.Graph E) j a (E.get j).weight b) r.item.record.site u.item.record.site) :
    r.radius≤bound := by
  apply left.radius_le
  intro i belongs
  by_contra! cheap
  let run := HandledPrimMST.four (Q E marks source) conn
  obtain ⟨part⟩ := ReferenceOwnerSeparation.fundamental (Q E marks source) run.kept
    (fun j h => (HandledPrimMST.exact_forest (Q E marks source) conn j).mp h)
    (left.all_edges belongs).1
  have all {x y : Fin n} (route : Bottleneck.Path (fun a b => ∃ j : Fin m, (E.get j).weight≤bound ∧
      Incident (OriginalSSSP.Graph E) j a (E.get j).weight b) x y) :
      part.side (name marks source x) = part.side (name marks source y) := by
    induction route with
    | nil => rfl
    | cons row _ ih =>
      obtain ⟨i,price,edge,read,_,ends⟩ := row
      have actual : E.get i=edge := Option.some.inj read
      subst edge
      have side := cheap_row conn part (price.trans_lt cheap)
      rcases ends with ⟨a,b⟩ | ⟨a,b⟩
      · exact (a ▸ b ▸ side).trans ih
      · exact (a ▸ b ▸ side).symm.trans ih
  have also : i∈es := by
    by_contra absent
    have stayed := no_cut_cross part right absent
    apply cut_cross part left simple belongs
    rw [marked_name left.marked,← marked_name right.marked,stayed,all path]
  have touchesLeft := (touches left belongs).1
  have touchesRight := (touches right also).1
  exact different (marked_walk_unique conn left.marked right.marked
    ((trail_reaches left touchesLeft).append (reverse (trail_reaches right touchesRight))))

end UndirectedSSSP.ReferenceFineMinimax
