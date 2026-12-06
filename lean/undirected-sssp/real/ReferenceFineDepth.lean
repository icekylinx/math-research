import ReferenceFinePhysical

/-! Bound the depth of a recovered fine arm by the actual postorder
threshold on the retained owner tree, including its quotient root. -/

noncomputable section
namespace UndirectedSSSP.ReferenceFineDepth

open scoped NNReal
open OriginalOutput (Incident)
open MSTTreeBuilder (Named Good)
open TruncatedPrim (Walk)
open ReferenceFineForest (treeRows ArmIndex marked)
open ReferenceFineSelection (Site rooted graph)
open ReferenceRadialAuxiliary (compile project projectRow)
open ReferenceFineRefinement (priceAt priceAt_trail)
open AutomaticMarkedMST (shape adjacent vertices)
open PostorderMarks (labels edge flags)
open Relation (ReflTransGen)

private theorem named_row {N M : Nat} {W : Type*} {G : TruncatedPrim.Graph N M W}
    {ids : List (Fin M)} {t : Named N M} (good : Good G ids t) {j : Fin M} (found : j ∈ t.ids) :
    j ∈ ids ∧ adjacent t (G.edge j).x (G.edge j).y ∧ adjacent t (G.edge j).y (G.edge j).x := by
  induction good with
  | vertex v => contradiction
  | @join l r left right d kept src dst sep ihL ihR =>
    rcases List.mem_cons.mp found with rfl | later
    · refine ⟨kept,?_,?_⟩ <;> obtain ⟨i,rev⟩ := d <;> cases rev
      · exact .inr (.inr (.inl ⟨src,dst⟩))
      · exact .inr (.inr (.inr ⟨src,dst⟩))
      · exact .inr (.inr (.inr ⟨src,dst⟩))
      · exact .inr (.inr (.inl ⟨src,dst⟩))
    · rcases List.mem_append.mp later with hl | hr
      · obtain ⟨kept,f,b⟩ := ihL hl
        exact ⟨kept,.inl f,.inl b⟩
      · obtain ⟨kept,f,b⟩ := ihR hr
        exact ⟨kept,.inr (.inl f),.inr (.inl b)⟩

private theorem path_same {N M : Nat} {W : Type*} {G : TruncatedPrim.Graph N M W}
    {ids : List (Fin M)} {a b : Fin N} (route : Walk G ids a b) (side : Fin N → Bool)
    (constant : ∀ i ∈ ids, side (G.edge i).x = side (G.edge i).y) : side a = side b := by
  induction route with
  | nil => rfl
  | cons arc _ ih =>
    obtain ⟨⟨j,face⟩,selected,rfl,rfl⟩ := arc
    have eq := constant j selected
    cases face
    · exact eq.trans ih
    · exact eq.symm.trans ih

variable {n m k : Nat} {s : Fin n} {es : OriginalMarks.Original n m}
  {p : OriginalMarks.Prepared es s k} {g : HardeningPipeline.Geometry es p}
  {included : ∀ x, OriginalMarks.selected p x = true → g.stage.hard.get x = true}
local notation "Result" => ReferencePivots.Result g included

private theorem row_adjacent (out : Result) (eta : ℝ≥0) (positive : ∀ i, 0 < (es i).cost)
    (j : ArmIndex out) :
    let t := (rooted out eta positive).tree
    let e := (treeRows out).get j
    adjacent t e.left e.right ∧ adjacent t e.right e.left := by
  let R := rooted out eta positive
  let G := graph out eta positive
  let red := HostReferencePairs.reduce out.reference.edges
  let i := (ReferenceOwners.uncut out).get j
  obtain ⟨cut⟩ := ReferenceRadialTree.fundamental out eta positive (List.get_mem _ j)
  have cross : ∃ v ∈ R.tree.ids, cut.side (G.edge v).x ≠ cut.side (G.edge v).y := by
    by_contra! none
    have left := ReferenceRadialMST.tree_reaches R.valid (ReferenceFineSelection.rooted_host out eta positive (red.get i).left)
    have right := ReferenceRadialMST.tree_reaches R.valid (ReferenceFineSelection.rooted_host out eta positive (red.get i).right)
    exact cut.separates ((path_same left cut.side none).symm.trans (path_same right cut.side none))
  obtain ⟨v,selected,different⟩ := cross
  obtain ⟨physical,fwd,bwd⟩ := named_row R.valid selected
  obtain ⟨slot,_,rfl⟩ := List.mem_map.mp physical
  have read := ReferenceFineForest.tree_read out eta positive slot
  change cut.side ((compile out eta positive).get _).left ≠ cut.side ((compile out eta positive).get _).right at different
  change adjacent R.tree ((compile out eta positive).get _).left ((compile out eta positive).get _).right at fwd
  change adjacent R.tree ((compile out eta positive).get _).right ((compile out eta positive).get _).left at bwd
  rw [read,ReferenceFinePhysical.literal] at different fwd bwd
  have same := cut.only _ (List.get_mem _ slot) different
  dsimp only
  rw [ReferenceFinePhysical.literal,←same]
  exact ⟨fwd,bwd⟩

private theorem shape_labels {N M} (t : Named N M) (c s : TreeMarks.Forest (Fin N)) :
    labels id (shape t c s) = vertices t ++ labels id c ++ labels id s := by
  induction t generalizing c s with
  | vertex v => rfl
  | join l d r il ir => simp [shape,vertices,il,ir,labels,List.append_assoc]

private theorem soft_site (out : Result) (eta : ℝ≥0) (positive : ∀ i, 0 < (es i).cost)
    (limit : Nat) (nonzero : 0 < limit) {x : Site out} (soft : marked out eta positive limit nonzero x=false) :
    x ∈ (rooted out eta positive).tree.sites := by
  cases x using Fin.cases with
  | zero => exact (rooted out eta positive).covers _ (.nil _)
  | succ h =>
    have unused := (Bool.or_eq_false_iff.mp soft).2
    change ReferenceCorridors.pivotBits out h=false at unused
    simpa [project,unused] using ReferenceFineSelection.rooted_host out eta positive h

private theorem suffix {N M} {E : OriginalSSSP.Edges N M} {ids : List (Fin M)} {mark : Fin N → Bool}
    {e vs edges} (trail : ReferenceFineMetrics.Trail E ids mark e vs edges)
    (rel : Fin N → Fin N → Prop)
    (back : ∀ {j a b}, Incident (OriginalSSSP.Graph E) j a (E.get j).weight b →
      mark b=false → mark a=false → rel b a) :
    ∃ soft : List (Fin N), vs = soft ++ [e.item.host] ∧
      ∀ y ∈ soft, mark e.item.record.site=false ∧ mark y=false ∧ ReflTransGen rel e.item.record.site y := by
  induction trail with
  | root => exact ⟨[],rfl,by simp⟩
  | @step p vs ds x j prev inc kept ordinary ih =>
    obtain ⟨soft,eq,connected⟩ := ih
    refine ⟨x::soft,congrArg (x::·) eq,?_⟩
    intro y inside
    rcases List.mem_cons.mp inside with rfl | old
    · exact ⟨ordinary,ordinary,.refl⟩
    · obtain ⟨pr,cl,path⟩ := connected y old
      exact ⟨ordinary,cl,path.head (back inc ordinary pr)⟩

theorem depth_lt (out : Result) (eta : ℝ≥0) (positive : ∀ i, 0 < (es i).cost)
    (limit : Nat) (nonzero : 0 < limit) (x : Site out) :
    (priceAt out eta positive limit nonzero x).item.record.depth < limit := by
  let t := (rooted out eta positive).tree
  let base := shape t .nil .nil
  let f := (TreeMarks.mark limit base).1
  let marks := marked out eta positive limit nonzero
  have spec := TreeMarks.mark_spec limit base
  have fshape : f.map Prod.fst = base := spec.1
  have allLabels : labels Prod.fst f = labels id base := by rw [←fshape,PostorderMarks.labels_map]; rfl
  have clean {y : Site out} (h : marks y=false) : y∉flags f := by
    intro flagged
    have asBit := ((ReferenceFineSelection.select out eta positive limit nonzero).agreement y).mpr (.inr flagged)
    have cleared := (Bool.or_eq_false_iff.mp h).1
    exact Bool.noConfusion (cleared.symm.trans asBit)
  let R (a b : Site out) := edge Prod.fst f a b ∧ a∉flags f ∧ b∉flags f ∧ True ∧ True
  have back {j a b} (inc : Incident (OriginalSSSP.Graph (treeRows out)) j a ((treeRows out).get j).weight b)
      (bClear : marks b=false) (aClear : marks a=false) : R b a := by
    obtain ⟨e,read,_,ends⟩ := inc
    have actual : (treeRows out).get j = e := Option.some.inj read
    subst e
    have pair := row_adjacent out eta positive j
    have adj : adjacent t b a := by
      rcases ends with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact pair.2
      · exact pair.1
    have found := AutomaticMarkedMST.in_shape t .nil .nil b a (.inl adj)
    change edge id base b a at found
    rw [←fshape] at found
    exact ⟨(PostorderMarks.edge_map id Prod.fst f b a).mp found,clean bClear,clean aClear,trivial,trivial⟩
  obtain ⟨site,vs,ds,trail,simple⟩ := priceAt_trail out eta positive limit nonzero x
  obtain ⟨soft,eq,connected⟩ := suffix trail R back
  have size := trail.depth.2
  rw [eq,List.length_append,List.length_singleton] at size
  have unique := (List.nodup_append.mp (eq ▸ simple)).1
  cases soft with
  | nil => simp only [List.length_nil] at size; omega
  | cons h tail =>
    have plain := (connected h List.mem_cons_self).1
    have present : (priceAt out eta positive limit nonzero x).item.record.site ∈ labels Prod.fst f := by
      rw [allLabels,shape_labels]
      simp only [labels,List.append_nil]
      exact (AutomaticMarkedMST.vertex_mem _ _).mpr (soft_site out eta positive limit nonzero plain)
    obtain ⟨group,short,covers⟩ := PostorderMarks.component f spec.2.2.1
      (allLabels ▸ AutomaticMarkedMST.shape_unique (rooted out eta positive).valid) (fun _ => True)
      _ present (clean plain)
    have sub : (h::tail).toFinset ⊆ group.toFinset := by
      intro v mem
      exact List.mem_toFinset.mpr (covers v (connected v (List.mem_toFinset.mp mem)).2.2)
    have bound := (Finset.card_le_card sub).trans (List.toFinset_card_le group)
    rw [List.toFinset_card_of_nodup unique] at bound
    omega

end UndirectedSSSP.ReferenceFineDepth
