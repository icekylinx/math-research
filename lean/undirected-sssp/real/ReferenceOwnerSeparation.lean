import ReferenceOwnerCoverage

/-! Fundamental cuts of the exact rooted reference tree. A witness retains
the original reduced row ID and distinguishes its two actual endpoints.
No other retained tree row crosses the same partition. -/

noncomputable section

namespace UndirectedSSSP.ReferenceOwnerSeparation

open scoped NNReal
open TruncatedPrim (Graph Dart tail head Walk)
open MSTTreeBuilder (Named Good)

variable {n m : Nat} {W : Type*}

private theorem named_subset {g : Graph n m W} {selected : List (Fin m)} {t : Named n m}
    (good : Good g selected t) : t.ids⊆selected := by
  induction good with
  | vertex => simp [Named.ids]
  | @join l r gl gr d retained src dst separate il ir =>
    intro j member
    rcases List.mem_cons.mp member with rfl | more
    · exact retained
    · rcases List.mem_append.mp more with left | right
      · exact il left
      · exact ir right

structure Fundamental (g : Graph n m W) (tree : List (Fin m)) (i : Fin m) where
  side : Fin n → Bool
  separates : side (g.edge i).x≠side (g.edge i).y
  only : ∀ j∈tree, side (g.edge j).x≠side (g.edge j).y → j=i

private theorem crosses_dart (g : Graph n m W) (side : Fin n → Bool) (d : Dart m) :
    side (g.edge d.1).x≠side (g.edge d.1).y ↔ side (tail g d)≠side (head g d) := by
  rcases d with ⟨i,face⟩
  cases face
  · rfl
  · exact ⟨Ne.symm,Ne.symm⟩

theorem fundamental [LinearOrder W] (g : Graph n m W) (ids : List (Fin m))
    (safe : ∀ i∈ids,g.edge i∈Kruskal.forest (TruncatedPrim.input g)) {i : Fin m} (found : i∈ids) :
    Nonempty (Fundamental g ids i) := by
  obtain ⟨side,cross,only⟩ := ForestCuts.all _ (safe i found)
  refine ⟨⟨side,cross,?_⟩⟩
  intro j retained across
  exact g.unique (congrArg Kruskal.Edge.cost (only _ (safe j retained) across))

theorem Fundamental.constant {g : Graph n m W} {ids keep : List (Fin m)} {i : Fin m}
    (part : Fundamental g ids i)
    (subset : keep⊆ids) (removed : i∉keep) {x y : Fin n} (path : Walk g keep x y) :
    part.side x=part.side y := by
  induction path with
  | nil => rfl
  | cons arc rest ih =>
    obtain ⟨d,kept,source,target⟩ := arc
    have same : part.side (tail g d)=part.side (head g d) := by
      by_contra crosses
      have eq := part.only d.1 (subset kept) ((crosses_dart g part.side d).mpr crosses)
      exact removed (eq ▸ kept)
    exact (source ▸ target ▸ same).trans ih

open TreeMarks (Forest)
open ReferenceCorridors (Request requests extend Ready)
open PostorderMarks (labels)

private theorem extends_tail {V E : Type*} (mark : V → Bool) (f : Forest (V × Option E))
    (arm : Option (V × List E)) (prior : List (Request V E)) : prior⊆requests mark f arm prior := by
  induction f generalizing arm prior with
  | nil => exact fun _ h => h
  | node a c s ic is =>
    rcases a with ⟨v,d⟩
    intro q old
    simp only [requests]
    split
    · apply ic
      cases h : extend arm d with
      | none => exact is _ _ old
      | some value =>
        rcases value with ⟨u,ds⟩
        cases ds with
        | nil => exact is _ _ old
        | cons id ds => exact List.mem_cons_of_mem _ (is _ _ old)
    · exact ic _ _ (is _ _ old)

private def RequestLink {V E : Type*} (rs : List (Request V E)) (x y : V) : Prop :=
  ∃ r∈rs,r.upper=x ∧ r.lower=y

private theorem widen_request {V E : Type*} {rs ts : List (Request V E)}
    (subset : rs⊆ts) {x y : V} (path : Bottleneck.Path (RequestLink rs) x y) :
    Bottleneck.Path (RequestLink ts) x y :=
  path.mono (fun ⟨r,kept,upper,lower⟩ => ⟨r,subset kept,upper,lower⟩)

private theorem request_tree {g : Graph n m W} {ids : List (Fin m)} (mark : Fin n → Bool)
    {parent : Option (Fin n)} {f : Forest (Fin n × Option (Dart m))}
    (ready : Ready g ids parent f) (nonroot : parent.isSome=true)
    (root : Fin n) (arm : List (Dart m)) (prior : List (Request (Fin n) (Dart m)))
    (y : Fin n) (present : y∈labels Prod.fst f) (marked : mark y=true) :
    Bottleneck.Path (RequestLink (requests mark f (some (root,arm)) prior)) root y := by
  induction ready generalizing root arm prior y with
  | nil => simp [labels] at present
  | @node parent v inc c s incoming rc rs ic is =>
    cases incoming with
    | root v => simp at nonroot
    | edge d kept =>
      let v := head g d
      let accumulated := requests mark s (some (root,arm)) prior
      rcases List.mem_cons.mp present with same | subtree
      · change y=v at same
        subst y
        let request : Request (Fin n) (Dart m) := ⟨root,v,d::arm⟩
        have held : request∈requests mark (.node (v,some d) c s) (some (root,arm)) prior := by
          simp only [requests,marked,ite_true,extend,Option.map_some]
          exact extends_tail mark c (some (v,[])) (request::accumulated) List.mem_cons_self
        exact .cons ⟨request,held,rfl,rfl⟩ (.nil _)
      · rcases List.mem_append.mp subtree with left | right
        · cases phase : mark v
          · exact ic rfl root (d::arm) accumulated y left marked
              |> fun route => by simpa only [requests,v,phase,Bool.false_eq_true,ite_false,extend,Option.map_some] using route
          · let request : Request (Fin n) (Dart m) := ⟨root,v,d::arm⟩
            have held : request∈requests mark c (some (v,[])) (request::accumulated) :=
              extends_tail mark c (some (v,[])) (request::accumulated) List.mem_cons_self
            have rest := ic rfl v [] (request::accumulated) y left marked
            have route : Bottleneck.Path (RequestLink (requests mark c (some (v,[])) (request::accumulated))) root y :=
              .cons ⟨request,held,rfl,rfl⟩ rest
            simpa only [requests,v,phase,ite_true,extend,Option.map_some] using route
        · have route := is rfl root arm prior y right marked
          apply widen_request ?_ route
          simp only [requests,extend,Option.map_some]
          split
          · exact fun _ h => extends_tail mark _ _ _ (List.mem_cons_of_mem _ h)
          · exact extends_tail mark _ _ _

private theorem shape_single {n m : Nat} (t : Named n m) (incoming : Option (Dart m))
    (c : Forest (Fin n × Option (Dart m))) :
    ∃ children, ReferenceCorridors.shape t incoming c .nil=.node (t.root,incoming) children .nil := by
  induction t generalizing c with
  | vertex v => exact ⟨c,rfl⟩
  | join l d r il ir => exact il _

private theorem shape_has {n m : Nat} (t : Named n m) (incoming : Option (Dart m))
    (c s : Forest (Fin n × Option (Dart m))) (x : Fin n) :
    x∈labels Prod.fst (ReferenceCorridors.shape t incoming c s) ↔ x∈t.sites ∨
      x∈labels Prod.fst c ∨ x∈labels Prod.fst s := by
  induction t generalizing incoming c s with
  | vertex v => simp [ReferenceCorridors.shape,Named.sites,labels]
  | join l d r il ir =>
    simp only [ReferenceCorridors.shape,il,ir,Named.sites,Finset.mem_union,labels,List.not_mem_nil,false_or]
    tauto

private inductive Simple {V : Type*} (step : V → V → Prop) : V → List V → V → Prop
  | nil (x) : Simple step x [x] x
  | cons {x y z sites} (edge : step x y) (path : Simple step y sites z) (fresh : x∉sites) :
      Simple step x (x::sites) z

private theorem Simple.first_mem {V : Type*} {step : V → V → Prop} {x xs y}
    (path : Simple step x xs y) : x∈xs := by
  cases path <;> exact List.mem_cons_self

private theorem Simple.suffix {V : Type*} {step : V → V → Prop} {x xs y}
    (path : Simple step x xs y) {z : V} (found : z∈xs) :
    ∃ ys, Simple step z ys y := by
  induction path with
  | nil x =>
    have equals := List.mem_singleton.mp found
    exact ⟨[z],equals.symm ▸ Simple.nil x⟩
  | cons edge rest fresh ih =>
    rcases List.mem_cons.mp found with rfl | later
    · exact ⟨_,Simple.cons edge rest fresh⟩
    · exact ih later

private theorem simple_of_walk {V : Type*} {step : V → V → Prop} {x y}
    (path : Bottleneck.Path step x y) : ∃ xs, Simple step x xs y := by
  classical
  induction path with
  | nil => exact ⟨_,Simple.nil _⟩
  | @cons a b c edge rest ih =>
    obtain ⟨xs,tail⟩ := ih
    by_cases prior : a∈xs
    · exact tail.suffix prior
    · exact ⟨_,.cons edge tail prior⟩

private theorem Simple.constant {V C : Type*} {step : V → V → Prop} {x xs y}
    (path : Simple step x xs y) (color : V → C)
    (agrees : ∀ a∈xs,∀ b∈xs,step a b → color a=color b) : color x=color y := by
  induction path with
  | nil => rfl
  | cons edge rest fresh ih =>
    exact (agrees _ List.mem_cons_self _ (List.mem_cons_of_mem _ rest.first_mem) edge).trans
      (ih (fun a first b second => agrees a (List.mem_cons_of_mem _ first) b (List.mem_cons_of_mem _ second)))

section Geometry

variable {k : Nat} {s : Fin n} {es : OriginalMarks.Original n m}
  {p : OriginalMarks.Prepared es s k} {g : HardeningPipeline.Geometry es p}
  {included : ∀ x, OriginalMarks.selected p x=true → g.stage.hard.get x=true}

local notation "Result" => ReferencePivots.Result g included
private abbrev tagged (out : Result) := ReferenceMarkedForest.graph (HostReferencePairs.reduce out.reference.edges)

/-- The two actual pivots of any emitted corridor have different post-cut
components. Their retained side paths identify them with opposite sides
of the fundamental cut of the same original tree edge. -/
theorem cut_pivots_separated (out : Result) {cut} (found : cut∈ReferenceCorridors.compile out) :
    ¬ Walk (tagged out) (ReferenceOwners.uncut out) cut.upper cut.lower := by
  let ids := ReferenceMarkedForest.unionIds out.first out.connected
  have deleted : cut.edge.1∈ReferenceOwners.cutIds out := List.mem_map.mpr ⟨cut,found,rfl⟩
  have retained : cut.edge.1∈ids := ReferenceDetours.corridor_kept out found
  obtain ⟨part⟩ := fundamental (tagged out) ids
    (fun j h => (ReferenceMarkedForest.union_fixed out.first out.connected j).mp h) retained
  have subset : ReferenceOwners.uncut out⊆ids :=
    fun x present => named_subset out.tree.valid ((ReferenceOwners.uncut_iff out x).mp present).1
  have absent : cut.edge.1∉ReferenceOwners.uncut out := fun included =>
    ((ReferenceOwners.uncut_iff out _).mp included).2 deleted
  have bounded : ReferenceOwnerCoverage.belowCut out cut⊆ReferenceOwners.uncut out :=
    fun _ member => (List.mem_filter.mp member).1
  obtain ⟨_,_,upper,lower⟩ := ReferenceOwnerCoverage.cut_retained_walks out found
  have pinnedUpper := part.constant subset absent (TruncatedPrim.widen bounded upper)
  have pinnedLower := part.constant subset absent (TruncatedPrim.widen bounded lower)
  intro connected
  have contradiction := (crosses_dart _ part.side cut.edge).mp part.separates
  exact contradiction ((pinnedUpper.symm.trans (part.constant subset absent connected)).trans pinnedLower)

open ReferenceDetours (Host)

/-- The graph of actual downward pivot requests reaches every actual pivot
from the source pivot. Each edge comes from the exact corridor ledger. -/
theorem pivot_request_reach (out : Result) (x : Host out) (pivot : ReferenceCorridors.pivotBits out x=true) :
    Bottleneck.Path (RequestLink (requests (ReferenceCorridors.pivotBits out) (ReferenceCorridors.shapeOf out) none []))
      out.tree.tree.root x := by
  let mark := ReferenceCorridors.pivotBits out
  have origin : mark out.tree.tree.root=true := by
    apply (ReferenceCorridors.pivot_at out _).mpr
    rw [out.tree.root,ReferenceMarkedForest.oldSource,HostReference.site_address]
    exact out.source_pivot
  obtain ⟨c,rooted⟩ := shape_single out.tree.tree none .nil
  have structureOK := ReferenceCorridors.ready_shape out.tree.valid (.root _) (.nil _) (.nil _)
  rw [rooted] at structureOK
  have child : Ready (tagged out) (ReferenceMarkedForest.unionIds out.first out.connected) (some out.tree.tree.root) c := by
    cases structureOK with
    | node _ kids _ => exact kids
  have there : x∈labels Prod.fst (ReferenceCorridors.shapeOf out) :=
    (shape_has _ _ _ _ _).mpr (.inl (out.tree.allSites ▸ Finset.mem_univ x))
  rw [ReferenceCorridors.shapeOf,rooted] at there ⊢
  rcases List.mem_cons.mp there with atRoot | other
  · change x=out.tree.tree.root at atRoot
    subst x
    exact .nil _
  · have inChild : x∈labels Prod.fst c := by simpa [labels] using other
    have path := request_tree mark child rfl out.tree.tree.root [] [] x inChild pivot
    change Bottleneck.Path (RequestLink (requests mark (.node (out.tree.tree.root,none) c .nil) none []))
      out.tree.tree.root x
    simpa only [requests,origin,ite_true,extend] using path

def PivotLink (out : Result) (a b : Host out) : Prop :=
  ∃ cut∈ReferenceCorridors.compile out,cut.upper=a ∧ cut.lower=b

theorem pivot_cut_reach (out : Result) (x : Host out) (pivot : ReferenceCorridors.pivotBits out x=true) :
    Bottleneck.Path (PivotLink out) out.tree.tree.root x := by
  apply (pivot_request_reach out x pivot).mono
  intro a b
  rintro ⟨r,found,upper,lower⟩
  obtain ⟨c,emitted,first,last,_,_,_⟩ := ReferenceCorridors.compiled_request out found
  exact ⟨c,emitted,first.trans upper,last.trans lower⟩

def PivotStep (out : Result) (a b : Host out) : Prop :=
  PivotLink out a b ∨ PivotLink out b a

private theorem cuts_state {out : Result} {id}
    (part : Fundamental (tagged out) (ReferenceMarkedForest.unionIds out.first out.connected) id)
    (deleted : id∈ReferenceOwners.cutIds out) {c} (found : c∈ReferenceCorridors.compile out) :
    part.side c.upper=part.side (tail (tagged out) c.edge) ∧
    part.side c.lower=part.side (head (tagged out) c.edge) := by
  have subset : ReferenceOwners.uncut out⊆ReferenceMarkedForest.unionIds out.first out.connected :=
    fun x present => named_subset out.tree.valid ((ReferenceOwners.uncut_iff out x).mp present).1
  have absent : id∉ReferenceOwners.uncut out := fun included =>
    ((ReferenceOwners.uncut_iff out _).mp included).2 deleted
  have bounded : ReferenceOwnerCoverage.belowCut out c⊆ReferenceOwners.uncut out :=
    fun _ member => (List.mem_filter.mp member).1
  obtain ⟨_,_,upper,lower⟩ := ReferenceOwnerCoverage.cut_retained_walks out found
  exact ⟨part.constant subset absent (TruncatedPrim.widen bounded upper),
    part.constant subset absent (TruncatedPrim.widen bounded lower)⟩

private theorem cuts_color {out : Result} {id}
    (part : Fundamental (tagged out) (ReferenceMarkedForest.unionIds out.first out.connected) id)
    (deleted : id∈ReferenceOwners.cutIds out) {c} (found : c∈ReferenceCorridors.compile out)
    (other : c.edge.1≠id) : part.side c.upper=part.side c.lower := by
  have join : part.side (tail (tagged out) c.edge)=part.side (head (tagged out) c.edge) := by
    by_contra disagree
    exact other (part.only _ (ReferenceDetours.corridor_kept out found) ((crosses_dart _ _ _).mpr disagree))
  obtain ⟨left,right⟩ := cuts_state part deleted found
  exact (left.trans join).trans right.symm

/-- Two different actual pivots cannot lie in the same retained component
after the corridor cuts. On a simple pivot route, the first cut changes
its fundamental partition and none of the subsequent cuts changes it. -/
theorem pivots_unique (out : Result) (x y : Host out) (px : ReferenceCorridors.pivotBits out x=true)
    (py : ReferenceCorridors.pivotBits out y=true)
    (uncut : Walk (tagged out) (ReferenceOwners.uncut out) x y) : x=y := by
  have pathX : Bottleneck.Path (PivotStep out) out.tree.tree.root x :=
    (pivot_cut_reach out x px).mono (fun h => .inl h)
  have pathY : Bottleneck.Path (PivotStep out) out.tree.tree.root y :=
    (pivot_cut_reach out y py).mono (fun h => .inl h)
  have back : Bottleneck.Path (PivotStep out) x out.tree.tree.root :=
    Kruskal.reverse_path (fun h => h.symm) pathX
  obtain ⟨xs,path⟩ := simple_of_walk (back.append pathY)
  cases path with
  | nil => rfl
  | @cons a b end_ sites first rest fresh =>
    have separates {c} (found : c∈ReferenceCorridors.compile out)
        (ends : (c.upper=x ∧ c.lower=b) ∨ (c.upper=b ∧ c.lower=x)) : False := by
      let ids := ReferenceMarkedForest.unionIds out.first out.connected
      have kept : c.edge.1∈ids := ReferenceDetours.corridor_kept out found
      have deleted : c.edge.1∈ReferenceOwners.cutIds out := List.mem_map.mpr ⟨c,found,rfl⟩
      obtain ⟨part⟩ := fundamental (tagged out) ids
        (fun j h => (ReferenceMarkedForest.union_fixed out.first out.connected j).mp h) kept
      have side := cuts_state part deleted found
      have different := (crosses_dart (tagged out) part.side c.edge).mp part.separates
      have portal : part.side c.upper≠part.side c.lower :=
        fun same => different ((side.1.symm.trans same).trans side.2)
      have firstBreak : part.side x≠part.side b := by
        rcases ends with ⟨left,right⟩ | ⟨left,right⟩
        · exact left ▸ right ▸ portal
        · exact Ne.symm (left ▸ right ▸ portal)
      have preserved : part.side b=part.side y := by
        apply rest.constant part.side
        intro here hereIn there thereIn edge
        have avoid {d} (used : d∈ReferenceCorridors.compile out)
            (poles : (d.upper=here ∧ d.lower=there) ∨ (d.upper=there ∧ d.lower=here)) : d.edge.1≠c.edge.1 := by
          intro common
          have eq := ReferenceOwnerCoverage.cut_id_unique out used found common
          subst d
          apply fresh
          rcases ends with ⟨left,_⟩ | ⟨_,right⟩ <;> rcases poles with ⟨first,last⟩ | ⟨first,last⟩
          · exact left ▸ first ▸ hereIn
          · exact left ▸ first ▸ thereIn
          · exact right ▸ last ▸ thereIn
          · exact right ▸ last ▸ hereIn
        rcases edge with ⟨d,used,left,right⟩ | ⟨d,used,left,right⟩
        · exact left ▸ right ▸ cuts_color part deleted used (avoid used (.inl ⟨left,right⟩))
        · exact (left ▸ right ▸ cuts_color part deleted used (avoid used (.inr ⟨left,right⟩))).symm
      have subset : ReferenceOwners.uncut out⊆ids :=
        fun x present => named_subset out.tree.valid ((ReferenceOwners.uncut_iff out x).mp present).1
      have absent : c.edge.1∉ReferenceOwners.uncut out := fun included =>
        ((ReferenceOwners.uncut_iff out _).mp included).2 deleted
      exact firstBreak ((part.constant subset absent uncut).trans preserved.symm)
    rcases first with ⟨c,found,above,below⟩ | ⟨c,found,above,below⟩
    · exact (separates found (.inl ⟨above,below⟩)).elim
    · exact (separates found (.inr ⟨above,below⟩)).elim

end Geometry
end UndirectedSSSP.ReferenceOwnerSeparation
