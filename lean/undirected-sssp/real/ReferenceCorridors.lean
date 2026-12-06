import ReferencePivots

/-! Select one maximum on every downward run between consecutive pivots
of the actual rooted hard-site MST. The compiler carries one endpoint and
one edge per tested arm. Expanded routes are used only as proof models. -/

noncomputable section

namespace UndirectedSSSP.ReferenceCorridors

open scoped NNReal
open TreeMarks (Forest)
open TruncatedPrim (Dart Graph Walk)
open MSTTreeBuilder (Named Good)

variable {V E W : Type*}

structure Cut (V E : Type*) where
  upper : V
  lower : V
  edge : E
  deriving Repr

/-- Extend the running maximum by one physical edge, using the old
maximum on ties. -/
def push [LinearOrder W] (price : E → W) (best : Option E) (incoming : Option E) : Option E :=
  match incoming,best with
  | none,_ => best
  | some d,none => some d
  | some d,some e => if price e<price d then some d else some e

/-- Visit each incidence of the rooted tree once. Siblings inherit the same
upper pivot, while the children of a pivot start a new corridor. -/
def scan [LinearOrder W] (pivot : V → Bool) (price : E → W) :
    Forest (V × Option E) → Option (V × Option E) → List (Cut V E) → List (Cut V E)
  | .nil, _, out => out
  | .node (v,incoming) c s, arm, out =>
    let tail := scan pivot price s arm out
    let extended := arm.map (fun (upper,best) => (upper,push price best incoming))
    if pivot v then
      let withCut := match extended with
        | some (upper,some best) => ⟨upper,v,best⟩::tail
        | _ => tail
      scan pivot price c (some (v,none)) withCut
    else scan pivot price c extended tail

/-- Attach each child root to its original retained dart. This is the same
ordered rooted shape as the preceding weighted seal pass. -/
def shape : Named n m → Option (Dart m) → Forest (Fin n × Option (Dart m)) →
    Forest (Fin n × Option (Dart m)) → Forest (Fin n × Option (Dart m))
  | .vertex v,d,c,s => .node (v,d) c s
  | .join l d r,incoming,c,s => shape l incoming (shape r (some d) .nil c) s

theorem shape_sites (t : Named n m) (incoming : Option (Dart m))
    (c s : Forest (Fin n × Option (Dart m))) :
    (shape t incoming c s).map Prod.fst =
      AutomaticMarkedMST.shape t (c.map Prod.fst) (s.map Prod.fst) := by
  induction t generalizing incoming c s with
  | vertex => rfl
  | join l d r il ir =>
    simp only [shape,AutomaticMarkedMST.shape,il,ir,Forest.map]

/-- The proof model remembers the path back to the nearest strict pivot
ancestor. The path is in reverse order to make each extension constant-size. -/
structure Request (V E : Type*) where
  upper : V
  lower : V
  route : List E

def extend (arm : Option (V × List E)) (incoming : Option E) : Option (V × List E) :=
  match incoming with
  | none => arm
  | some d => arm.map (fun (v,route) => (v,d::route))

def requests (pivot : V → Bool) :
    Forest (V × Option E) → Option (V × List E) → List (Request V E) → List (Request V E)
  | .nil, _, out => out
  | .node (v,incoming) c s, arm, out =>
    let tail := requests pivot s arm out
    let next := extend arm incoming
    if pivot v then
      let withRoute := match next with
        | some (upper,d::rest) => ⟨upper,v,d::rest⟩::tail
        | _ => tail
      requests pivot c (some (v,[])) withRoute
    else requests pivot c next tail

def heaviest [LinearOrder W] (price : E → W) : List E → Option E
  | [] => none
  | d::route => push price (heaviest price route) (some d)

private def choice [LinearOrder W] (price : E → W) (r : Request V E) : Option (Cut V E) :=
  (heaviest price r.route).map (fun d => ⟨r.upper,r.lower,d⟩)

private def summary [LinearOrder W] (price : E → W) (arm : Option (V × List E)) :
    Option (V × Option E) := arm.map (fun (v,route) => (v,heaviest price route))

private theorem summary_extend [LinearOrder W] (price : E → W)
    (arm : Option (V × List E)) (incoming : Option E) :
    summary price (extend arm incoming) =
      (summary price arm).map (fun (v,best) => (v,push price best incoming)) := by
  cases arm with
  | none => cases incoming <;> rfl
  | some row =>
    rcases row with ⟨v,route⟩
    cases incoming <;> rfl

private theorem push_nonempty [LinearOrder W] (price : E → W) (best : Option E) (incoming : E) :
    ∃ d, push price best (some incoming)=some d := by
  cases best with
  | none => exact ⟨incoming,rfl⟩
  | some e =>
    simp only [push]
    split
    · exact ⟨incoming,rfl⟩
    · exact ⟨e,rfl⟩

theorem heaviest_correct [LinearOrder W] (price : E → W) (route : List E) :
    (heaviest price route=none ↔ route=[]) ∧
      ∀ d, heaviest price route=some d → d∈route ∧ ∀ e∈route, price e≤price d := by
  induction route with
  | nil => simp [heaviest]
  | cons d ds ih =>
    refine ⟨?_,?_⟩
    · obtain ⟨e,hit⟩ := push_nonempty price (heaviest price ds) d
      simp [heaviest,hit]
    · intro e best
      change push price (heaviest price ds) (some d)=some e at best
      cases h : heaviest price ds with
      | none =>
        have eq : d=e := Option.some.inj (by simpa only [h,push] using best)
        have empty := ih.1.mp h
        subst e
        simp [empty]
      | some old =>
        obtain ⟨oldMem,oldBounds⟩ := ih.2 old h
        rw [h] at best
        simp only [push] at best
        split at best <;> rename_i comp
        · cases best
          refine ⟨List.mem_cons_self,?_⟩
          intro f found
          rcases List.mem_cons.mp found with rfl | later
          · exact le_rfl
          · exact (oldBounds f later).trans comp.le
        · cases best
          refine ⟨List.mem_cons_of_mem _ oldMem,?_⟩
          intro f found
          rcases List.mem_cons.mp found with rfl | later
          · exact le_of_not_gt comp
          · exact oldBounds f later

private theorem request_emission [LinearOrder W] (price : E → W) (v : V)
    (arm : Option (V × List E)) (tail : List (Request V E)) :
    (match arm with
      | some (upper,d::rest) => (⟨upper,v,d::rest⟩ : Request V E)::tail
      | _ => tail).filterMap (choice price) =
    (match summary price arm with
      | some (upper,some best) => ⟨upper,v,best⟩::tail.filterMap (choice price)
      | _ => tail.filterMap (choice price)) := by
  rcases arm with _ | ⟨upper,route⟩
  · rfl
  · cases route with
    | nil => rfl
    | cons d ds =>
      obtain ⟨e,hit⟩ := push_nonempty price (heaviest price ds) d
      have named : heaviest price (d::ds)=some e := hit
      simp [summary,choice,named]

theorem scan_requests [LinearOrder W] (pivot : V → Bool) (price : E → W)
    (f : Forest (V × Option E)) (arm : Option (V × List E)) (tail : List (Request V E)) :
    scan pivot price f (summary price arm) (tail.filterMap (choice price)) =
      (requests pivot f arm tail).filterMap (choice price) := by
  induction f generalizing arm tail with
  | nil => rfl
  | node a c s ic is =>
    rcases a with ⟨v,incoming⟩
    simp only [scan,requests,is,←summary_extend]
    split <;> rename_i mark
    · exact (congrArg (scan pivot price c (some (v,none)))
        (request_emission price v (extend arm incoming) (requests pivot s arm tail)).symm).trans
          (ic (some (v,[])) _)
    · exact ic (extend arm incoming) _

theorem cut_maximal [LinearOrder W] (pivot : V → Bool) (price : E → W)
    (f : Forest (V × Option E)) (c : Cut V E)
    (cut : c∈scan pivot price f none []) :
    ∃ r ∈ requests pivot f none [], c.upper=r.upper ∧ c.lower=r.lower ∧
      c.edge∈r.route ∧ ∀ d∈r.route, price d≤price c.edge := by
  have found : c∈(requests pivot f none []).filterMap (choice price) := by
    rw [←scan_requests]
    exact cut
  obtain ⟨r,req,eq⟩ := List.mem_filterMap.mp found
  unfold choice at eq
  cases h : heaviest price r.route with
  | none => simp [h] at eq
  | some d =>
    rw [h] at eq
    have cooked : (⟨r.upper,r.lower,d⟩ : Cut V E)=c := Option.some.inj eq
    subst c
    obtain ⟨onRoute,dominates⟩ := (heaviest_correct price r.route).2 d h
    exact ⟨r,req,rfl,rfl,onRoute,dominates⟩

theorem request_has_cut [LinearOrder W] (pivot : V → Bool) (price : E → W)
    (f : Forest (V × Option E)) {r : Request V E}
    (found : r∈requests pivot f none []) (nonempty : r.route≠[]) :
    ∃ c ∈ scan pivot price f none [], c.upper=r.upper ∧ c.lower=r.lower ∧ c.edge∈r.route ∧
      ∀ d∈r.route, price d≤price c.edge := by
  cases priceHit : heaviest price r.route with
  | none => exact (nonempty ((heaviest_correct price r.route).1.mp priceHit)).elim
  | some d =>
    let c : Cut V E := ⟨r.upper,r.lower,d⟩
    refine ⟨c,?_,rfl,rfl,(heaviest_correct price r.route).2 d priceHit⟩
    have selected : choice price r=some c := by simp [choice,priceHit,c]
    have retained : c∈(requests pivot f none []).filterMap (choice price) :=
      List.mem_filterMap.mpr ⟨r,found,selected⟩
    rwa [←scan_requests] at retained

private def postLabels (pivot : V → Bool) : Forest (V × Option E) → List V
  | .nil => []
  | .node (v,_) c s => postLabels pivot c++(if pivot v then [v] else [])++postLabels pivot s

private theorem post_perm (pivot : V → Bool) (f : Forest (V × Option E)) :
    List.Perm (postLabels pivot f) ((PostorderMarks.labels Prod.fst f).filter pivot) := by
  induction f with
  | nil => exact .nil
  | node a c s ic is =>
    rcases a with ⟨v,incoming⟩
    cases marked : pivot v
    · simpa only [postLabels,PostorderMarks.labels,List.filter_cons,List.filter_append,marked,ite_false,
        Bool.false_eq_true,List.append_nil] using ic.append is
    · have perm := ic.append (is.cons v)
      simpa only [postLabels,PostorderMarks.labels,List.filter_cons,List.filter_append,marked,ite_true,
        List.append_assoc,List.singleton_append] using perm.trans List.perm_middle

private theorem lower_sublist [LinearOrder W] (pivot : V → Bool) (price : E → W)
    (f : Forest (V × Option E)) (arm : Option (V × Option E)) (out : List (Cut V E)) :
    List.Sublist ((scan pivot price f arm out).map Cut.lower) (postLabels pivot f ++ out.map Cut.lower) := by
  induction f generalizing arm out with
  | nil => exact List.Sublist.refl _
  | node a c s ic is =>
    rcases a with ⟨v,incoming⟩
    have siblings := is arm out
    simp only [scan,postLabels]
    split
    · have through : List.Sublist ((match arm.map (fun x : V × Option E => (x.1,push price x.2 incoming)) with
          | some (upper,some best) => (⟨upper,v,best⟩ : Cut V E)::scan pivot price s arm out
          | _ => scan pivot price s arm out).map Cut.lower)
        (v::(postLabels pivot s++out.map Cut.lower)) := by
        cases arm with
        | none => exact siblings.cons _
        | some value =>
          rcases value with ⟨u,b⟩
          cases h : push price b incoming with
          | none =>
            simpa only [Option.map_some,h] using siblings.cons v
          | some d =>
            simpa only [Option.map_some,h,List.map_cons] using siblings.cons_cons v
      simp only [List.append_assoc,List.singleton_append]
      exact (ic (some (v,none)) _).trans (through.append_left _)
    · simp only [List.append_nil,List.append_assoc]
      exact (ic _ _).trans (siblings.append_left _)

private theorem preorder_count (t : Named n m) (c s : Forest (Fin n)) (v : Fin n) :
    (PostorderMarks.labels id (AutomaticMarkedMST.shape t c s)).count v =
      (AutomaticMarkedMST.vertices t).count v + (PostorderMarks.labels id c).count v +
        (PostorderMarks.labels id s).count v := by
  induction t generalizing c s with
  | vertex v => simp [AutomaticMarkedMST.shape,PostorderMarks.labels,AutomaticMarkedMST.vertices,List.count_cons]; omega
  | join l d r il ir =>
    simp only [AutomaticMarkedMST.shape,AutomaticMarkedMST.vertices,il,ir,PostorderMarks.labels,
      List.count_nil,List.count_append]
    omega

private theorem named_nodup {g : Graph n m W} {ids : List (Fin m)} {t : Named n m}
    (valid : Good g ids t) : (AutomaticMarkedMST.vertices t).Nodup := by
  have sites (x : Fin n) (t : Named n m) : x∈AutomaticMarkedMST.vertices t ↔ x∈t.sites := by
    induction t <;> simp_all [AutomaticMarkedMST.vertices,Named.sites]
  induction valid with
  | vertex v => simp [AutomaticMarkedMST.vertices]
  | join _ _ d retained left right separate il ir =>
    apply List.pairwise_append.mpr
    refine ⟨il,ir,?_⟩
    intro x xin y yin eq
    subst y
    exact Finset.disjoint_left.mp separate ((sites _ _).mp xin) ((sites _ _).mp yin)

theorem shape_nodup {g : Graph n m W} {ids : List (Fin m)} {t : Named n m} (valid : Good g ids t) :
    (PostorderMarks.labels Prod.fst (shape t none .nil .nil)).Nodup := by
  have reads : PostorderMarks.labels Prod.fst (shape t none .nil .nil) =
      PostorderMarks.labels id (AutomaticMarkedMST.shape t .nil .nil) := by
    have result := congrArg (PostorderMarks.labels id)
      (shape_sites t none .nil .nil)
    simpa only [PostorderMarks.labels_map,Forest.map,Function.id_comp] using result
  rw [reads]
  apply List.nodup_iff_count_le_one.mpr
  intro x
  simpa only [preorder_count,PostorderMarks.labels,List.count_nil,Nat.add_zero] using
    List.nodup_iff_count_le_one.mp (named_nodup valid) x

/-- A physical lower pivot labels at most one emitted cut of any rooted tree. -/
theorem scan_distinct {g : Graph n m W} {ids : List (Fin m)} {t : Named n m} (valid : Good g ids t)
    {P : Type*} [LinearOrder P] (pivot : Fin n → Bool) (price : Dart m → P) :
    ((scan pivot price (shape t none .nil .nil) none []).map Cut.lower).Nodup := by
  let f := shape t none .nil .nil
  have distinct := (shape_nodup valid).filter pivot
  have post := (post_perm pivot f).nodup_iff.mpr distinct
  have ordered := lower_sublist pivot price f none []
  simpa only [List.map_nil,List.append_nil] using ordered.nodup (by simpa using post)

open TruncatedPrim (tail head)

inductive Incoming (g : Graph n m W) (ids : List (Fin m)) :
    Option (Fin n) → Fin n → Option (Dart m) → Prop
  | root (v) : Incoming g ids none v none
  | edge (d) (kept : d.1∈ids) : Incoming g ids (some (tail g d)) (head g d) (some d)

/-- Under this relation every child carries exactly its retained physical
dart, and sibling roots carry darts out of the same parent. -/
inductive Ready (g : Graph n m W) (ids : List (Fin m)) :
    Option (Fin n) → Forest (Fin n × Option (Dart m)) → Prop
  | nil (parent) : Ready g ids parent .nil
  | node {parent v d c s} (incoming : Incoming g ids parent v d)
      (children : Ready g ids (some v) c) (siblings : Ready g ids parent s) :
      Ready g ids parent (.node (v,d) c s)

theorem ready_shape {g : Graph n m W} {ids : List (Fin m)} {t : Named n m}
    (valid : Good g ids t) {parent : Option (Fin n)} {d : Option (Dart m)}
    (entry : Incoming g ids parent t.root d) {c s : Forest (Fin n × Option (Dart m))}
    (children : Ready g ids (some t.root) c) (siblings : Ready g ids parent s) :
    Ready g ids parent (shape t d c s) := by
  induction valid generalizing parent d c s with
  | vertex v => exact .node entry children siblings
  | @join l r vl vr e used left right dis il ir =>
    have incoming : Incoming g ids (some l.root) r.root (some e) :=
      left ▸ right ▸ Incoming.edge e used
    exact il entry (ir incoming (.nil _) children) siblings

/-- A retained trail starts at a pivot and has no strictly intermediate
pivot. It records its darts in reverse order. -/
inductive Trail (g : Graph n m W) (ids : List (Fin m)) (pivot : Fin n → Bool) :
    Fin n → List (Dart m) → Fin n → Prop
  | start {v} (mark : pivot v=true) : Trail g ids pivot v [] v
  | step {u ds d} (prior : Trail g ids pivot u ds (tail g d))
      (interior : ds=[] ∨ pivot (tail g d)=false) (kept : d.1∈ids) :
      Trail g ids pivot u (d::ds) (head g d)

def Started (g : Graph n m W) (ids : List (Fin m)) (pivot : Fin n → Bool)
    (v : Fin n) (arm : Option (Fin n × List (Dart m))) : Prop :=
  ∀ u ds, arm=some (u,ds) → Trail g ids pivot u ds v

def Active (g : Graph n m W) (ids : List (Fin m)) (pivot : Fin n → Bool) :
    Option (Fin n) → Option (Fin n × List (Dart m)) → Prop
  | _,none => True
  | none,some _ => False
  | some v,some (u,ds) => Trail g ids pivot u ds v ∧ (ds=[] ∨ pivot v=false)

private theorem entered {g : Graph n m W} {ids : List (Fin m)} {pivot : Fin n → Bool}
    {parent v inc} (edge : Incoming g ids parent v inc)
    {arm : Option (Fin n × List (Dart m))} (active : Active g ids pivot parent arm) :
    Started g ids pivot v (extend arm inc) := by
  intro u ds found
  cases edge with
  | root v =>
    cases arm with
    | none => simp [extend] at found
    | some a => exact active.elim
  | edge d kept =>
    cases arm with
    | none => simp [extend] at found
    | some arm =>
      rcases arm with ⟨v,route⟩
      have step : Trail g ids pivot v (d::route) (head g d) :=
        .step active.1 active.2 kept
      have same : (v,d::route)=(u,ds) := Option.some.inj found
      obtain ⟨upper,routeEq⟩ := Prod.mk.inj same
      rwa [←upper,←routeEq]

private theorem active_started {g : Graph n m W} {ids : List (Fin m)} {pivot : Fin n → Bool}
    {v : Fin n} (unmarked : pivot v=false)
    {arm : Option (Fin n × List (Dart m))} (started : Started g ids pivot v arm) :
    Active g ids pivot (some v) arm := by
  cases arm with
  | none => trivial
  | some a =>
    rcases a with ⟨u,ds⟩
    exact ⟨started u ds rfl,.inr unmarked⟩

def Certified (g : Graph n m W) (ids : List (Fin m)) (pivot : Fin n → Bool)
    (r : Request (Fin n) (Dart m)) : Prop :=
  pivot r.lower=true ∧ r.route≠[] ∧ Trail g ids pivot r.upper r.route r.lower

theorem requests_certified {g : Graph n m W} {ids : List (Fin m)} {pivot : Fin n → Bool}
    {parent : Option (Fin n)} {f : Forest (Fin n × Option (Dart m))}
    (ready : Ready g ids parent f) {arm : Option (Fin n × List (Dart m))}
    (active : Active g ids pivot parent arm) {out : List (Request (Fin n) (Dart m))}
    (outside : ∀ r∈out, Certified g ids pivot r) :
    ∀ r∈requests pivot f arm out, Certified g ids pivot r := by
  induction ready generalizing arm out with
  | nil p => exact outside
  | @node par v d c s incoming children siblings ic is =>
    have arrivals := entered incoming active
    have sister := is active outside
    simp only [requests]
    split <;> rename_i mark
    · apply ic
      · exact ⟨Trail.start mark,.inl rfl⟩
      · cases h : extend arm d with
        | none => exact sister
        | some record =>
          rcases record with ⟨upper,route⟩
          cases route with
          | nil => exact sister
          | cons edge rest =>
            intro r found
            rcases List.mem_cons.mp found with rfl | kept
            · exact ⟨mark,List.cons_ne_nil _ _,arrivals upper (edge::rest) h⟩
            · exact sister r kept
    · exact ic (active_started (Bool.eq_false_of_not_eq_true mark) arrivals) sister

section Geometry

variable {n m k : Nat} {s : Fin n} {es : OriginalMarks.Original n m}
  {p : OriginalMarks.Prepared es s k} {g : HardeningPipeline.Geometry es p}
  {included : ∀ x, OriginalMarks.selected p x=true → g.stage.hard.get x=true}

abbrev Slot (out : ReferencePivots.Result g included) := HostReference.Vertex out.reference.index

abbrev EdgeId (out : ReferencePivots.Result g included) :=
  Fin (HostReferencePairs.representatives out.reference.edges).length

def shapeOf (out : ReferencePivots.Result g included) :=
  shape out.tree.tree none .nil .nil

def pivotBits (out : ReferencePivots.Result g included) : Slot out → Bool :=
  let bits := MSTTreeBuilder.flagIds n out.selection.pivots
  fun h => bits.get (HostReference.site out.reference.index h)

theorem pivot_at (out : ReferencePivots.Result g included) (h : Slot out) :
    pivotBits out h=true ↔ HostReference.site out.reference.index h∈out.selection.pivots :=
  MSTTreeBuilder.flagged _ _

def price (out : ReferencePivots.Result g included) :
    Dart (HostReferencePairs.representatives out.reference.edges).length → ℝ≥0 :=
  let reduced := HostReferencePairs.reduce out.reference.edges
  fun d => (reduced.get d.1).weight

/-- The actual slot/edge output of the hard-reference corridor pass. -/
def compile (out : ReferencePivots.Result g included) :=
  scan (pivotBits out) (price out) (shapeOf out) none []

theorem compiled_cut (out : ReferencePivots.Result g included) {cut} (found : cut∈compile out) :
    ∃ r ∈ requests (pivotBits out) (shapeOf out) none [],
      cut.upper=r.upper ∧ cut.lower=r.lower ∧ cut.edge∈r.route ∧
      (∀ d∈r.route, price out d≤price out cut.edge) ∧
      Certified (ReferenceMarkedForest.graph (HostReferencePairs.reduce out.reference.edges))
        (ReferenceMarkedForest.unionIds out.first out.connected) (pivotBits out) r := by
  obtain ⟨r,requested,above,below,member,maximal⟩ :=
    cut_maximal (pivotBits out) (price out) (shapeOf out) cut found
  have ready := ready_shape out.tree.valid (Incoming.root _) (.nil _) (.nil _)
  refine ⟨r,requested,above,below,member,maximal,?_⟩
  exact requests_certified (pivot := pivotBits out) ready (arm := none) trivial
    (out := []) (fun _ impossible => (List.not_mem_nil impossible).elim) r requested

/-- Every lower pivot is reached by at most one emitted corridor. -/
theorem compiled_distinct (out : ReferencePivots.Result g included) :
    ((compile out).map Cut.lower).Nodup :=
  scan_distinct out.tree.valid (pivotBits out) (price out)

theorem compiled_request (out : ReferencePivots.Result g included) {r}
    (found : r∈requests (pivotBits out) (shapeOf out) none []) :
    ∃ c ∈ compile out, c.upper=r.upper ∧ c.lower=r.lower ∧ c.edge∈r.route ∧
      (∀ d∈r.route, price out d≤price out c.edge) ∧
      ∀ other∈compile out, other.lower=r.lower → other=c := by
  have ready := ready_shape out.tree.valid (Incoming.root _) (.nil _) (.nil _)
  have certified := requests_certified (pivot := pivotBits out) ready (arm := none) trivial
    (out := []) (fun _ impossible => (List.not_mem_nil impossible).elim) r found
  obtain ⟨c,member,above,below,on,maximal⟩ :=
    request_has_cut (pivotBits out) (price out) (shapeOf out) found certified.2.1
  refine ⟨c,member,above,below,on,maximal,?_⟩
  intro other used lower
  exact List.inj_on_of_nodup_map (compiled_distinct out) used member (lower.trans below.symm)

theorem compiled_count (out : ReferencePivots.Result g included) :
    (compile out).length≤out.selection.pivots.length := by
  let ls := ((compile out).map Cut.lower).map (HostReference.site out.reference.index)
  have unique : ls.Nodup := (compiled_distinct out).map (fun _ _ eq => out.reference.index.unique eq)
  have number : ls.length=(compile out).length := by simp [ls]
  suffices subset : ls.toFinset⊆out.selection.pivots.toFinset by
    have bound := Finset.card_le_card subset
    rw [List.toFinset_card_of_nodup unique,number] at bound
    exact bound.trans (List.toFinset_card_le _)
  intro v found
  obtain ⟨h,hm,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp found)
  obtain ⟨cut,kept,read⟩ := List.mem_map.mp hm
  obtain ⟨r,request,above,below,on,maximal,certified⟩ := compiled_cut out kept
  apply List.mem_toFinset.mpr
  apply (pivot_at out h).mp
  exact (read.symm.trans below).symm ▸ certified.1

def fullId (out : ReferencePivots.Result g included) (i : EdgeId out) : Fin out.reference.rows.length :=
  (HostReferencePairs.representativeIds out.reference.edges).get i

private abbrev RefGraph (out : ReferencePivots.Result g included) :=
  ReferenceMarkedForest.graph (HostReferencePairs.reduce out.reference.edges)

/-- Each selected reduced dart retains a full reference row and its actual
original walk in the correct orientation. -/
theorem dart_walk (out : ReferencePivots.Result g included)
    (d : Dart (HostReferencePairs.representatives out.reference.edges).length) :
    OriginalOutput.OriginalWalk (OriginalRows.graph (HardeningPipeline.edges es))
      (HostReference.site out.reference.index (tail (RefGraph out) d))
      (HostReference.site out.reference.index (head (RefGraph out) d)) (price out d) := by
  let r := out.reference.entries.get (fullId out d.1)
  have row : (HostReferencePairs.reduce out.reference.edges).get d.1=r.edge :=
    (HostReferencePairs.reduced_row _ d.1).trans (out.reference.edge_at _)
  have left : ((RefGraph out).edge d.1).x = r.left :=
    congrArg OriginalOutput.Edge.left row
  have right : ((RefGraph out).edge d.1).y = r.right :=
    congrArg OriginalOutput.Edge.right row
  have weight : price out d=r.price := congrArg OriginalOutput.Edge.weight row
  cases h : d.2
  · simpa only [tail,head,h,Bool.false_eq_true,ite_false,left,right,weight] using r.lifts
  · simpa only [tail,head,h,ite_true,left,right,weight] using r.lifts_back

theorem trail_walk (out : ReferencePivots.Result g included) {u v ds}
    (trail : Trail (RefGraph out) (ReferenceMarkedForest.unionIds out.first out.connected)
      (pivotBits out) u ds v) :
    OriginalOutput.OriginalWalk (OriginalRows.graph (HardeningPipeline.edges es))
      (HostReference.site out.reference.index u) (HostReference.site out.reference.index v)
      ((ds.map (price out)).sum) := by
  induction trail with
  | start => exact .nil
  | @step ds d shallow interior retained ih =>
    simpa only [List.map_cons,List.sum_cons,add_comm] using ih.append (dart_walk out d)

theorem trail_length_bound {price : E → ℝ≥0} {ds : List E} {b : ℝ≥0}
    (bound : ∀ d∈ds,price d≤b) :
    (ds.map price).sum≤ds.length*b := by
  induction ds with
  | nil => simp
  | cons d rest ih =>
    have dBound := bound d List.mem_cons_self
    have restBound := ih (fun e mem => bound e (List.mem_cons_of_mem _ mem))
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_succ,add_mul,one_mul]
    rw [add_comm (↑rest.length*b) b]
    exact add_le_add dBound restBound

/-- A selected corridor cut represents a physical route with every dart
bounded by the price of the emitted maximum. -/
theorem compiled_physical (out : ReferencePivots.Result g included) {cut} (found : cut∈compile out) :
    ∃ r ∈ requests (pivotBits out) (shapeOf out) none [],
      cut.upper=r.upper ∧ cut.lower=r.lower ∧ cut.edge∈r.route ∧
      OriginalOutput.OriginalWalk (OriginalRows.graph (HardeningPipeline.edges es))
        (HostReference.site out.reference.index cut.upper) (HostReference.site out.reference.index cut.lower)
        ((r.route.map (price out)).sum) ∧
      (r.route.map (price out)).sum≤r.route.length*price out cut.edge := by
  obtain ⟨r,requested,above,below,member,maximal,certified⟩ := compiled_cut out found
  refine ⟨r,requested,above,below,member,?_,trail_length_bound maximal⟩
  rw [above,below]
  exact trail_walk out certified.2.2

end Geometry
end UndirectedSSSP.ReferenceCorridors
