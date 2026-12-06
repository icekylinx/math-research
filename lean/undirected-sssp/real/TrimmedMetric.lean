import SupportNames

/-! A compact band subgraph removes projected loops and edges above its
distance horizon. Every finite query within that horizon keeps exactly its
distance. Renumbering incident sites uses no slots for isolated vertices. -/
namespace UndirectedSSSP.TrimmedMetric
open scoped NNReal
open OriginalSSSP (Edges)
open OriginalOutput (OriginalWalk Incident)
variable {n m : Nat}

noncomputable def ids (es : Edges n m) (cap : ℝ≥0) :=
  (List.finRange m).filter fun i => decide ((es.get i).left≠(es.get i).right ∧ (es.get i).weight≤cap)

noncomputable def trimmed (es : Edges n m) (cap : ℝ≥0) := SupportNames.pack es (ids es cap)

theorem drop_loops (es : Edges n m) {cap : ℝ≥0} {s t w} (p : OriginalWalk (OriginalSSSP.Graph es) s t w)
    (within : w≤cap) : ∃ x, OriginalWalk (PhysicalSpanner.mask es (ids es cap).toFinset) s t x ∧ x≤w := by
  induction p with
  | nil => exact ⟨0,.nil,le_rfl⟩
  | @snoc a b cost z i earlier edge _ ih =>
    have old := (le_add_of_nonneg_right (show 0 ≤ z from zero_le)).trans within
    have short := (le_add_of_nonneg_left (show 0 ≤ cost from zero_le)).trans within
    obtain ⟨d,path,low⟩ := ih old
    by_cases loop : a=b
    · subst b
      exact ⟨d,path,low.trans (le_add_of_nonneg_right (show 0 ≤ z from zero_le))⟩
    · obtain ⟨e,found,weight,ends⟩ := edge
      have raw : es.get i=e := Option.some.inj found
      subst e
      have nonloop : (es.get i).left≠(es.get i).right := by
        rcases ends with ⟨l,r⟩ | ⟨l,r⟩
        · simpa [l,r] using loop
        · simpa [l,r] using (Ne.symm loop)
      have kept : i∈ids es cap := List.mem_filter.mpr ⟨FiniteMetric.member_range _,decide_eq_true ⟨nonloop,weight ▸ short⟩⟩
      exact ⟨d+z,.snoc path ⟨_,if_pos (List.mem_toFinset.mpr kept),weight,ends⟩ trivial,add_le_add_left low _⟩

theorem toOriginal (es : Edges n m) {is : List (Fin m)} {s t w}
    (p : OriginalWalk (PhysicalSpanner.mask es is.toFinset) s t w) : OriginalWalk (OriginalSSSP.Graph es) s t w := by
  apply SupportNames.transport _ p
  rintro i a b z ⟨e,h,wgt,ends⟩
  by_cases h' : i∈is
  · exact ⟨i,e,by simpa [PhysicalSpanner.mask,h'] using h,wgt,ends⟩
  · simp [PhysicalSpanner.mask,h'] at h

theorem preserves (es : Edges n m) {cap d : ℝ≥0} {s t : Fin n}
    (label : OriginalSSSP.labels es s t=some d) (within : d≤cap) :
    OriginalSSSP.labels (trimmed es cap) s t=some d := by
  obtain ⟨walk,least⟩ := OriginalSSSP.exact_label label
  obtain ⟨x,trimmedPath,short⟩ := drop_loops es walk within
  obtain ⟨z,found,low⟩ := OriginalSSSP.reachable_label ((SupportNames.packed_walks es _ _ _ _).mpr trimmedPath)
  have raw := toOriginal es ((SupportNames.packed_walks es _ _ _ _).mp (OriginalSSSP.exact_label found).1)
  exact (le_antisymm (low.trans short) (least _ raw)) ▸ found

def sites (es : Edges n m) :=
  ((List.finRange m).flatMap fun i => [(es.get i).left,(es.get i).right]).dedup

theorem used (es : Edges n m) (i : Fin m) : (es.get i).left∈sites es ∧ (es.get i).right∈sites es := by
  constructor
  all_goals
    apply List.mem_dedup.mpr
    exact List.mem_flatMap.mpr ⟨i,FiniteMetric.member_range _,by simp⟩

def number (es : Edges n m) (x : Fin n) (h : x∈sites es) : Fin (sites es).length :=
  ⟨(sites es).idxOf x,List.idxOf_lt_length_iff.mpr h⟩

def inverse (es : Edges n m) (y : Fin (sites es).length) := (sites es).get y

theorem unnumber (es : Edges n m) (x : Fin n) (h : x∈sites es) : inverse es (number es x h)=x := by
  simp [number,inverse]

def compress (es : Edges n m) : Edges (sites es).length m :=
  Vector.ofFn (fun i => ⟨number es _ (used es i).1,number es _ (used es i).2,(es.get i).weight⟩)

private theorem compress_get (es : Edges n m) (i : Fin m) :
    (compress es).get i = ⟨number es _ (used es i).1,number es _ (used es i).2,(es.get i).weight⟩ := by
  change (compress es)[i.val] = _
  simp only [compress,Vector.getElem_ofFn]

theorem lift_incidence (es : Edges n m) {i a b w} (h : Incident (OriginalSSSP.Graph (compress es)) i a w b) :
    Incident (OriginalSSSP.Graph es) i (inverse es a) w (inverse es b) := by
  obtain ⟨e,found,price,ends⟩ := h
  have rr : (compress es).get i=e := Option.some.inj found
  subst e
  have l : inverse es ((compress es).get i).left=(es.get i).left := by simp [compress_get,unnumber]
  have r : inverse es ((compress es).get i).right=(es.get i).right := by simp [compress_get,unnumber]
  refine ⟨es.get i,rfl,by simpa [compress_get] using price,?_⟩
  rcases ends with ⟨l',r'⟩ | ⟨l',r'⟩
  · exact .inl ⟨l.symm.trans (congrArg _ l'),r.symm.trans (congrArg _ r')⟩
  · exact .inr ⟨l.symm.trans (congrArg _ l'),r.symm.trans (congrArg _ r')⟩

theorem lift_walk (es : Edges n m) {a b w} (p : OriginalWalk (OriginalSSSP.Graph (compress es)) a b w) :
    OriginalWalk (OriginalSSSP.Graph es) (inverse es a) (inverse es b) w := by
  induction p with
  | nil => exact .nil
  | snoc _ e _ ih => exact .snoc ih (lift_incidence es e) trivial

theorem down_walk (es : Edges n m) {s t w} (p : OriginalWalk (OriginalSSSP.Graph es) s t w)
    (hs : s∈sites es) : ∀ ht : t∈sites es,
      OriginalWalk (OriginalSSSP.Graph (compress es)) (number es s hs) (number es t ht) w := by
  induction p with
  | nil => intro ht; exact .nil
  | @snoc a b z u i _ edge _ ih =>
    intro hb
    obtain ⟨e,found,cost,ends⟩ := edge
    have eq : es.get i=e := Option.some.inj found
    subst e
    have ha : a∈sites es := by
      rcases ends with ⟨l,_⟩ | ⟨_,r⟩
      · exact l ▸ (used es i).1
      · exact r ▸ (used es i).2
    refine .snoc (ih ha) ⟨(compress es).get i,rfl,by simpa [compress_get] using cost,?_⟩ trivial
    rcases ends with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · left; simp [compress_get]
    · right; simp [compress_get]

theorem compact_label (es : Edges n m) {s t d} (hs : s∈sites es) (ht : t∈sites es)
    (h : OriginalSSSP.labels es s t=some d) :
    OriginalSSSP.labels (compress es) (number es s hs) (number es t ht)=some d := by
  obtain ⟨walk,least⟩ := OriginalSSSP.exact_label h
  obtain ⟨w,found,lo⟩ := OriginalSSSP.reachable_label (down_walk es walk hs ht)
  have back := lift_walk es (OriginalSSSP.exact_label found).1
  simp only [unnumber] at back
  exact (le_antisymm lo (least _ back)) ▸ found

theorem site_count (es : Edges n m) : (sites es).length≤2*m := by
  have cnt (xs : List (Fin m)) : (xs.flatMap (fun i => [(es.get i).left,(es.get i).right])).length=2*xs.length := by
    induction xs with
    | nil => simp
    | cons i xs ih => simp [ih,Nat.mul_add]
  have h := (List.dedup_sublist ((List.finRange m).flatMap fun i => [(es.get i).left,(es.get i).right])).length_le
  simpa [sites,cnt] using h

theorem positive_ends (es : Edges n m) {s t d} (h : OriginalSSSP.labels es s t=some d) (pos : 0<d) :
    s∈sites es ∧ t∈sites es := by
  have diff : s≠t := by
    rintro rfl
    rw [OriginalSSSP.source_label] at h
    exact (ne_of_gt pos) (Option.some.inj h).symm
  have last {x y z} (walk : OriginalWalk (OriginalSSSP.Graph es) x y z) :
      x=y ∨ y∈sites es := by
    cases walk with
    | nil => exact .inl rfl
    | @snoc a y p w i prev h _ =>
      obtain ⟨edge,get,_,ends⟩ := h
      have eq : es.get i=edge := Option.some.inj get
      subst edge
      exact .inr (ends.elim (fun f => f.2 ▸ (used es i).2) (fun f => f.1 ▸ (used es i).1))
  have first {x y z} (walk : OriginalWalk (OriginalSSSP.Graph es) x y z) :
      x=y ∨ x∈sites es := by
    induction walk with
    | nil => exact .inl rfl
    | @snoc a b p w i prev h _ ih =>
      rcases ih with rfl | found
      · obtain ⟨edge,get,_,ends⟩ := h
        have eq : es.get i=edge := Option.some.inj get
        subst edge
        exact .inr (ends.elim (fun f => f.1 ▸ (used es i).1) (fun f => f.2 ▸ (used es i).2))
      · exact .inr found
  have actual := (OriginalSSSP.exact_label h).1
  exact ⟨(first actual).resolve_left diff,(last actual).resolve_left diff⟩

/-- Run the partition estimate on the retained rows and their incident
sites. This is the graph on which a band's construction work is charged. -/
theorem small_query (es : Edges n m) (cap a : ℝ≥0) (top : Nat) (s t : Fin n) {c physical : ℝ≥0}
    (label : OriginalSSSP.labels es s t=some c) (bounded : c≤cap) (positive : 0<a) (lower : a≤c)
    (contract : c≤physical) (lift : physical≤c+a) (cover : c≤BandOracle.step a top) :
    let graph := trimmed es cap
    ∃ (hs : s∈sites graph) (ht : t∈sites graph),
      let packed := compress graph
      let z := BandOracle.estimate packed a top (number graph s hs) (number graph t ht)
      physical≤z ∧ z≤4*(BandOracle.factor packed top:ℝ≥0)*physical := by
  let graph := trimmed es cap
  have trimmedLabel := preserves es label bounded
  obtain ⟨hs,ht⟩ := positive_ends graph trimmedLabel (positive.trans_le lower)
  exact ⟨hs,ht,BandOracle.estimate_spec _ a top _ _ positive (compact_label graph hs ht trimmedLabel) lower contract lift cover⟩

end UndirectedSSSP.TrimmedMetric
