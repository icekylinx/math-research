import CalendarIndex

/-! Exact nearest marks with computed integer barriers and port links. A
scale decomposition may supply any h in [b/2,b]. The point-scale choice
h=b also gives an unconditional reference procedure from the original graph. -/
namespace UndirectedSSSP.NearCalendar
open UndirectedSSSP.MarkTree
open UndirectedSSSP.TreeUpper (W)
open UndirectedSSSP.NearGraph
open UndirectedSSSP.CalendarIndex (Row Event)
open UndirectedSSSP.FrameSchedule
open UndirectedSSSP.MultiBox
open UndirectedSSSP.ThresholdCalendar (within)
noncomputable section

abbrev K (k : Nat) : W := 8 * (k : W)
def close (factor a b : W) := a ≤ factor*b ∧ b ≤ factor*a
instance (f a b : W) : Decidable (close f a b) := inferInstanceAs (Decidable (_ ∧ _))

def comparison {g : MarkTree.Tree W} (es : List (E g)) (k : Nat) :=
  components (es.filter (fun e => decide (close (K k) (level g e.x) (level g e.y))))

theorem comparison_join {g : MarkTree.Tree W} {es : List (E g)} {k : Nat} {x y : V g} {w : W}
    (e : Kruskal.edges es x w y) (near : close (K k) (level g x) (level g y)) :
    comparison es k x = comparison es k y := by
  apply components_join (w := w)
  obtain ⟨f,mem,rfl,eq⟩ := e
  refine ⟨f,List.mem_filter.mpr ⟨mem,decide_eq_true ?_⟩,rfl,eq⟩
  rcases eq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact near
  · exact ⟨near.2,near.1⟩

private theorem factor_one {k : Nat} (pos : 0 < k) : (1 : W) ≤ K k := by
  have h : (1 : W) ≤ k := by exact_mod_cast pos
  exact one_le_mul_of_one_le_of_one_le (by norm_num) h

theorem comparison_of_atom {g : MarkTree.Tree W} {es : List (E g)} {k : Nat} (mst : MSTInput g es)
    (hasMark : ∃ q : Site g, mark q) (pos : 0 < k) {x y : V g} (same : atom es x = atom es y) :
    comparison es k x = comparison es k y := by
  have p := (same_component _ x y).mp same
  clear same
  induction p with
  | nil => rfl
  | @cons x y z step _ ih =>
    obtain ⟨w,e⟩ := step
    have eq := (plateau_step mst hasMark e).1
    have bound : level g y ≤ K k * level g y := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (factor_one pos) (show 0 ≤ (level g y) from zero_le)
    exact (comparison_join (light_spec.mp e).1 (by rw [eq]; exact ⟨bound,bound⟩)).trans ih

/-- The quarter-width is represented in local units. All deadlines are
fixed before the actual shortest-path executor receives the rows. -/
def width (h : W) := h/4

theorem time_formula (h s : W) (j : Nat) : timeAt h s j = h+(j:W)*s := by
  have eq : ∀ i, Geometry.multiple s i = (i:W)*s := by
    intro i
    induction i with
    | zero => simp [Geometry.multiple]
    | succ i ih => simp [Geometry.multiple,ih,Nat.cast_add,add_mul,add_comm]
  simp [timeAt,eq]

theorem time_mono (h s : W) {i j : Nat} (ij : i ≤ j) : timeAt h s i ≤ timeAt h s j := by
  rw [time_formula,time_formula]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (by exact_mod_cast ij) zero_le)

def lastIndex (h U : W) (k : Nat) := firstCover h (width h) U (8*k)

theorem count_spec {h b U : W} {k : Nat} (hb : h ≤ b) (bh : b ≤ 2*h)
    (bU : b ≤ U) (Uk : U ≤ k*b) :
    U ≤ timeAt h (width h) (lastIndex h U k) ∧ timeAt h (width h) (lastIndex h U k) ≤ U + width h := by
  apply (firstCover_spec h (width h) U (8*k) (hb.trans (bU.trans (le_add_of_nonneg_right zero_le))) _).2
  rw [time_formula]
  have a := Uk.trans (mul_le_mul_of_nonneg_left bh (show 0 ≤ (k:W) from zero_le))
  calc U ≤ k*(2*h) := a
       _ = (8*k : Nat) * width h := by apply NNReal.coe_injective; simp [width]; ring
       _ ≤ _ := le_add_of_nonneg_left zero_le

private theorem quarter_lt {h w : W} (hw : h ≤ w) (pos : 0 < w) : width h < w := by
  have hw' : (h:ℝ) ≤ w := hw
  have pos' : (0:ℝ) < w := pos
  change (width h : ℝ) < (w:ℝ)
  simp only [width,NNReal.coe_div,NNReal.coe_ofNat]
  linarith only [hw',pos']

private theorem gates {bu bv hu hv U : W} {k : Nat} (pk : 0<k) (hu' : hu ≤ bu) (hv' : bv ≤ 2*hv)
    (Uk : U ≤ k*bu) (gap : K k*bu < bv) : U + width hu < hv := by
  have h0 : (0:ℝ) ≤ bu := bu.property
  have ku : (bu:ℝ) ≤ (k:ℝ)*bu := by
    have k1 : (1:ℝ) ≤ k := by exact_mod_cast pk
    simpa only [one_mul] using mul_le_mul_of_nonneg_right k1 h0
  have H : (hu:ℝ) ≤ bu := hu'
  have V : (bv:ℝ) ≤ 2*(hv:ℝ) := by exact_mod_cast hv'
  have T : (U:ℝ) ≤ (k:ℝ)*bu := by exact_mod_cast Uk
  have G : 8*(k:ℝ)*bu < bv := by
    change (((8 : W)*(k:W)*bu : W):ℝ) < (bv:ℝ) at gap
    simpa using gap
  change ((U + width hu : W) : ℝ) < (hv:ℝ)
  simp only [NNReal.coe_add,width,NNReal.coe_div,NNReal.coe_ofNat]
  linarith only [H,V,T,G,ku,h0]

def row {g : MarkTree.Tree W} (es : List (E g)) (k : Nat) (h : V g → W) (v : V g) (i : Nat) :
    Row (vertices g) (V g) := ⟨comparison es k v, ⟨atom es v,timeAt (h v) (width (h v)) i,true⟩⟩

def count {g : MarkTree.Tree W} (k : Nat) (h : V g → W) (v : V g) := lastIndex (h v) (upper g v) k

def rows {g : MarkTree.Tree W} (es : List (E g)) (k : Nat) (h : V g → W) :=
  (List.finRange (vertices g)).flatMap (fun v => (List.range (count k h v+1)).map (row es k h v))

theorem row_mem {g : MarkTree.Tree W} (es : List (E g)) (k : Nat) (h : V g → W) (v : V g) {i : Nat}
    (hi : i ≤ count k h v) : row es k h v i ∈ rows es k h :=
  List.mem_flatMap.mpr ⟨v,CalendarIndex.fin_complete _,List.mem_map_of_mem (List.mem_range.mpr (by omega))⟩

def barrier {g : MarkTree.Tree W} (es : List (E g)) (k : Nat) (h : V g → W) (v : V g) (i : Nat) : Event (rows es k h) :=
  CalendarIndex.event _ (row es k h v (min i (count k h v))) (row_mem _ _ _ _ (min_le_right _ _))

theorem address_at {g : MarkTree.Tree W} (es : List (E g)) (k : Nat) (h : V g → W) (v : V g)
    (i : Nat) (hi : i ≤ count k h v) : CalendarIndex.address (barrier es k h v i) =
      (comparison es k v,timeAt (h v) (width (h v)) i) := by simp [barrier,min_eq_left hi,Row.key,row]

def grid {g : MarkTree.Tree W} (es : List (E g)) (k : Nat) (h : V g → W) (v : V g) :
    Grid (Event (rows es k h)) W := ⟨h v,width (h v),count k h v,true,barrier es k h v⟩

/-- Build both directed comparisons of each actual undirected input record.
Only the genuine low-to-high direction can emit a port. -/
def link {g : MarkTree.Tree W} (es : List (E g)) (k : Nat) (h : V g → W) (u v : V g) :=
  if K k*level g u < level g v then [(barrier es k h u (count k h u),barrier es k h v 0)] else []

def ports {g : MarkTree.Tree W} (es : List (E g)) (k : Nat) (h : V g → W) :=
  es.flatMap (fun e => link es k h e.x e.y ++ link es k h e.y e.x)

theorem link_for {g : MarkTree.Tree W} {es : List (E g)} {k : Nat} {h : V g → W} {u v : V g} {w : W}
    (edge : Kruskal.edges es u w v) (gap : K k*level g u < level g v) :
    (barrier es k h u (count k h u),barrier es k h v 0) ∈ ports es k h := by
  obtain ⟨e,mem,_,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ := edge
  · exact List.mem_flatMap.mpr ⟨e,mem,List.mem_append_left _ (by simp [link,gap])⟩
  · exact List.mem_flatMap.mpr ⟨e,mem,List.mem_append_right _ (by simp [link,gap])⟩

def frames {g : MarkTree.Tree W} (es : List (E g)) (k : Nat) (h : V g → W) :=
  let raw := rows es k h
  (schedule (CalendarIndex.allEvents raw) (CalendarIndex.chains raw) (ports es k h)).flatMap (CalendarIndex.payload raw)

/-- The actual set of positive input-edge records, after contraction of
zero components, is sufficient for all strict cross-atom comparisons. -/
def Positive {g : MarkTree.Tree W} (es : List (E g)) := ∀ e ∈ es, 0 < e.cost

def Brackets {g : MarkTree.Tree W} (h : V g → W) := ∀ v, h v ≤ level g v ∧ level g v ≤ 2*h v

private theorem birth {g : MarkTree.Tree W} {es : List (E g)} {k : Nat} {h : V g → W}
    {e : Event (rows es k h)} {f : Frame (V g) W} (hf : f ∈ CalendarIndex.payload (rows es k h) e) :
    ∃ z i, i ≤ count k h z ∧ (row es k h z i).key = CalendarIndex.address e ∧
      (row es k h z i).frame = f := by
  obtain ⟨r,rr,key,fr⟩ := (CalendarIndex.payload_spec _ _ _).mp hf
  obtain ⟨z,_,mem⟩ := List.mem_flatMap.mp rr
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp mem
  exact ⟨z,i,Nat.le_of_lt_succ (List.mem_range.mp hi),key,fr⟩

/-- Every geometry premise of the chronological executor follows from the
original graph, its input MST, its marked deletion bound, and actual lower
octave brackets. The frame list in the conclusion is computed in full. -/
theorem chronology {g : MarkTree.Tree W} {es : List (E g)} {k : Nat} (mst : MSTInput g es)
    (hasMark : ∃ q : Site g, mark q) (pk : 0<k) (small : NearestMarks.BranchesSmall g k)
    (positive : Positive es) (h : V g → W) (bracket : Brackets h) :
    let d := reference (adj es) (upper g)
    Chronological (adj es) (atom es) d [] (frames es k h) ∧ ∀ v, Seen (atom es) d (frames es k h) v := by
  let rs := rows es k h
  have finish : ∀ v, upper g v ≤ timeAt (h v) (width (h v)) (count k h v) ∧
      timeAt (h v) (width (h v)) (count k h v) ≤ upper g v+width (h v) := by
    intro v
    exact count_spec (bracket v).1 (bracket v).2 (levels hasMark small v).1 (levels hasMark small v).2
  have paid : ∀ v, within ((grid es k h v).time (grid es k h v).count) true (upper g v) = true := by
    intro v
    exact decide_eq_true (finish v).1
  have portOrder : ∀ (p : Event rs × Event rs), p ∈ ports es k h →
      Geometry.Strict (CalendarIndex.priority p.1).1 (CalendarIndex.priority p.2).1 := by
    have each : ∀ u v (p : Event rs × Event rs), p ∈ link es k h u v →
        Geometry.Strict (CalendarIndex.priority p.1).1 (CalendarIndex.priority p.2).1 := by
      intro u v p mem
      unfold link at mem
      split at mem <;> rename_i hg
      · obtain rfl := List.mem_singleton.mp mem
        change ¬ (CalendarIndex.address (barrier es k h v 0)).2 ≤
          (CalendarIndex.address (barrier es k h u (count k h u))).2
        rw [address_at _ _ _ _ _ (Nat.zero_le _),address_at _ _ _ _ _ (le_refl _)]
        simp only [time_formula,Nat.cast_zero,zero_mul,add_zero]
        apply not_le_of_gt
        simpa only [time_formula] using
          (finish u).2.trans_lt (gates pk (bracket u).1 (bracket v).2 (levels hasMark small u).2 hg)
      · cases mem
    intro p mem
    obtain ⟨edge,_,mem⟩ := List.mem_flatMap.mp mem
    exact (List.mem_append.mp mem).elim (each _ _ _) (each _ _ _)
  apply from_static_tables (CalendarIndex.allEvents rs) CalendarIndex.fin_complete (CalendarIndex.chains rs)
    (ports es k h) CalendarIndex.priority (CalendarIndex.payload rs) (CalendarIndex.local_steps rs)
    (CalendarIndex.equal_time rs) portOrder (grid es k h) (level g) (upper g) (reference_enclosed mst hasMark)
  · intro v; exact (bracket v).1.trans (le_add_of_nonneg_right zero_le)
  · exact paid
  · intro v i hi
    have atID := address_at es k h v i hi
    refine ⟨congrArg Prod.snd atID,(CalendarIndex.payload_spec _ _ _).mpr ?_⟩
    exact ⟨row es k h v i,row_mem _ _ _ _ hi,atID.symm,rfl⟩
  · intro e f hf
    obtain ⟨z,i,_,key,fr⟩ := birth hf
    exact le_of_eq ((congrArg Frame.right fr).symm.trans (congrArg Prod.snd key))
  · intro u v w ed e f hf atV diff
    have original := adj_spec.mp ed
    obtain ⟨z,i,_,key,fr⟩ := birth hf
    have target : (CalendarIndex.address e).1 = comparison es k v :=
      (congrArg Prod.fst key).symm.trans (comparison_of_atom mst hasMark pk ((congrArg Frame.atom fr).trans atV))
    have floor := crossing_floor ed diff
    have wp : 0<w := by
      obtain ⟨edge,me,cost,_⟩ := original
      exact cost ▸ positive edge me
    by_cases same : comparison es k u = comparison es k v
    · refine .nearby (not_le_of_gt (quarter_lt ((bracket u).1.trans ((le_max_left _ _).trans floor)) wp)) ?_
      intro j hj
      apply CalendarIndex.same_chain
      exact (congrArg Prod.fst (address_at _ _ _ u j hj)).trans (same.trans target.symm)
    · by_cases forward : K k*level g u < level g v
      · refine .forward (count k h u) (barrier es k h v 0) (le_refl _) (paid u) (link_for original forward) ?_ ?_ ?_
        · intro j hj
          apply CalendarIndex.local_before
          · exact (congrArg Prod.fst (address_at _ _ _ u j hj)).trans
              (congrArg Prod.fst (address_at _ _ _ u _ (le_refl _))).symm
          · simp only [grid,address_at _ _ _ _ j hj,address_at _ _ _ _ _ (le_refl _)]
            exact time_mono _ _ hj
        · change (CalendarIndex.address (barrier es k h v 0)).2 ≤ level g v
          rw [address_at _ _ _ _ _ (Nat.zero_le _)]
          simpa [time_formula] using (bracket v).1
        · apply CalendarIndex.same_chain
          exact (congrArg Prod.fst (address_at _ _ _ v 0 (Nat.zero_le _))).trans target.symm
      · have reverse : K k*level g v < level g u := by
          apply lt_of_not_ge
          exact fun bounded => same (comparison_join original ⟨bounded,le_of_not_gt forward⟩)
        have factor : (k:W) ≤ K k := by
          simpa only [one_mul] using mul_le_mul_of_nonneg_right (show (1:W) ≤ 8 by norm_num) (show 0 ≤ (k:W) from zero_le)
        exact .reverse (not_le_of_gt (((levels hasMark small v).2.trans
          (mul_le_mul_of_nonneg_right factor zero_le)).trans_lt
            (reverse.trans_le ((le_max_left _ _).trans floor))))

/-- Execute the actual graph scan with the integer schedule constructed
above. The marked path output is over original graph incidences. -/
def solve {g : MarkTree.Tree W} (es : List (E g)) (k : Nat) (h : V g → W) :=
  run (adj es) (atom es) (frames es k h) ⟨List.finRange (vertices g),upper g⟩

theorem solve_correct {g : MarkTree.Tree W} {es : List (E g)} {k : Nat} (mst : MSTInput g es)
    (hasMark : ∃ q : Site g, mark q) (pk : 0<k) (small : NearestMarks.BranchesSmall g k)
    (positive : Positive es) (h : V g → W) (bracket : Brackets h) (x : V g) :
    x ∉ (solve es k h).pending ∧ MarkPath es x ((solve es k h).label x) ∧
      ∀ p, MarkPath es x p → (solve es k h).label x ≤ p := by
  obtain ⟨order,covered⟩ := chronology mst hasMark pk small positive h bracket
  obtain ⟨settled,walk,least⟩ := exact_multi_atom (adj es) (upper g) (atom es) (frames es k h) order covered x
  exact ⟨settled,(seed_iff_marked mst hasMark).mp walk,fun _ p => least ((seed_iff_marked mst hasMark).mpr p)⟩

/-- A standalone schedule using the computed input minimax price as its
local base. It requires no scale, table, membership, or port as input. -/
theorem point_scale_exact {g : MarkTree.Tree W} {es : List (E g)} {k : Nat} (mst : MSTInput g es)
    (hasMark : ∃ q : Site g, mark q) (pk : 0<k) (small : NearestMarks.BranchesSmall g k)
    (positive : Positive es) (x : V g) :
    x ∉ (solve es k (level g)).pending ∧ MarkPath es x ((solve es k (level g)).label x) ∧
      ∀ p, MarkPath es x p → (solve es k (level g)).label x ≤ p := by
  apply solve_correct mst hasMark pk small positive _ _ x
  intro v
  exact ⟨le_rfl,by simpa only [two_mul] using (le_add_of_nonneg_right (show 0 ≤ (level g v) from zero_le) : level g v ≤ level g v+level g v)⟩

end
end UndirectedSSSP.NearCalendar
