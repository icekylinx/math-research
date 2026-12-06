import NativeClippedDiscovery
import NativeSubatomClockSpacing
import NativeSubatomMeetingCuts

/-! Simultaneous strict rank and width cuts of the clipped hierarchy.
Private branch widths need only be monotone along their original tree.
Replaying a two-valued grade on that forest gives the exact classes
of the new header below its exterior level. -/
noncomputable section
namespace UndirectedSSSP.NativeClippedPartitions
open scoped NNReal
open NativeMergeHierarchy (Tree Link Arc)
open NativeSubatomOrdinalBands (record stamp)
open NativeSubatomClockSpacing (Bands)
open NativeScaleRoots (Metric)
open NativeSubatomMeetingCuts (lift)
set_option quotPrecheck false
set_option maxHeartbeats 110000

private def grade {b : Nat} (unit : Fin b→ℝ≥0) (q : ℝ≥0) (cut : Nat) (h : Fin b) :=
  if h.val<cut ∧ unit h<q then 0 else 1

private theorem below {n b : Nat} (unit : Fin b→ℝ≥0) (p : Fin b) (t : Tree n (Fin b) Metric)
    (bands : Bands unit (some p) t) (e : Link n (Fin b) Metric) (used : e∈t.links) :
    unit e.id≤unit p := by
  induction t generalizing p with
  | leaf => contradiction
  | join l f r il ir =>
    have head : unit f.id≤unit p := by
      rcases bands.2.1 p rfl with eq|double
      · exact eq.le
      · rw [two_mul] at double
        exact (le_add_of_nonneg_right zero_le).trans double
    rcases List.mem_cons.mp used with rfl|sub
    · exact head
    · rcases List.mem_append.mp sub with left|right
      · exact (il f.id bands.2.2.1 left).trans head
      · exact (ir f.id bands.2.2.2 right).trans head

private theorem ordered {n b : Nat} (unit : Fin b→ℝ≥0) (q : ℝ≥0) (cut : Nat)
    (parent : Option (Fin b)) (t : Tree n (Fin b) Metric) (bands : Bands unit parent t)
    (sorted : (record unit parent t).Ordered) :
    (lift (grade unit q cut) (record unit parent t)).Ordered := by
  induction t generalizing parent with
  | leaf => trivial
  | join l e r il ir =>
    let p := stamp unit parent e.id
    have agrees : unit p=unit e.id := NativeSubatomOrdinalBands.price_at unit parent e.id
    have child {u : Tree n (Fin b) Metric} (good : Bands unit (some e.id) u) :
        Bands unit (some p) u := by
      cases u with
      | leaf => trivial
      | join a f b =>
        exact ⟨good.1,fun _ eq => Option.some.inj eq ▸ agrees.symm ▸ good.2.1 e.id rfl,good.2.2⟩
    refine ⟨il (some p) (child bands.2.2.1) sorted.1,ir (some p) (child bands.2.2.2) sorted.2.1,?_⟩
    intro h used
    rw [NativeSubatomMeetingCuts.links,NativeSubatomMeetingCuts.links,←List.map_append] at used
    obtain ⟨a,inside,rfl⟩ := List.mem_map.mp used
    have index : a.height≤p := sorted.2.2 a inside
    have local_ {u : Tree n (Fin b) Metric} (good : Bands unit (some e.id) u)
        (mem : a∈(record unit (some p) u).links) : unit a.height≤unit p := by
      obtain ⟨z,hit,_,_,_,same⟩ := NativeSubatomOrdinalBands.link unit (some p) u a mem
      exact same.le.trans ((below unit e.id u good z hit).trans agrees.symm.le)
    have attr : unit a.height≤unit p :=
      (List.mem_append.mp inside).elim (local_ bands.2.2.1) (local_ bands.2.2.2)
    change grade unit q cut a.height≤grade unit q cut p
    by_cases yes : p.val<cut ∧ unit p<q
    · simp [grade,yes,show a.height.val<cut ∧ unit a.height<q from ⟨(show a.height.val≤p.val from index).trans_lt yes.1,attr.trans_lt yes.2⟩]
    · unfold grade
      rw [ite_eq_right yes]
      split <;> decide

private theorem replay {n b : Nat} {I : Type*} (unit : Fin b→ℝ≥0) (q : ℝ≥0) (cut : Nat)
    (ts : List (Tree n I (Fin b))) (joined : ∀t∈ts,t.Joined)
    (order : ∀t∈ts,(lift (grade unit q cut) t).Ordered) (all : (ts.flatMap Tree.leaves).Perm (List.finRange n))
    (x y : Fin n) :
    Bottleneck.Path (Arc (ts.flatMap Tree.links) (fun h => h.val<cut ∧ unit h<q)) x y ↔
      ∃t∈ts,t.Cut (fun h => h.val<cut ∧ unit h<q) x y := by
  let f := grade unit q cut
  let clocks := ts.map (lift f)
  have ids : (clocks.flatMap Tree.leaves).Perm (List.finRange n) := by
    simpa only [clocks,List.flatMap_map,Function.comp_def,NativeSubatomMeetingCuts.leaves] using all
  have good (t) (mem : t∈clocks) : t.Joined ∧ t.Ordered := by
    obtain ⟨a,seen,rfl⟩ := List.mem_map.mp mem
    exact ⟨NativeSubatomMeetingCuts.joined f a (joined a seen),order a seen⟩
  have table : clocks.flatMap Tree.links=(ts.flatMap Tree.links).map (fun z => (⟨z.tail,z.head,z.id,f z.height⟩ : Link n I Nat)) := by
    simp only [clocks,List.flatMap_map,List.map_flatMap,NativeSubatomMeetingCuts.links]
  have mark (h) : f h<1 ↔ h.val<cut ∧ unit h<q := by simp [f,grade]
  have edge {a z} : Arc (ts.flatMap Tree.links) (fun h => h.val<cut ∧ unit h<q) a z ↔ Arc (clocks.flatMap Tree.links) (·<1) a z := by
    rw [table]
    constructor
    · rintro ⟨h,mem,low,ends⟩
      exact ⟨_,List.mem_map.mpr ⟨h,mem,rfl⟩,(mark _).mpr low,ends⟩
    · rintro ⟨u,mem,cost,ends⟩
      obtain ⟨h,listed,rfl⟩ := List.mem_map.mp mem
      exact ⟨h,listed,(mark _).mp cost,ends⟩
  have path : Bottleneck.Path (Arc (ts.flatMap Tree.links) (fun h => h.val<cut ∧ unit h<q)) x y ↔
      Bottleneck.Path (Arc (clocks.flatMap Tree.links) (·<1)) x y :=
    ⟨Bottleneck.Path.mono fun v => edge.mp v,Bottleneck.Path.mono fun v => edge.mpr v⟩
  have same : (fun h => f h<1)=(fun h => h.val<cut ∧ unit h<q) := funext fun h => propext (mark h)
  rw [path,NativeForestLinkCuts.exact clocks (fun t m => (good t m).1) (fun t m => (good t m).2) ids]
  constructor
  · rintro ⟨t,mem,h⟩
    obtain ⟨u,listed,rfl⟩ := List.mem_map.mp mem
    exact ⟨u,listed,same ▸ (NativeSubatomMeetingCuts.cut f u _ x y).mp h⟩
  · rintro ⟨u,listed,h⟩
    exact ⟨lift f u,List.mem_map.mpr ⟨u,listed,rfl⟩,(NativeSubatomMeetingCuts.cut f u _ x y).mpr (same.symm ▸ h)⟩

private theorem cutCongr {n b : Nat} {I : Type*} (t : Tree n I (Fin b)) (P Q : Fin b→Prop)
    (same : ∀e∈t.links,P e.height ↔ Q e.height) (x y : Fin n) : t.Cut P x y ↔ t.Cut Q x y := by
  induction t with
  | leaf => rfl
  | join l e r il ir =>
    simp only [Tree.Cut,
      il (fun a h => same a (List.mem_cons_of_mem _ (List.mem_append_left _ h))),
      ir (fun a h => same a (List.mem_cons_of_mem _ (List.mem_append_right _ h))),
      same e List.mem_cons_self]

/-- For a specified leaf, its clipped class is a genuine original ordinal
class. The ordinal can depend on the leaf and on its containing tree. -/
theorem threshold {n b : Nat} {I : Type*} (unit : Fin b→ℝ≥0) (q : ℝ≥0) (t : Tree n I (Fin b))
    (ordered : t.Ordered) (clean : t.leaves.Nodup) (k : Nat) (x : Fin n) (atX : x∈t.leaves) :
    ∃c≤k,∀y,t.Cut (fun h => h.val<k ∧ unit h<q) x y ↔ t.Cut (fun h => h.val<c) x y := by
  induction t generalizing k with
  | leaf => exact ⟨k,le_rfl,fun _ => Iff.rfl⟩
  | join l e r il ir =>
    let P (h : Fin b) := h.val<k ∧ unit h<q
    by_cases permit : P e.height
    · refine ⟨k,le_rfl,fun y => ⟨fun h => ?_,fun h => ?_⟩⟩
      · exact .inr (.inr ⟨permit.1,atX,(Tree.cut_inside _ _ h).2⟩)
      · exact .inr (.inr ⟨permit,atX,(Tree.cut_inside _ _ h).2⟩)
    · let smaller := min k e.height.val
      have trim (a : Link n I (Fin b)) (belongs : a∈l.links++r.links) :
          P a.height ↔ a.height.val<smaller ∧ unit a.height<q := by
        refine ⟨fun h => ⟨lt_min h.1 ?_,h.2⟩,fun h => ⟨h.1.trans_le (min_le_left ..),h.2⟩⟩
        have lo := ordered.2.2 a belongs
        exact lt_of_le_of_ne lo (fun eq => permit (show P e.height from (Fin.ext eq) ▸ h))
      obtain ⟨lc,rc,apart⟩ := List.nodup_append.mp clean
      have split (Q : Fin b→Prop) (absent : ¬Q e.height) (y : Fin n) :
          (l.join e r).Cut Q x y ↔ l.Cut Q x y ∨ r.Cut Q x y := by simp only [Tree.Cut,absent,false_and,or_false]
      rcases List.mem_append.mp atX with left|right
      · have outside : x∉r.leaves := fun yr => apart _ left _ yr rfl
        have onlyL (Q : Fin b→Prop) (absent : ¬Q e.height) (y : Fin n) : (l.join e r).Cut Q x y ↔ l.Cut Q x y :=
          (split Q absent y).trans ⟨fun h => h.resolve_right (fun a => outside (Tree.cut_inside _ _ a).1),Or.inl⟩
        obtain ⟨c,le,represented⟩ := il ordered.1 lc smaller left
        refine ⟨c,le.trans (min_le_left ..),fun y => (onlyL P permit y).trans ?_⟩
        exact (cutCongr l P _ (fun a h => trim a (List.mem_append_left _ h)) x y).trans
          ((represented y).trans (onlyL _ (Nat.not_lt_of_ge (le.trans (min_le_right ..))) y).symm)
      · have outside : x∉l.leaves := fun yl => apart _ yl _ right rfl
        have onlyR (Q : Fin b→Prop) (absent : ¬Q e.height) (y : Fin n) : (l.join e r).Cut Q x y ↔ r.Cut Q x y :=
          (split Q absent y).trans ⟨fun h => h.resolve_left (fun a => outside (Tree.cut_inside _ _ a).1),Or.inr⟩
        obtain ⟨c,le,represented⟩ := ir ordered.2.1 rc smaller right
        refine ⟨c,le.trans (min_le_left ..),fun y => (onlyR P permit y).trans ?_⟩
        exact (cutCongr r P _ (fun a h => trim a (List.mem_append_right _ h)) x y).trans
          ((represented y).trans (onlyR _ (Nat.not_lt_of_ge (le.trans (min_le_right ..))) y).symm)

private theorem matching {n b : Nat} {I : Type*} (unit : Fin b→ℝ≥0) (q : ℝ≥0)
    (i : Fin b) (small : unit i<q) (t : Tree n I (Fin b)) (x y : Fin n)
    (separate : ¬ t.Cut (fun h => h.val<i.val) x y)
    (same : t.Cut (fun h => h.val<i.val+1) x y) :
    t.Cut (fun h => h.val<i.val+1 ∧ unit h<q) x y := by
  induction t with
  | leaf => exact (separate same).elim
  | join l e r il ir =>
    rcases same with a|a|⟨yes,hx,hy⟩
    · exact .inl (il (fun p => separate (.inl p)) a)
    · exact .inr (.inl (ir (fun p => separate (.inr (.inl p))) a))
    · have big : ¬e.height.val<i.val := fun low => separate (.inr (.inr ⟨low,hx,hy⟩))
      have eq : e.height=i := Fin.ext (by omega)
      exact .inr (.inr ⟨⟨yes,eq.symm ▸ small⟩,hx,hy⟩)

private theorem observed {n b : Nat} {I : Type*} (rows : List (Link n I (Fin b))) (x y : Fin n) (distinct : x≠y)
    (h : Nat) (found : NativeIntegerRouting.locate rows x y=some h) : ∃e∈rows,e.height.val=h := by
  by_contra! never
  have reach := (NativeIntegerRouting.found rows (·<h+1) (fun a r => a.trans_lt r) x y distinct h found).mpr (Nat.lt_succ_self h)
  have no := (NativeIntegerRouting.found rows (·<h) (fun a r => a.trans_lt r) x y distinct h found).not.mpr (Nat.lt_irrefl _)
  apply no
  rw [NativeIntegerRouting.state,NativeIntegerMerge.exact _ _ NativeIntegerRouting.ascending _ (fun a r => a.trans_lt r)] at reach ⊢
  apply Bottleneck.Path.mono ?_ reach
  rintro u v ⟨e,mem,paid,ends⟩
  rw [NativeBucketQueries.levels_read] at paid
  exact ⟨e,mem,NativeBucketQueries.levels_read e.height ▸ lt_of_le_of_ne (Nat.le_of_lt_succ paid) (never e mem),ends⟩

private theorem boundaryAt {n b : Nat} {I : Type*} (rows : List (Link n I (Fin b))) (x y : Fin n)
    (i : Fin b) (found : NativeIntegerRouting.locate rows x y=some i.val) :
    NativeSparseComplete.boundary rows x y=i.castSucc := by
  apply Fin.ext
  simp [NativeSparseComplete.boundary,found,NativeIntegerRouting.boundary]

variable {n m : Nat} (es : OriginalSSSP.Edges n m) (q : ℝ≥0) (conn : TruncatedPrim.Connected (OriginalLocal.tagged es))
  (s : Fin n) (j C : Nat) (pos : 0<C)
local notation "unit" => NativeSubatomClockRouting.unit es conn s j C pos
local notation "low" => NativeSubatomClockRouting.rows es conn s j C pos
local notation "top" => NativeOrdinarySpanningHeader.top es q conn s j
local notation "src" => NativeOrdinarySpanningHeader.source es q conn s j C pos
local notation "ts" => NativeSubatomClockRouting.forest es conn s j C pos
local notation "b" => (NativeSubatomEventOrder.schedule es conn s j).length

theorem classes (k : Nat) (bound : k≤b) (x y) :
    NativeMergeHierarchy.Class (NativeIntegerRouting.state src) (·<k) x y ↔
      ∃t∈ts,t.Cut (fun h => h.val<k ∧ unit h<q) x y := by
  apply (NativeClippedDiscovery.lowerClasses unit q low top k bound x y).trans
  apply replay unit q k ts (NativeSubatomClockRouting.joined es conn s j C pos) _ (NativeSubatomClockRouting.partition es conn s j C pos)
  intro t mem
  have ordinal := NativeSubatomClockRouting.ordered es conn s j C pos t mem
  obtain ⟨u,occurs,rfl⟩ := List.mem_map.mp mem
  exact ordered unit q k none u (NativeSubatomClockSpacing.spaced es conn s j C pos u occurs) ordinal

private theorem mapped {n : Nat} {I W : Type} (f : W→Nat) {t : Tree n I W} {x y} {a}
    (d : NativeScaleDivergence.Diverges x y t a) :
    NativeScaleDivergence.Diverges x y (lift f t) ⟨a.tail,a.head,a.id,f a.height⟩ := by
  induction d with
  | left _ ih => exact .left ih
  | right _ ih => exact .right ih
  | across l r => exact .across ((NativeSubatomMeetingCuts.leaves f _).symm ▸ l) ((NativeSubatomMeetingCuts.leaves f _).symm ▸ r)
  | back r l => exact .back ((NativeSubatomMeetingCuts.leaves f _).symm ▸ r) ((NativeSubatomMeetingCuts.leaves f _).symm ▸ l)

private theorem common {A B : Type} (tape : List A) (names : A→List B) (clean : (tape.flatMap names).Nodup)
    {a z : A} (left : a∈tape) (right : z∈tape) {x : B} (hx : x∈names a) (hz : x∈names z) : a=z := by
  obtain ⟨i,hi⟩ := List.mem_iff_get.mp left
  obtain ⟨j,hj⟩ := List.mem_iff_get.mp right
  have apart := (List.nodup_flatMap.mp clean).2
  rcases lt_trichotomy i j with less|eq|more
  · have pair := apart.rel_get_of_lt less
    rw [hi,hj] at pair
    exact (List.disjoint_left.mp pair hx hz).elim
  · exact hi.symm.trans (eq ▸ hj)
  · have pair := apart.rel_get_of_lt more
    rw [hi,hj] at pair
    exact (List.disjoint_left.mp pair hz hx).elim

/-- A real strict cap and a finite ordinal bound are both tested at the
unique old divergence, including when the two endpoint leaves live far
from the original incident edge. -/
theorem atDivergence (k : Nat) (bound : k≤b) {t} (listed : t∈ts) {x y a}
    (d : NativeScaleDivergence.Diverges x y t a) :
    NativeMergeHierarchy.Class (NativeIntegerRouting.state src) (·<k) x y ↔ a.height.val<k ∧ unit a.height<q := by
  let f := grade unit q k
  have full := NativeSubatomClockRouting.partition es conn s j C pos
  have clean := full.nodup_iff.mpr (List.nodup_finRange _)
  have ord : (lift f t).Ordered := by
    have order := NativeSubatomClockRouting.ordered es conn s j C pos t listed
    obtain ⟨u,mem,rfl⟩ := List.mem_map.mp listed
    exact ordered unit q k none u (NativeSubatomClockSpacing.spaced es conn s j C pos u mem) order
  have good : (lift f t).leaves.Nodup := (NativeSubatomMeetingCuts.leaves f _).symm ▸ (List.nodup_flatMap.mp clean).1 t listed
  rw [classes es q conn s j C pos k bound]
  constructor
  · rintro ⟨u,mem,c⟩
    obtain rfl := common ts Tree.leaves clean listed mem (NativeSubatomMeetingCuts.ends d).1 (Tree.cut_inside _ _ c).1
    have converted : (lift f t).Cut (·<1) x y := by
      rw [NativeSubatomMeetingCuts.cut]
      simpa [f,grade] using c
    have read := (NativeSubatomMeetingCuts.divergence (mapped f d) ord good (·<1) (fun a p => a.trans_lt p)).mp converted
    change f a.height<1 at read
    simpa [f,grade] using read
  · intro allowed
    exact ⟨t,listed,d.cut _ allowed⟩

/-- Each child of a clipped finite bucket or of its cap is the
same set of sites as one strict class in the old integer directory. -/
theorem original (k : Nat) (bound : k≤b) (x) :
    ∃c≤k,∀y,NativeMergeHierarchy.Class (NativeIntegerRouting.state src) (·<k) x y ↔
      NativeMergeHierarchy.Class (NativeIntegerRouting.state low) (·<c) x y := by
  have full := NativeSubatomClockRouting.partition es conn s j C pos
  have clean := full.nodup_iff.mpr (List.nodup_finRange _)
  obtain ⟨t,used,inside⟩ := List.mem_flatMap.mp (full.mem_iff.mpr (List.mem_finRange x))
  obtain ⟨c,small,same⟩ := threshold unit q t (NativeSubatomClockRouting.ordered es conn s j C pos t used)
    ((List.nodup_flatMap.mp clean).1 t used) k x inside
  have one {u} (h : u∈ts) (mem : x∈u.leaves) : t=u := by
    obtain ⟨i,hi⟩ := List.mem_iff_get.mp used
    obtain ⟨a,ha⟩ := List.mem_iff_get.mp h
    have disjoint := (List.nodup_flatMap.mp clean).2
    rcases lt_trichotomy i a with left|eq|right
    · have denied := disjoint.rel_get_of_lt left
      rw [hi,ha] at denied
      exact (List.disjoint_left.mp denied inside mem).elim
    · exact hi.symm.trans (eq ▸ ha)
    · have denied := disjoint.rel_get_of_lt right
      rw [hi,ha] at denied
      exact (List.disjoint_left.mp denied mem inside).elim
  refine ⟨c,small,fun y => ?_⟩
  rw [classes es q conn s j C pos k bound,NativeSubatomClockRouting.rows,NativeSubatomMeetingCuts.replay ts
    (NativeSubatomClockRouting.joined es conn s j C pos) (NativeSubatomClockRouting.ordered es conn s j C pos) full]
  constructor
  · rintro ⟨u,occurs,h⟩
    obtain rfl := one occurs (Tree.cut_inside _ _ h).1
    exact ⟨_,used,(same y).mp h⟩
  · rintro ⟨u,occurs,h⟩
    obtain rfl := one occurs (Tree.cut_inside _ _ h).1
    exact ⟨_,used,(same y).mpr h⟩

theorem belowCap (x y) (distinct : x≠y) (i : Fin b) (old : NativeIntegerRouting.locate low x y=some i.val)
    (fits : unit i<q) : NativeIntegerRouting.locate src x y=some i.val := by
  let joined := NativeSubatomClockRouting.joined es conn s j C pos
  let ordered := NativeSubatomClockRouting.ordered es conn s j C pos
  let full := NativeSubatomClockRouting.partition es conn s j C pos
  have one := (NativeIntegerRouting.found low (·<i.val+1) (fun a r => a.trans_lt r) x y distinct _ old).mpr (Nat.lt_succ_self _)
  have notOld := (NativeIntegerRouting.found low (·<i.val) (fun a r => a.trans_lt r) x y distinct _ old).not.mpr (Nat.lt_irrefl _)
  obtain ⟨t,member,together⟩ := (NativeSubatomMeetingCuts.replay ts joined ordered full (i.val+1) x y).mp one
  have local_ : ¬t.Cut (fun h => h.val<i.val) x y := fun h => notOld ((NativeSubatomMeetingCuts.replay ts joined ordered full i.val x y).mpr ⟨t,member,h⟩)
  have new := (classes es q conn s j C pos (i.val+1) i.isLt x y).mpr ⟨t,member,matching unit q i fits t x y local_ together⟩
  obtain ⟨k,found,hk⟩ := (NativeIntegerRouting.spec src (·<i.val+1) (fun a r => a.trans_lt r) x y distinct).mp new
  have above : ¬k<i.val := by
    intro h
    have low_ := (NativeIntegerRouting.found src (·<i.val) (fun a r => a.trans_lt r) x y distinct k found).mpr h
    obtain ⟨t,used,xy⟩ := (classes es q conn s j C pos i.val i.isLt.le x y).mp low_
    apply notOld
    apply (NativeSubatomMeetingCuts.replay ts joined ordered full i.val x y).mpr
    refine ⟨t,used,?_⟩
    have mono {z : Tree _ (NativeSubatomPhysicalForest.Slot es conn s j) (Fin b)} (h : z.Cut (fun h : Fin b => h.val<i.val ∧ unit h<q) x y) : z.Cut (fun h => h.val<i.val) x y := by
      induction z with
      | leaf => exact h
      | join l e r il ir => exact h.elim (fun a => .inl (il a)) (fun next => next.elim (fun a => .inr (.inl (ir a))) (fun a => .inr (.inr ⟨a.1.1,a.2⟩)))
    exact mono xy
  exact (show k=i.val by omega) ▸ found

theorem prices (qp : 0<q) (span : NativeOrdinarySpanningHeader.Spans es q) (x y) (distinct : x≠y) :
    NativeClippedDiscovery.height es q conn s j C pos (NativeSparseComplete.boundary src x y)≤
      NativeSubatomClockRouting.price es conn s j C pos (NativeSparseComplete.boundary low x y) := by
  cases h : NativeIntegerRouting.locate low x y with
  | none =>
    have last : NativeSparseComplete.boundary low x y=Fin.last b := by simp [NativeSparseComplete.boundary,h]
    rw [last,NativeSubatomClockRouting.external]
    exact le_top
  | some k =>
    let i : Fin b := ⟨k,NativeIntegerRouting.bounded low x y distinct k h⟩
    rw [boundaryAt low x y i h,NativeSubatomClockRouting.finite]
    by_cases fits : unit i<q
    · have same := belowCap es q conn s j C pos x y distinct i h fits
      rw [boundaryAt src x y i.castSucc same]
      simp [NativeClippedDiscovery.height,NativeOrdinaryHeaderSource.width]
    · have reach := NativeOrdinaryHeaderSource.connected unit q low top (NativeOrdinarySpanningHeader.connected es q conn s j qp span) x y
      obtain ⟨j',found,_⟩ := (NativeIntegerRouting.spec src (fun _ => True) (fun _ p => p) x y distinct).mp reach
      obtain ⟨e,used,atE⟩ := observed src x y distinct j' found
      have fixed : NativeIntegerRouting.locate src x y=some e.height.val := atE.symm ▸ found
      rw [boundaryAt src x y e.height fixed,NativeClippedDiscovery.height,Fin.lastCases_castSucc]
      exact WithTop.coe_le_coe.mpr ((NativeOrdinarySpanningHeader.physical es q conn s j C pos qp e used).2.2.1.trans (le_of_not_gt fits))

end UndirectedSSSP.NativeClippedPartitions
