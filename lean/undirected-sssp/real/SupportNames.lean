import PhysicalSpanner

/-! Compact support arrays and the final numerical-name table. Requests retain
their original handles. A shared numerical tag names an attained request
minimum, and its support route descends to original graph edges. -/
namespace UndirectedSSSP.SupportNames
open scoped NNReal
open Finset
open OriginalSSSP (Edges)
open OriginalOutput (Incident OriginalWalk)
variable {n m k : Nat}

def pack (es : Edges n m) (ids : List (Fin m)) : Edges n ids.length :=
  Vector.ofFn (fun i => es.get (ids.get i))

private theorem pack_get (es : Edges n m) (ids : List (Fin m)) (i : Fin ids.length) :
    (pack es ids).get i = es.get (ids.get i) := by
  change (Vector.ofFn (fun j => es.get (ids.get j)))[i.val] = _
  rw [Vector.getElem_ofFn]

theorem packed_edges (es : Edges n m) (ids : List (Fin m)) (x y : Fin n) (w : ℝ≥0) :
    (∃ i, Incident (OriginalSSSP.Graph (pack es ids)) i x w y) ↔
      ∃ i, Incident (PhysicalSpanner.mask es ids.toFinset) i x w y := by
  constructor
  · rintro ⟨i,e,found,wgt,ends⟩
    have h : es.get (ids.get i)=e := by
      simpa only [OriginalSSSP.Graph,pack_get,Option.some.injEq] using found
    exact ⟨ids.get i,e,by rw [PhysicalSpanner.mask,if_pos (List.mem_toFinset.mpr (List.get_mem ids i)),h],wgt,ends⟩
  · rintro ⟨i,e,found,wgt,ends⟩
    by_cases hi : i∈ids
    · obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hi
      refine ⟨j,e,?_,wgt,ends⟩
      simpa only [PhysicalSpanner.mask,OriginalSSSP.Graph,pack_get,
        ite_eq_left (List.mem_toFinset.mpr (List.get_mem ids j))] using found
    · simp [PhysicalSpanner.mask,hi] at found

theorem transport {G : OriginalOutput.Graph (Fin n) ℝ≥0 I}
    {H : OriginalOutput.Graph (Fin n) ℝ≥0 J}
    (lift : ∀ i x y w, Incident G i x w y → ∃ j, Incident H j x w y)
    {s v w} (p : OriginalWalk G s v w) : OriginalWalk H s v w := by
  induction p with
  | nil => exact .nil
  | snoc _ e _ ih => obtain ⟨j,edge⟩ := lift _ _ _ _ e; exact .snoc ih edge trivial

theorem packed_walks (es : Edges n m) (ids : List (Fin m)) (x y : Fin n) (w : ℝ≥0) :
    OriginalWalk (OriginalSSSP.Graph (pack es ids)) x y w ↔
    OriginalWalk (PhysicalSpanner.mask es ids.toFinset) x y w :=
  ⟨transport (fun i u v d h => (packed_edges es ids u v d).mp ⟨i,h⟩),
   transport (fun i u v d h => (packed_edges es ids u v d).mpr ⟨i,h⟩)⟩

theorem extend (es : Edges n m) {a b : Finset (Fin m)} (keep : a⊆b)
    {x y w} (p : OriginalWalk (PhysicalSpanner.mask es a) x y w) :
    OriginalWalk (PhysicalSpanner.mask es b) x y w :=
  transport (fun i _ _ _ h => ⟨i,PhysicalSpanner.kept es keep h⟩) p

noncomputable def estimate (es : Edges n m) (ids : List (Fin m)) (tau a : ℝ≥0)
    (top : Nat) (s v : Fin n) := BandOracle.bandValue (pack es ids) tau a top s v

abbrev Store (m k : Nat) := Vector (Option (Fin m)) k

noncomputable def put (price : Fin m → ℝ≥0) (tag : Fin m → Fin k)
    (v : Store m k) (i : Fin m) : Store m k :=
  let old := v.get (tag i)
  let win := match old with
    | none => i
    | some j => if price i < price j then i else j
  v.set (tag i) (some win)

def Least (price : Fin m → ℝ≥0) (tag : Fin m → Fin k) (seen : List (Fin m))
    (v : Store m k) := ∀ t, (∀ j, v.get t=some j →
    j∈seen ∧ tag j=t ∧ ∀ i∈seen, tag i=t → price j≤price i) ∧
    (v.get t=none → ∀ i∈seen, tag i≠t)

theorem put_least (price : Fin m → ℝ≥0) (tag : Fin m → Fin k) {seen v}
    (h : Least price tag seen v) (i : Fin m) :
    Least price tag (i::seen) (put price tag v i) := by
  intro t
  by_cases eq : tag i=t
  · subst t
    have write (value : Option (Fin m)) : (v.set (tag i) value).get (tag i) = value :=
      Vector.getElem_set_self (tag i).isLt
    cases old : v.get (tag i) with
    | none =>
      simp [put,old,write]
      intro x hx same
      exact False.elim ((h _).2 old x hx same)
    | some j =>
      obtain ⟨mem,same,low⟩ := (h _).1 j old
      by_cases wins : price i<price j
      · simp [put,old,wins,write]
        intro x hx ht
        exact wins.le.trans (low x hx ht)
      · have le : price j≤price i := le_of_not_gt wins
        simp [put,old,wins,write,mem,same,le]
        exact low
  · have different : (tag i).val≠t.val := fun e => eq (Fin.ext e)
    have keep : (put price tag v i).get t=v.get t :=
      Vector.getElem_set_ne (tag i).isLt t.isLt different
    rw [keep]
    obtain ⟨full,empty⟩ := h t
    constructor
    · intro j reg
      obtain ⟨mem,same,low⟩ := full j reg
      refine ⟨List.mem_cons_of_mem _ mem,same,?_⟩
      intro x hx here
      rcases List.mem_cons.mp hx with rfl | seen
      · contradiction
      · exact low _ seen here
    · intro vacant x hx
      rcases List.mem_cons.mp hx with rfl | seen
      · exact eq
      · exact empty vacant x seen

noncomputable def table (price : Fin m → ℝ≥0) (tag : Fin m → Fin k) : Store m k :=
  (List.finRange m).foldl (put price tag) (Vector.replicate k none)

theorem fold_least (price : Fin m → ℝ≥0) (tag : Fin m → Fin k) (xs : List (Fin m))
    {v seen} (h : Least price tag seen v) :
    Least price tag (xs.reverse++seen) (xs.foldl (put price tag) v) := by
  induction xs generalizing v seen with
  | nil => simpa using h
  | cons i xs ih => simpa using ih (put_least price tag h i)

theorem witness (price : Fin m → ℝ≥0) (tag : Fin m → Fin k) (i : Fin m) :
    ∃ j, (table price tag).get (tag i)=some j ∧ tag j=tag i ∧ price j≤price i := by
  have empty : Least price tag [] (Vector.replicate k none) := by simp [Least,Vector.get]
  have cert := fold_least price tag (List.finRange m) empty
  have hit : i∈(List.finRange m).reverse++[] := by simp
  cases h : (table price tag).get (tag i) with
  | none => exact ((cert _).2 h i hit rfl).elim
  | some j => obtain ⟨_,same,low⟩ := (cert _).1 j h; exact ⟨j,rfl,same,low i hit rfl⟩

structure Band where
  bottom : ℝ≥0
  threshold : ℝ≥0
  upper : ℝ≥0

structure Geometry (es : Edges n m) (core : Finset (Fin m)) (B : Band) (top : Nat) (e : Fin m) : Prop where
  positive : 0<B.bottom
  small : B.threshold<B.bottom
  mass : n*B.threshold≤B.bottom
  covered : n*B.upper≤BandOracle.step B.bottom top
  lower : ¬Bottleneck.Path (ThresholdComponents.strictEdge (OriginalSSSP.Graph es) B.bottom)
    (es.get e).left (es.get e).right
  upperPath : Bottleneck.Path (ThresholdComponents.strictEdge (PhysicalSpanner.mask es core) B.upper)
    (es.get e).left (es.get e).right

noncomputable def contracted (es : Edges n m) (ids : List (Fin m)) (B : Band) :=
  let graph := pack es ids
  ThresholdComponents.quotient graph (ThresholdComponents.label graph B.threshold)

noncomputable def degreeFactor (es : Edges n m) (ids : List (Fin m)) (B : Band) (top : Nat) :=
  (BandOracle.factor (contracted es ids B) top : ℝ≥0)

noncomputable def level (es : Edges n m) (ids : List (Fin m)) (B : Band) (top : Nat) (e : Fin m) :
    Fin (top+2) :=
  let q := ThresholdComponents.label (pack es ids) B.threshold
  let agree := BandOracle.shared (contracted es ids B) B.bottom top (q (es.get e).left) (q (es.get e).right)
  ⟨DistanceEstimate.common agree (top+1), Nat.lt_succ_of_le (DistanceEstimate.common_bound _ _)⟩

noncomputable def slot (es : Edges n m) (ids : List (Fin m)) (Bs : Fin k → Band) (top : Nat)
    (b : Fin m → Fin k) (e : Fin m) : Fin (k*(top+2)) :=
  let j := level es ids (Bs (b e)) top e
  ⟨(top+2)*(b e).val+j.val, calc
    _ < (top+2)*((b e).val+1) := by rw [Nat.mul_succ]; exact Nat.add_lt_add_left j.isLt _
    _ ≤ _ := by rw [Nat.mul_comm k]; exact Nat.mul_le_mul_left _ (b e).isLt⟩

theorem slots_equal {es : Edges n m} {ids : List (Fin m)} {Bs : Fin k → Band} {top : Nat}
    {b : Fin m → Fin k} {i j : Fin m} (same : slot es ids Bs top b i=slot es ids Bs top b j) :
    b i=b j ∧ level es ids (Bs (b i)) top i=level es ids (Bs (b j)) top j := by
  let lev (e : Fin m) := level es ids (Bs (b e)) top e
  have code : (top+2)*(b i).val+(lev i).val=(top+2)*(b j).val+(lev j).val := congrArg Fin.val same
  have small (e : Fin m) := (lev e).isLt
  constructor
  · apply Fin.ext
    simpa [Nat.mul_add_div (by omega : 0<top+2),Nat.div_eq_of_lt (small _)] using congrArg (·/(top+2)) code
  · apply Fin.ext
    simpa [Nat.mul_add_mod,Nat.mod_eq_of_lt (small _)] using congrArg (·%(top+2)) code

theorem band_spec (es : Edges n m) (ids : List (Fin m)) {core : Finset (Fin m)} (inc : core⊆ids.toFinset)
    {B : Band} {top : Nat} {i : Fin m} (g : Geometry es core B top i) :
    let e := es.get i
    let z := estimate es ids B.threshold B.bottom top e.left e.right
    ∃ d, OriginalWalk (PhysicalSpanner.mask es ids.toFinset) e.left e.right d ∧ d≤z ∧
      ∀ w, OriginalWalk (PhysicalSpanner.mask es ids.toFinset) e.left e.right w →
        z≤4*degreeFactor es ids B top*w := by
  have lower : ¬Bottleneck.Path (ThresholdComponents.strictEdge (OriginalSSSP.Graph (pack es ids)) B.bottom)
      (es.get i).left (es.get i).right := by
    intro p
    apply g.lower
    apply p.mono
    rintro x y ⟨j,w,edge,low⟩
    obtain ⟨e,raw,h,eq,ends⟩ := (packed_edges es ids x y w).mp ⟨j,edge⟩
    by_cases hh : e∈ids
    · refine ⟨e,w,⟨raw,?_,eq,ends⟩,low⟩
      simpa [PhysicalSpanner.mask,hh] using h
    · simp [PhysicalSpanner.mask,hh] at h
  have upperPath : Bottleneck.Path (ThresholdComponents.strictEdge (OriginalSSSP.Graph (pack es ids)) B.upper)
      (es.get i).left (es.get i).right := by
    apply g.upperPath.mono
    rintro x y ⟨j,w,edge,low⟩
    obtain ⟨h,hb⟩ := (packed_edges es ids x y w).mpr ⟨j,PhysicalSpanner.kept es inc edge⟩
    exact ⟨h,w,hb,low⟩
  obtain ⟨d,label,lo,hi⟩ := BandOracle.original_band (pack es ids) B.threshold B.bottom B.upper top _ _
    g.positive g.small g.mass g.covered lower upperPath
  refine ⟨d,(packed_walks es ids _ _ _).mp (OriginalSSSP.exact_label label).1,lo,?_⟩
  intro w walk
  exact hi.trans (mul_le_mul_of_nonneg_left ((OriginalSSSP.exact_label label).2 _ ((packed_walks es ids _ _ _).mpr walk)) zero_le)

theorem named (es : Edges n m) (ids : List (Fin m)) (Bs : Fin k → Band) (top : Nat)
    (b : Fin m → Fin k) {core : Finset (Fin m)} (inc : core⊆ids.toFinset)
    (geometry : ∀ i, Geometry es core (Bs (b i)) top i) (P : ℝ≥0)
    (routes : ∀ i, ∃ w, OriginalWalk (PhysicalSpanner.mask es ids.toFinset) (es.get i).left (es.get i).right w ∧
      w≤P*(es.get i).weight) (i : Fin m) :
    let address := slot es ids Bs top b
    let prices := table (fun j => (es.get j).weight) address
    ∃ j w, prices.get (address i)=some j ∧ (es.get j).weight≤(es.get i).weight ∧
      OriginalWalk (PhysicalSpanner.mask es ids.toFinset) (es.get i).left (es.get i).right w ∧
      w≤4*degreeFactor es ids (Bs (b i)) top*(P*(es.get j).weight) := by
  obtain ⟨j,saved,together,cheap⟩ := witness (fun j => (es.get j).weight) (slot es ids Bs top b) i
  obtain ⟨bandEq,levelEq⟩ := slots_equal together
  obtain ⟨w,walk,lo,_⟩ := band_spec es ids inc (geometry i)
  obtain ⟨_,_,_,hi⟩ := band_spec es ids inc (geometry j)
  obtain ⟨z,route,cut⟩ := routes j
  let value (x : Fin m) := 2*degreeFactor es ids (Bs (b x)) top*
    BandOracle.step (Bs (b x)).bottom (level es ids (Bs (b x)) top x).val
  have coincide : value j=value i := by
    change 2*degreeFactor es ids (Bs (b j)) top * BandOracle.step (Bs (b j)).bottom _ = _
    rw [show (level es ids (Bs (b j)) top j).val=(level es ids (Bs (b i)) top i).val from congrArg Fin.val levelEq,bandEq]
  have low : w≤value i := lo
  have high : value j≤4*degreeFactor es ids (Bs (b j)) top*z := hi z route
  rw [bandEq] at high
  refine ⟨j,w,saved,cheap,walk,?_⟩
  exact low.trans (coincide ▸ high.trans (mul_le_mul_of_nonneg_left cut zero_le))

end UndirectedSSSP.SupportNames
