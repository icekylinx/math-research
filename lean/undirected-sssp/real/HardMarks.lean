import GroupingTags

/-! Hardening seeds and near-component closure. Both passes update tables
indexed by the original vertices. The component table is shared by all marks
in the same old near-component. -/

namespace UndirectedSSSP.HardMarks

open scoped NNReal

variable {n m : Nat}

def mark (xs : List (Fin n)) (bits : Vector Bool n) : Vector Bool n :=
  xs.foldl (fun a x => a.set x.val true x.isLt) bits

theorem mark_get (xs : List (Fin n)) (bits : Vector Bool n) (x : Fin n) :
    (mark xs bits).get x = true ↔ x ∈ xs ∨ bits.get x = true := by
  induction xs generalizing bits with
  | nil => simp [mark]
  | cons y ys ih =>
    unfold mark
    rw [List.foldl_cons]
    change (mark ys (bits.set y.val true y.isLt)).get x = true ↔ _
    rw [ih,List.mem_cons]
    by_cases h : x = y
    · subst y
      have slot : (bits.set x.val true x.isLt).get x = true :=
        Vector.getElem_set_self x.isLt
      simp [slot]
    · have diff : y.val ≠ x.val := fun e => h (Fin.ext e.symm)
      have slot : (bits.set y.val true y.isLt).get x = bits.get x :=
        Vector.getElem_set_ne y.isLt x.isLt diff
      simp [h,slot]

/-- Put one bit at each representative that receives an active seed. -/
def activeComponents (labels : Vector (Fin n) n) (seeds : Vector Bool n) : Vector Bool n :=
  let origins := (List.finRange n).filter fun x => seeds.get x
  mark (origins.map labels.get) (Vector.replicate n false)

theorem activeComponents_get (labels : Vector (Fin n) n) (seeds : Vector Bool n) (j : Fin n) :
    (activeComponents labels seeds).get j = true ↔
      ∃ v, seeds.get v = true ∧ labels.get v = j := by
  rw [activeComponents,mark_get]
  have unset : (Vector.replicate n false).get j = false := Vector.getElem_replicate j.isLt
  simp only [unset,Bool.false_eq_true,or_false,List.mem_map,List.mem_filter,List.mem_finRange,true_and]

def close (labels : Vector (Fin n) n) (seeds : Vector Bool n) : Vector Bool n :=
  let picked := activeComponents labels seeds
  Vector.ofFn fun x => picked.get (labels.get x)

theorem close_get (labels : Vector (Fin n) n) (seeds : Vector Bool n) (v : Fin n) :
    (close labels seeds).get v = true ↔
      ∃ z, labels.get v = labels.get z ∧ seeds.get z = true := by
  have eq : (close labels seeds).get v = (activeComponents labels seeds).get (labels.get v) :=
    Vector.getElem_ofFn v.isLt
  rw [eq, activeComponents_get]
  exact exists_congr (fun _ => and_comm.trans (and_congr_left (fun _ => eq_comm)))

/-- Each guard remembers its real endpoints and purchased witness. -/
structure Guard (n : Nat) where
  low : Fin n
  high : Fin n
  pivot : Fin n

abbrev Tag (n : Nat) := Nat × Option (Fin n)

private def guardAt {D : Type*} [LinearOrder D] (prices : Fin n → D)
    (tags : Vector (Option (Tag n)) n) (x y : Fin n) : Option (Guard n) :=
  if NativeGrouping.before prices x y then
    match tags.get x, tags.get y with
    | some lower, some upper =>
      if lower = upper then none else lower.2.map fun p => ⟨x,y,p⟩
    | _, _ => none
  else none

private theorem guardAt_eq {D : Type*} [LinearOrder D] (prices : Fin n → D)
    (tags : Vector (Option (Tag n)) n) (x y : Fin n) (g : Guard n) :
    guardAt prices tags x y = some g ↔
    x = g.low ∧ y = g.high ∧ NativeGrouping.before prices x y = true ∧
      ∃ bx by', tags.get x = some (bx,some g.pivot) ∧ tags.get y = some by' ∧
        (bx,some g.pivot) ≠ by' := by
  cases g with
  | mk a b p =>
    by_cases cmp : NativeGrouping.before prices x y = true
    · cases hx : tags.get x with
      | none => simp [guardAt,cmp,hx]
      | some low =>
        cases hy : tags.get y with
        | none => simp [guardAt,cmp,hx,hy]
        | some high =>
          obtain ⟨i,closer⟩ := low
          cases closer with
          | none => simp [guardAt,cmp,hx,hy]
          | some q =>
            by_cases eq : (i,some q) = high
            · simp [guardAt,cmp,hx,hy,eq]
              intro _ _ _ hj
              exact hj.symm
            · simp [guardAt,cmp,hx,hy,eq,Guard.mk.injEq]
              intro _ _ qp
              exact qp ▸ eq
    · simp [guardAt,cmp]

/-- Use a single bounded scan of the original darts, with the candidate
decision and both final bag tags read directly by ID. -/
def guards {D : Type*} [LinearOrder D] (es : OriginalRows.Input n m D)
    (prices : Fin n → D) (keep : Vector Bool m) (tags : Vector (Option (Tag n)) n) :
    List (Guard n) :=
  let graph := OriginalRows.numbered es
  (OriginalRows.darts m).filterMap fun dart =>
    if keep.get dart.1 then guardAt prices tags (TruncatedPrim.tail graph dart)
      (TruncatedPrim.head graph dart) else none

theorem guard_mem {D : Type*} [LinearOrder D] (es : OriginalRows.Input n m D)
    (prices : Fin n → D) (keep : Vector Bool m) (tags : Vector (Option (Tag n)) n) (g : Guard n) :
    g ∈ guards es prices keep tags ↔
      g.high ∈ NativeGrouping.selectedNeighbors es keep g.low ∧
      NativeGrouping.before prices g.low g.high = true ∧
      ∃ bx by', tags.get g.low = some (bx,some g.pivot) ∧
        tags.get g.high = some by' ∧ (bx,some g.pivot) ≠ by' := by
  have dartPresent (i : Fin m) (b : Bool) : (i,b) ∈ OriginalRows.darts m :=
    List.mem_flatMap.mpr ⟨i,List.mem_finRange i,by cases b <;> simp⟩
  rw [guards,List.mem_filterMap,NativeGrouping.selectedNeighbors_iff]
  constructor
  · rintro ⟨⟨id,b⟩,_,hit⟩
    dsimp only at hit
    split at hit
    · rename_i good
      obtain ⟨l,r,cmp,tagsOk⟩ := (guardAt_eq prices tags _ _ g).mp hit
      rw [l,r] at cmp tagsOk
      refine ⟨⟨id,⟨es.get id,rfl,rfl,?_⟩,good⟩,cmp,tagsOk⟩
      cases b
      · exact .inl ⟨l,r⟩
      · exact .inr ⟨r,l⟩
    · contradiction
  · rintro ⟨⟨id,⟨e,he,_,ends⟩,good⟩,cmp,tagsOk⟩
    cases Option.some.inj he
    rcases ends with ⟨l,r⟩ | ⟨l,r⟩
    · refine ⟨(id,false),dartPresent id false,?_⟩
      change (if keep.get id then guardAt prices tags (es.get id).left (es.get id).right else none) = _
      rw [ite_eq_left good]
      apply (guardAt_eq prices tags _ _ g).mpr
      simp only [l,r,true_and]
      exact ⟨cmp,tagsOk⟩
    · refine ⟨(id,true),dartPresent id true,?_⟩
      change (if keep.get id then guardAt prices tags (es.get id).right (es.get id).left else none) = _
      rw [ite_eq_left good]
      apply (guardAt_eq prices tags _ _ g).mpr
      simp only [l,r,true_and]
      exact ⟨cmp,tagsOk⟩

def compatible {D : Type*} [LinearOrder D] (scale : D → D) (prices : Fin n → D)
    (p v : Fin n) : Bool :=
  decide (prices p ≤ scale (prices v)) && decide (prices v ≤ scale (prices p))

def additional {D : Type*} [LinearOrder D] (scale : D → D) (prices : Fin n → D)
    (guards : List (Guard n)) : List (Fin n) :=
  guards.flatMap fun g => [g.low,g.high].filter (compatible scale prices g.pivot)

theorem additional_mem {D : Type*} [LinearOrder D] (scale : D → D) (prices : Fin n → D)
    (guards : List (Guard n)) (v : Fin n) :
    v ∈ additional scale prices guards ↔
      ∃ g ∈ guards, (v = g.low ∨ v = g.high) ∧
        (prices g.pivot ≤ scale (prices v) ∧ prices v ≤ scale (prices g.pivot)) := by
  simp [additional, compatible, List.mem_flatMap]

def seeds {D : Type*} [LinearOrder D] (scale : D → D) (prices : Fin n → D)
    (labels : Vector (Fin n) n) (k : Nat) (old : Vector Bool n)
    (purchases : List (Fin n)) (guards : List (Guard n)) : Vector Bool n :=
  let sizes := NativeHardening.sizeTable labels
  let base := Vector.ofFn fun x => old.get x || decide (k ≤ sizes.get (labels.get x))
  mark (purchases ++ additional scale prices guards) base

theorem seeds_get {D : Type*} [LinearOrder D] (scale : D → D) (prices : Fin n → D)
    (labels : Vector (Fin n) n) (k : Nat) (old : Vector Bool n)
    (purchases : List (Fin n)) (guards : List (Guard n)) (v : Fin n) :
    (seeds scale prices labels k old purchases guards).get v = true ↔
      old.get v = true ∨ k ≤ (NativeHardening.sizeTable labels).get (labels.get v) ∨
      v ∈ purchases ∨ ∃ g ∈ guards, (v = g.low ∨ v = g.high) ∧
        (prices g.pivot ≤ scale (prices v) ∧ prices v ≤ scale (prices g.pivot)) := by
  unfold seeds
  rw [mark_get, List.mem_append, additional_mem]
  have atV : (Vector.ofFn (fun x => old.get x ||
      decide (k ≤ (NativeHardening.sizeTable labels).get (labels.get x)))).get v =
      (old.get v || decide (k ≤ (NativeHardening.sizeTable labels).get (labels.get v))) :=
    Vector.getElem_ofFn v.isLt
  rw [atV]
  simp only [Bool.or_eq_true,decide_eq_true_eq]
  apply Iff.of_eq
  ac_rfl

open NativeGrouping (hardeningInput number)
open RealGroupingGuard (Connected)

variable (es : NativeHardening.Edges n m) (prices : Fin n → ℝ≥0) (k d : Nat)
  (hd : 0 < d) (G A : ℝ≥0) (M H₀ : ℝ)

local notation "I" => hardeningInput es prices k d hd G A M H₀

/-- The direct bag table preserves active sites, closer IDs, and the
equivalence relation among members of a bag. -/
structure TagModel (tags : Vector (Option (Tag n)) n) : Prop where
  live : ∀ v, (tags.get v).isSome ↔ number prices v ∈ (I).live
  closer : ∀ {v q}, tags.get v = some q →
    (I).cover.closer (number prices v) = q.2.map (number prices)
  same : ∀ {x y low high}, tags.get x = some low → tags.get y = some high →
    (low = high ↔ (I).cover.tag (number prices x) = (I).cover.tag (number prices y))

noncomputable def Guard.ranked (prices : Fin n → ℝ≥0) (g : Guard n) : RealGroupingGuard.Input.Guard :=
  ⟨number prices g.low, number prices g.high, number prices g.pivot⟩

private theorem selected_edge (x y : Fin n) :
    y ∈ NativeGrouping.selectedNeighbors es (NativeHardening.mask es prices k G A) x ↔
      number prices y ∈ SSSP.OrderedGrouping.adjacency (I).pairs (number prices x) := by
  rw [← NativeHardening.rank_pairs es prices k d hd G A M H₀,
    ← NativeGrouping.selected_rank_row es (NativeHardening.mask es prices k G A) prices x]
  constructor
  · exact fun mem => List.mem_map.mpr ⟨y,mem,rfl⟩
  · rintro h
    obtain ⟨z,hz,eq⟩ := List.mem_map.mp h
    exact NativeGrouping.number_injective prices eq ▸ hz

private theorem before_rank (x y : Fin n) :
    NativeGrouping.before prices x y = true ↔ number prices x < number prices y := by
  rw [← (NativeGrouping.embedding prices).compares x y]
  simp [SSSP.OrderedGrouping.Refinement.natLT]

theorem guard_ranked {tags : Vector (Option (Tag n)) n}
    (model : TagModel es prices k d hd G A M H₀ tags) (g : Guard n) :
    g ∈ guards es prices (NativeHardening.mask es prices k G A) tags ↔
      g.ranked prices ∈ (I).guards := by
  rw [guard_mem, (I).guard_iff, selected_edge es prices k d hd G A M H₀, before_rank prices]
  constructor
  · rintro ⟨edge,before,i,q,atLow,atHigh,different⟩
    have first := (model.live g.low).mp (by simp [atLow])
    have second := (model.live g.high).mp (by simp [atHigh])
    have closer := model.closer atLow
    have apart : number prices g.high ∉ (I).cover.members (number prices g.low) := by
      intro mem
      have same := ((I).cover.mem_members second).mp mem
      exact different ((model.same atLow atHigh).mpr same.symm)
    exact ⟨first,second,edge,before,apart,closer⟩
  · rintro ⟨first,second,edge,before,apart,closer⟩
    change number prices g.low ∈ (I).live at first
    change number prices g.high ∈ (I).live at second
    change (I).cover.closer (number prices g.low) = some (number prices g.pivot) at closer
    obtain ⟨p,atLow⟩ := Option.isSome_iff_exists.mp ((model.live g.low).mpr first)
    obtain ⟨q,atHigh⟩ := Option.isSome_iff_exists.mp ((model.live g.high).mpr second)
    obtain ⟨i,o⟩ := p
    have reply : o.map (number prices) = some (number prices g.pivot) :=
      (model.closer atLow).symm.trans closer
    have pivot : o = some g.pivot := by
      cases o with
      | none => contradiction
      | some other => exact congrArg some (NativeGrouping.number_injective prices (Option.some.inj reply))
    subst o
    refine ⟨edge,before,i,q,atLow,atHigh,?_⟩
    intro same
    exact apart (((I).cover.mem_members second).mpr ((model.same atLow atHigh).mp same).symm)

private theorem live_bound {i : Nat} (h : i ∈ (I).live) : i < n := by
  classical
  change i ∈ (I).order.filter _ at h
  exact List.mem_range.mp ((I).enumerates.mem_iff.mp (List.mem_filter.mp h).1)

private theorem live_nodup : (I).live.Nodup := by
  unfold RealGroupingGuard.Input.live
  exact ((I).enumerates.nodup_iff.mpr List.nodup_range).filter _

local notation "answer" => NativeHardening.grouping es prices k d G A

theorem native_model : TagModel es prices k d hd G A M H₀ (GroupingTags.build answer) := by
  let model := GroupingTags.grouping_semantics es prices k d hd G A M H₀
  refine ⟨model.active, ?_, ?_⟩
  · intro v q got
    obtain ⟨i,c⟩ := q
    exact (model.hit got).2.symm
  · intro x y low high lx hy
    obtain ⟨i,c⟩ := low
    obtain ⟨j,p⟩ := high
    exact model.tag_eq (NativeGrouping.number_injective prices) (live_nodup es prices k d hd G A M H₀) lx hy

theorem guard_represented {tags : Vector (Option (Tag n)) n}
    (model : TagModel es prices k d hd G A M H₀ tags) {r : RealGroupingGuard.Input.Guard}
    (valid : r ∈ (I).guards) :
    ∃ g ∈ guards es prices (NativeHardening.mask es prices k G A) tags, g.ranked prices = r := by
  obtain ⟨low,high,_,_,_,closer⟩ := ((I).guard_iff r).mp valid
  obtain ⟨x,hx⟩ := NativeGrouping.number_surjective_below prices
    (live_bound es prices k d hd G A M H₀ low)
  obtain ⟨y,hy⟩ := NativeGrouping.number_surjective_below prices
    (live_bound es prices k d hd G A M H₀ high)
  obtain ⟨tag,here⟩ := Option.isSome_iff_exists.mp ((model.live x).mpr (hx ▸ low))
  have reply := model.closer here
  rw [hx,closer] at reply
  cases h : tag.2 with
  | none => simp [h] at reply
  | some z =>
    have hz : number prices z = r.pivot := by simpa [h] using reply.symm
    have eq : (⟨x,y,z⟩ : Guard n).ranked prices = r := by cases r; simp [Guard.ranked,hx,hy,hz]
    exact ⟨⟨x,y,z⟩,(guard_ranked es prices k d hd G A M H₀ model _).mpr (eq ▸ valid),eq⟩

private theorem connected_bound (x : Fin n) {z : Nat}
    (conn : Connected (I).edges (I).oldPrice (I).G (I).A (number prices x) z) : z < n := by
  induction conn with
  | refl => exact NativeGrouping.number_bound prices x
  | @tail mid z _ last _ =>
    obtain ⟨_,⟨e,he,_,ends⟩,_,_,_⟩ := last
    have valid := (I).valid e he
    change e.left < n ∧ e.right < n at valid
    rcases ends with ⟨_,hz⟩ | ⟨hz,_⟩
    · exact hz ▸ valid.2
    · exact hz ▸ valid.1

/-- Closure transports the exact initial marks to the hard vertices of the
declarative proof. Each connected component is visited in a single pass. -/
theorem close_hard (initial : Vector Bool n) (Q : Nat → Prop)
    (correct : ∀ v, initial.get v = true ↔ (I).seed Q (number prices v)) (v : Fin n) :
    (close (NativeHardening.nearLabels es prices G A) initial).get v = true ↔
      (I).hard Q (number prices v) := by
  rw [close_get]
  constructor
  · rintro ⟨z,same,seed⟩
    exact ⟨number prices z,(NativeHardening.near_labels_iff es prices k d hd G A M H₀ v z).mp same,
      (correct z).mp seed⟩
  · rintro ⟨z,within,seed⟩
    obtain ⟨x,rfl⟩ := NativeGrouping.number_surjective_below prices
      (connected_bound es prices k d hd G A M H₀ v within)
    exact ⟨x,(NativeHardening.near_labels_iff es prices k d hd G A M H₀ v x).mpr within,
      (correct x).mpr seed⟩

private theorem buy (v : Fin n) :
    v ∈ (answer).purchases ↔ number prices v ∈ (I).cover.pivots := by
  rw [← (NativeHardening.grouping_certificate es prices k d hd G A M H₀).1]
  change _ ↔ number prices v ∈ (answer).purchases.map (number prices)
  constructor
  · intro h
    exact List.mem_map.mpr ⟨v,h,rfl⟩
  · intro h
    obtain ⟨w,hw,wv⟩ := List.mem_map.mp h
    exact NativeGrouping.number_injective prices wv ▸ hw

private theorem ranked_comparable (multiplier : ℝ≥0) (hm : (multiplier : ℝ) = M)
    (p v : Fin n) :
    (prices p ≤ multiplier * prices v ∧ prices v ≤ multiplier * prices p) ↔
      (I).comparable (number prices p) (number prices v) := by
  unfold RealGroupingGuard.Input.comparable
  simp only [NativeGrouping.oldPrice_number]
  change _ ↔ (prices p : ℝ) ≤ M * (prices v : ℝ) ∧ (prices v : ℝ) ≤ M * (prices p : ℝ)
  rw [← hm]
  norm_cast

structure Prepared (n m : Nat) where
  keep : Vector Bool m
  tags : GroupingTags.Slots n
  guards : List (Guard n)
  hard : Vector Bool n

/-- Cache the actual guards and bag tags for the budget and body passes. -/
def prepare {D : Type*} [LinearOrder D] (input : OriginalRows.Input n m D)
    (keyPrices : Fin n → D) (cap : Nat) (scale : D → D) (old : Vector Bool n)
    (result : NativeHardening.Prepared n m) : Prepared n m :=
  let tags := GroupingTags.build result.answer
  let rows := guards input keyPrices result.keep tags
  let hard := close result.near (seeds scale keyPrices result.near cap old result.answer.purchases rows)
  ⟨result.keep,tags,rows,hard⟩

noncomputable def prepareReal (multiplier : ℝ≥0) (old : Vector Bool n) : Prepared n m :=
  prepare es prices k (fun r => multiplier * r) old (NativeHardening.prepareReal es prices k d G A)

/-- The actual candidate guards, old marks and purchases suffice to compute
the full hard set by one closure of the old near-component table. -/
noncomputable def hardMask (multiplier : ℝ≥0) (old : Vector Bool n) : Vector Bool n :=
  (prepareReal es prices k d G A multiplier old).hard

theorem hardMask_exact (multiplier : ℝ≥0) (hm : (multiplier : ℝ) = M)
    (old : Vector Bool n) (Q : Nat → Prop)
    (oldExact : ∀ v, old.get v = true ↔ Q (number prices v)) (v : Fin n) :
    (hardMask es prices k d G A multiplier old).get v = true ↔ (I).hard Q (number prices v) := by
  change (close (NativeHardening.nearLabels es prices G A)
    (seeds (fun r => multiplier * r) prices (NativeHardening.nearLabels es prices G A) k old
      (answer).purchases
      (guards es prices (NativeHardening.mask es prices k G A) (GroupingTags.build answer)))).get v = true ↔ _
  apply close_hard es prices k d hd G A M H₀ _ Q
  intro x
  let model := native_model es prices k d hd G A M H₀
  rw [seeds_get,oldExact x,NativeHardening.near_size es prices k d hd G A M H₀ x,
    buy es prices k d hd G A M H₀ x,RealGroupingGuard.Input.seed]
  refine or_congr Iff.rfl ?_
  refine or_congr Iff.rfl ?_
  refine or_congr Iff.rfl ?_
  constructor
  · rintro ⟨g,hg,side,quality⟩
    have rank := (guard_ranked es prices k d hd G A M H₀ model g).mp hg
    refine ⟨g.ranked prices,rank,side.imp (congrArg (number prices)) (congrArg (number prices)),?_⟩
    exact (ranked_comparable es prices k d hd G A M H₀ multiplier hm g.pivot x).mp quality
  · rintro ⟨g,hg,side,quality⟩
    obtain ⟨j,hj,rfl⟩ := guard_represented es prices k d hd G A M H₀ model hg
    refine ⟨j,hj,side.imp (fun e => NativeGrouping.number_injective prices e)
      (fun e => NativeGrouping.number_injective prices e),?_⟩
    exact (ranked_comparable es prices k d hd G A M H₀ multiplier hm j.pivot x).mpr quality

end UndirectedSSSP.HardMarks
