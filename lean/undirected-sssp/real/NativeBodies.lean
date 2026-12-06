import HardMarks

/-! Build the connected soft bodies by scanning original edge IDs, keeping only
candidate edges whose soft endpoints share an active native bag. -/

namespace UndirectedSSSP.NativeBodies

open scoped NNReal
open Bottleneck (Path)
open SSSP.OrderedGrouping (adjacency)
open NativeGrouping (number hardeningInput)

variable {n m : Nat}

def retain (hard : Vector Bool n) (tags : GroupingTags.Slots n) (x y : Fin n) : Bool :=
  !hard.get x && !hard.get y && GroupingTags.sameBag tags x y

private theorem sameBag_comm (tags : GroupingTags.Slots n) (x y : Fin n) :
    GroupingTags.sameBag tags x y = GroupingTags.sameBag tags y x := by
  cases hx : tags.get x <;> cases hy : tags.get y <;> simp [GroupingTags.sameBag,hx,hy,eq_comm]

theorem retain_comm (hard : Vector Bool n) (tags : GroupingTags.Slots n) (x y : Fin n) :
    retain hard tags x y = retain hard tags y x := by
  unfold retain
  rw [sameBag_comm tags x y,Bool.and_comm (!hard.get x) (!hard.get y)]

/-- There is at most one union in the stream per original edge. -/
def pairs {D : Type*} (es : OriginalRows.Input n m D) (candidate : Vector Bool m)
    (hard : Vector Bool n) (tags : GroupingTags.Slots n) : List (Fin n × Fin n) :=
  (List.finRange m).filterMap fun id =>
    let e := es.get id
    if candidate.get id && retain hard tags e.left e.right then some (e.left,e.right) else none

theorem pairs_size {D : Type*} (es : OriginalRows.Input n m D) (candidate : Vector Bool m)
    (hard : Vector Bool n) (tags : GroupingTags.Slots n) :
    (pairs es candidate hard tags).length ≤ m :=
  (List.length_filterMap_le _ _).trans_eq List.length_finRange

def labels {D : Type*} (es : OriginalRows.Input n m D) (candidate : Vector Bool m)
    (hard : Vector Bool n) (tags : GroupingTags.Slots n) : Vector (Fin n) n :=
  ExecutableFrontend.componentLabels (pairs es candidate hard tags)

theorem labels_cost {D : Type*} (es : OriginalRows.Input n m D) (candidate : Vector Bool m)
    (hard : Vector Bool n) (tags : GroupingTags.Slots n) :
    (ExecutableFrontend.componentRun (pairs es candidate hard tags)).2 ≤
      8*(m+n) + n*(Accounting.L n+3) := by
  have work := ExecutableFrontend.component_run_cost (pairs es candidate hard tags)
  have scans := pairs_size es candidate hard tags
  omega

private theorem pair_mem {D : Type*} (es : OriginalRows.Input n m D) (candidate : Vector Bool m)
    (hard : Vector Bool n) (tags : GroupingTags.Slots n) (x y : Fin n) :
    (x,y)∈pairs es candidate hard tags ↔ retain hard tags x y = true ∧
      ∃ id : Fin m, (es.get id).left=x ∧ (es.get id).right=y ∧ candidate.get id=true := by
  simp only [pairs,List.mem_filterMap,List.mem_finRange,true_and]
  constructor
  · rintro ⟨id,h⟩
    split at h
    · rename_i kept
      obtain ⟨l,r⟩ := Prod.mk.inj (Option.some.inj h)
      simp only [Bool.and_eq_true] at kept
      obtain ⟨on,body⟩ := kept
      exact ⟨by simpa only [l,r] using body,id,l,r,on⟩
    · simp at h
  · rintro ⟨body,id,l,r,on⟩
    exact ⟨id,by simp [l,r,on,body]⟩

theorem body_arc {D : Type*} [Hardening.Length D]
    (es : OriginalRows.Input n m D) (candidate : Vector Bool m) (hard : Vector Bool n)
    (tags : GroupingTags.Slots n) (x y : Fin n) :
    ThresholdComponents.arc (pairs es candidate hard tags) x y ↔
      retain hard tags x y = true ∧ y∈NativeGrouping.selectedNeighbors es candidate x := by
  rw [NativeGrouping.selectedNeighbors_iff]
  constructor
  · rintro (forward | reverse)
    · obtain ⟨body,id,l,r,kept⟩ := (pair_mem es candidate hard tags x y).mp forward
      exact ⟨body,id,⟨_,rfl,rfl,.inl ⟨l,r⟩⟩,kept⟩
    · obtain ⟨body,id,l,r,kept⟩ := (pair_mem es candidate hard tags y x).mp reverse
      exact ⟨(retain_comm hard tags y x).symm ▸ body,id,⟨_,rfl,rfl,.inr ⟨l,r⟩⟩,kept⟩
  · rintro ⟨body,id,⟨e,found,_,ends⟩,kept⟩
    cases Option.some.inj found
    rcases ends with ⟨l,r⟩ | ⟨l,r⟩
    · exact .inl ((pair_mem es candidate hard tags x y).mpr ⟨body,id,l,r,kept⟩)
    · exact .inr ((pair_mem es candidate hard tags y x).mpr
        ⟨(retain_comm hard tags x y).symm ▸ body,id,l,r,kept⟩)

def active (hard : Vector Bool n) (tags : GroupingTags.Slots n) (x : Fin n) : Bool :=
  !hard.get x && (tags.get x).isSome

/-- Only active, soft vertices belong to a body. -/
def sparse (components : Vector (Fin n) n) (hard : Vector Bool n) (tags : GroupingTags.Slots n) :
    Vector (Option (Fin n)) n :=
  Vector.ofFn fun x => if active hard tags x then some (components.get x) else none

theorem sparse_read (components : Vector (Fin n) n) (hard : Vector Bool n)
    (tags : GroupingTags.Slots n) (x r : Fin n) :
    (sparse components hard tags).get x = some r ↔
      active hard tags x = true ∧ components.get x = r := by
  have get : (sparse components hard tags).get x = if active hard tags x then some (components.get x) else none :=
    Vector.getElem_ofFn x.isLt
  rw [get]
  cases active hard tags x <;> simp

private def rootList (slots : Vector (Option (Fin n)) n) : List (Fin n) :=
  let used := HardMarks.mark ((List.finRange n).filterMap slots.get) (Vector.replicate n false)
  (List.finRange n).filter used.get

private theorem root_mem (slots : Vector (Option (Fin n)) n) (r : Fin n) :
    r ∈ rootList slots ↔ ∃ x, slots.get x=some r := by
  have empty : (Vector.replicate n false).get r = false := Vector.getElem_replicate r.isLt
  simp only [rootList,List.mem_filter,List.mem_finRange,true_and,HardMarks.mark_get,empty,
    Bool.false_eq_true,or_false,List.mem_filterMap]

private def setIndex {size : Nat} (roots : Vector (Fin n) size) (i : Fin size)
    (addresses : Vector (Option (Fin size)) n) : Vector (Option (Fin size)) n :=
  let r := roots.get i
  addresses.set r.val (some i) r.isLt

private theorem ordinal_read {size : Nat} (roots : Vector (Fin n) size)
    (unique : Function.Injective roots.get) (is : List (Fin size))
    (addresses : Vector (Option (Fin size)) n) {i : Fin size} (inside : i∈is) :
    (is.foldr (setIndex roots) addresses).get (roots.get i) = some i := by
  induction is with
  | nil => simp at inside
  | cons j is ih =>
    by_cases same : j=i
    · subst j
      exact Vector.getElem_set_self _
    · have diff : (roots.get j).val ≠ (roots.get i).val := fun eq => same (unique (Fin.ext eq))
      rw [List.foldr_cons]
      change ((is.foldr (setIndex roots) addresses).set (roots.get j).val (some j)
        (roots.get j).isLt)[(roots.get i).val] = _
      rw [Vector.getElem_set_ne _ _ diff]
      exact ih ((List.mem_cons.mp inside).resolve_left (Ne.symm same))

/-- A compact address table for exactly the occupied body representatives. -/
structure Dense (slots : Vector (Option (Fin n)) n) where
  size : Nat
  roots : Vector (Fin n) size
  owner : Vector (Option (Fin size)) n
  size_le : size ≤ n
  unique : Function.Injective roots.get
  maps : ∀ x r, slots.get x=some r ↔ ∃ i, owner.get x=some i ∧ roots.get i=r
  occupied : ∀ i, ∃ x, owner.get x=some i

def dense (slots : Vector (Option (Fin n)) n) : Dense slots := by
  let rs := rootList slots
  let roots : Vector (Fin n) rs.length := ⟨rs.toArray,by simp⟩
  let addresses := (List.finRange rs.length).foldr (setIndex roots) (Vector.replicate n none)
  let owner : Vector (Option (Fin rs.length)) n := Vector.ofFn fun x => (slots.get x).bind addresses.get
  have roots_read (i : Fin rs.length) : roots.get i = rs.get i := by simp [roots,Vector.get]
  have nd : rs.Nodup := (List.nodup_finRange n).filter _
  have injective : Function.Injective roots.get := by
    intro i j eq
    rw [roots_read,roots_read] at eq
    exact nd.injective_get eq
  have size : rs.length ≤ n := (List.length_filter_le _ _).trans_eq List.length_finRange
  have read (x : Fin n) : owner.get x = (slots.get x).bind addresses.get := Vector.getElem_ofFn x.isLt
  have found (i : Fin rs.length) : addresses.get (roots.get i)=some i :=
    ordinal_read roots injective _ _ (List.mem_finRange i)
  refine ⟨rs.length,roots,owner,size,injective,?_,?_⟩
  · intro x r
    cases h : slots.get x with
    | none => simp [read,h]
    | some a =>
      have amem : a∈rs := (root_mem slots a).mpr ⟨x,h⟩
      obtain ⟨i,hI,eq⟩ := List.mem_iff_getElem.mp amem
      let p : Fin rs.length := ⟨i,hI⟩
      have active : roots.get p=a := (roots_read p).trans eq
      have slot : addresses.get a=some p := active ▸ found p
      rw [read,h]
      simp [slot,active]
  · intro i
    have member : roots.get i∈rs := by rw [roots_read]; exact List.get_mem _ _
    obtain ⟨x,hx⟩ := (root_mem slots (roots.get i)).mp member
    exact ⟨x,by rw [read,hx]; exact found i⟩

theorem Dense.owner_eq_iff {slots : Vector (Option (Fin n)) n} (table : Dense slots)
    {x y : Fin n} {i : Fin table.size} (xOwner : table.owner.get x=some i) :
    table.owner.get y=some i ↔ slots.get x=slots.get y := by
  have source := (table.maps x (table.roots.get i)).mpr ⟨i,xOwner,rfl⟩
  constructor
  · intro yOwner
    exact source.trans ((table.maps y _).mpr ⟨i,yOwner,rfl⟩).symm
  · intro eq
    obtain ⟨j,got,same⟩ := (table.maps y _).mp (eq.symm.trans source)
    rwa [table.unique same] at got

section Ranked

variable (es : NativeHardening.Edges n m) (prices : Fin n → ℝ≥0) (k d : Nat) (hd : 0 < d)
  (G A : ℝ≥0) (M H₀ : ℝ)

local notation "I" => hardeningInput es prices k d hd G A M H₀
local notation "candidates" => NativeHardening.mask es prices k G A
local notation "rank" => number prices

variable {tags : GroupingTags.Slots n} {hard : Vector Bool n} {Q : Nat → Prop}

private theorem sameBag_ranked (model : HardMarks.TagModel es prices k d hd G A M H₀ tags)
    (x y : Fin n) : GroupingTags.sameBag tags x y = true ↔
      rank x∈(I).live ∧ rank y∈(I).live ∧ (I).cover.tag (rank x) = (I).cover.tag (rank y) := by
  have ax := model.live x
  have ay := model.live y
  cases tx : tags.get x with
  | none => simp [GroupingTags.sameBag,tx,←ax]
  | some a =>
    cases ty : tags.get y with
    | none => simp [GroupingTags.sameBag,tx,ty,←ay]
    | some b => simp [GroupingTags.sameBag,tx,ty,←ax,←ay,model.same tx ty]

private theorem selected_ranked (x y : Fin n) :
    y∈NativeGrouping.selectedNeighbors es candidates x ↔ rank y∈adjacency (I).pairs (rank x) := by
  rw [← NativeHardening.rank_pairs es prices k d hd G A M H₀,
    ← NativeGrouping.selected_rank_row es candidates prices x]
  constructor
  · exact fun mem => List.mem_map.mpr ⟨y,mem,rfl⟩
  · rintro mem
    obtain ⟨z,hz,eq⟩ := List.mem_map.mp mem
    exact NativeGrouping.number_injective prices eq ▸ hz

theorem ranked_arc (model : HardMarks.TagModel es prices k d hd G A M H₀ tags)
    (hardExact : ∀ v, hard.get v=true ↔ (I).hard Q (rank v)) (x y : Fin n) :
    ThresholdComponents.arc (pairs es candidates hard tags) x y ↔ (I).bodyEdge Q (rank x) (rank y) := by
  have soft (z : Fin n) : (!hard.get z)=true ↔ ¬(I).hard Q (rank z) := by
    rw [←hardExact z]
    cases hard.get z <;> decide
  rw [body_arc,selected_ranked es prices k d hd G A M H₀]
  simp only [retain,Bool.and_eq_true,soft,sameBag_ranked es prices k d hd G A M H₀ model,
    RealGroupingGuard.Input.bodyEdge]
  tauto

private theorem live_bound {y : Nat} (hy : y∈(I).live) : y<n := by
  classical
  change y∈(I).order.filter _ at hy
  exact List.mem_range.mp ((I).enumerates.mem_iff.mp (List.mem_filter.mp hy).1)

theorem ranked_path (model : HardMarks.TagModel es prices k d hd G A M H₀ tags)
    (hardExact : ∀ v, hard.get v=true ↔ (I).hard Q (rank v)) (x y : Fin n) :
    Path (ThresholdComponents.arc (pairs es candidates hard tags)) x y ↔
      Relation.ReflTransGen ((I).bodyEdge Q) (rank x) (rank y) := by
  constructor
  · intro path
    induction path with
    | nil => exact .refl
    | cons first _ later => exact .head ((ranked_arc es prices k d hd G A M H₀ model hardExact _ _).mp first) later
  · intro path
    generalize last : rank y=z at path
    induction path generalizing y with
    | refl =>
      have eq := NativeGrouping.number_injective prices last
      subst y
      exact .nil _
    | @tail mid z _ edge ih =>
      have bound := live_bound es prices k d hd G A M H₀ edge.1
      obtain ⟨v,atV⟩ := NativeGrouping.number_surjective_below prices bound
      have step := (ranked_arc es prices k d hd G A M H₀ model hardExact v y).mpr
        (by simpa only [atV,last] using edge)
      exact (ih v atV).append (.cons step (.nil _))

theorem labels_exact (model : HardMarks.TagModel es prices k d hd G A M H₀ tags)
    (hardExact : ∀ v, hard.get v=true ↔ (I).hard Q (rank v)) {x y : Fin n}
    (hx : rank x∈(I).live) (sx : ¬(I).hard Q (rank x)) :
    (labels es candidates hard tags).get x = (labels es candidates hard tags).get y ↔
      rank y∈(I).body Q (rank x) := by
  rw [labels,ExecutableFrontend.componentLabels_iff,ranked_path es prices k d hd G A M H₀ model hardExact]
  classical
  rw [RealGroupingGuard.Input.body,List.mem_filter]
  simp only [decide_eq_true_eq]
  constructor
  · intro path
    have maintained {z : Nat} (walk : Relation.ReflTransGen ((I).bodyEdge Q) (rank x) z) :
        z∈(I).live ∧ ¬(I).hard Q z ∧ (I).cover.tag (rank x) = (I).cover.tag z := by
      induction walk with
      | refl => exact ⟨hx,sx,rfl⟩
      | tail _ step ih => exact ⟨step.2.1,step.2.2.2.1,ih.2.2.trans step.2.2.2.2.2⟩
    have invariant := maintained path
    exact ⟨((I).cover.mem_members invariant.1).mpr invariant.2.2.symm,invariant.2.1,path⟩
  · exact fun mem => mem.2.2

local notation "nativeTags" => GroupingTags.build (NativeHardening.grouping es prices k d G A)

/-- Run the native body pass using the actual grouping and hardening outputs. -/
noncomputable def nativeLabels (multiplier : ℝ≥0) (old : Vector Bool n) : Vector (Fin n) n :=
  labels es candidates (HardMarks.hardMask es prices k d G A multiplier old) nativeTags

theorem native_model (multiplier : ℝ≥0) (hm : (multiplier : ℝ)=M) (old : Vector Bool n)
    (oldExact : ∀ v, old.get v=true ↔ Q (rank v)) {x y : Fin n}
    (hx : rank x∈(I).live) (sx : ¬(I).hard Q (rank x)) :
    (nativeLabels es prices k d G A multiplier old).get x =
      (nativeLabels es prices k d G A multiplier old).get y ↔ rank y∈(I).body Q (rank x) :=
  labels_exact es prices k d hd G A M H₀ (HardMarks.native_model es prices k d hd G A M H₀)
    (HardMarks.hardMask_exact es prices k d hd G A M H₀ multiplier hm old Q oldExact) hx sx

theorem active_exact (model : HardMarks.TagModel es prices k d hd G A M H₀ tags)
    (hardExact : ∀ v, hard.get v=true ↔ (I).hard Q (rank v)) (x : Fin n) :
    active hard tags x = true ↔ rank x∈(I).live ∧ ¬(I).hard Q (rank x) := by
  have soft : (!hard.get x)=true ↔ ¬(I).hard Q (rank x) := by
    rw [←hardExact x]
    cases hard.get x <;> decide
  simp only [active,Bool.and_eq_true,soft,model.live x]
  exact and_comm

theorem sparse_exact (model : HardMarks.TagModel es prices k d hd G A M H₀ tags)
    (hardExact : ∀ v, hard.get v=true ↔ (I).hard Q (rank v)) {x y r : Fin n}
    (owner : (sparse (labels es candidates hard tags) hard tags).get x=some r) :
    (sparse (labels es candidates hard tags) hard tags).get y=some r ↔ rank y∈(I).body Q (rank x) := by
  have got := (sparse_read (labels es candidates hard tags) hard tags x r).mp owner
  obtain ⟨hx,sx⟩ := (active_exact es prices k d hd G A M H₀ model hardExact x).mp got.1
  have exactBody := labels_exact es prices k d hd G A M H₀ model hardExact hx sx (y := y)
  rw [sparse_read,←got.2]
  constructor
  · exact fun h => exactBody.mp h.2.symm
  · intro member
    classical
    have inside := List.mem_filter.mp (show rank y∈(I).body Q (rank x) from member)
    have liveY := ((I).cover.class_spec hx).2.2 _ inside.1
    have softY := (of_decide_eq_true inside.2).1
    exact ⟨(active_exact es prices k d hd G A M H₀ model hardExact y).mpr ⟨liveY.1,softY⟩,
      (exactBody.mpr member).symm⟩

theorem dense_exact (model : HardMarks.TagModel es prices k d hd G A M H₀ tags)
    (hardExact : ∀ v, hard.get v=true ↔ (I).hard Q (rank v)) {x y : Fin n}
    (table : Dense (sparse (labels es candidates hard tags) hard tags)) {i : Fin table.size}
    (owner : table.owner.get x=some i) :
    table.owner.get y=some i ↔ rank y∈(I).body Q (rank x) := by
  have sparseOwner := (table.maps x _).mpr ⟨i,owner,rfl⟩
  rw [table.owner_eq_iff owner,sparseOwner,eq_comm]
  exact sparse_exact es prices k d hd G A M H₀ model hardExact sparseOwner

theorem dense_body_size (model : HardMarks.TagModel es prices k d hd G A M H₀ tags)
    (hardExact : ∀ v, hard.get v=true ↔ (I).hard Q (rank v))
    (table : Dense (sparse (labels es candidates hard tags) hard tags)) (i : Fin table.size) :
    ((List.finRange n).filter fun y => decide (table.owner.get y=some i)).length < 2*d := by
  obtain ⟨x,hx⟩ := table.occupied i
  have slot := (table.maps x _).mpr ⟨i,hx,rfl⟩
  have activeX := (active_exact es prices k d hd G A M H₀ model hardExact x).mp
    ((sparse_read _ _ _ _ _).mp slot).1
  let body := (List.finRange n).filter fun y => decide (table.owner.get y=some i)
  have nodup : (body.map rank).Nodup := ((List.nodup_finRange n).filter _).map
    (NativeGrouping.number_injective prices)
  have subset : (body.map rank).toFinset ⊆ ((I).body Q (rank x)).toFinset := by
    intro z mem
    obtain ⟨y,hy,eq⟩ := List.mem_map.mp (List.mem_toFinset.mp mem)
    subst z
    have got := of_decide_eq_true (List.mem_filter.mp hy).2
    exact List.mem_toFinset.mpr ((dense_exact es prices k d hd G A M H₀ model hardExact table hx).mp got)
  have bound := Finset.card_le_card subset
  rw [List.toFinset_card_of_nodup nodup,List.length_map] at bound
  exact (bound.trans (List.toFinset_card_le _)).trans_lt ((I).body_size activeX.1)

/-- Materialize the compact native body table while sharing the input bitmaps
between union-find and the final owner pass. -/
noncomputable def nativeDense (multiplier : ℝ≥0) (old : Vector Bool n) :
    Dense (sparse (nativeLabels es prices k d G A multiplier old)
      (HardMarks.hardMask es prices k d G A multiplier old) nativeTags) :=
  let tags := nativeTags
  let hard := HardMarks.hardMask es prices k d G A multiplier old
  let components := labels es candidates hard tags
  dense (sparse components hard tags)

theorem native_dense_exact (multiplier : ℝ≥0) (hm : (multiplier : ℝ)=M) (old : Vector Bool n)
    (oldExact : ∀ v, old.get v=true ↔ Q (rank v)) {x y : Fin n}
    {i : Fin (nativeDense es prices k d G A multiplier old).size}
    (owner : (nativeDense es prices k d G A multiplier old).owner.get x=some i) :
    (nativeDense es prices k d G A multiplier old).owner.get y=some i ↔ rank y∈(I).body Q (rank x) :=
  dense_exact es prices k d hd G A M H₀ (HardMarks.native_model es prices k d hd G A M H₀)
    (HardMarks.hardMask_exact es prices k d hd G A M H₀ multiplier hm old Q oldExact) _ owner

end Ranked

end UndirectedSSSP.NativeBodies
