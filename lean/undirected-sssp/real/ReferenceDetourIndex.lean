import ReferenceOwnerCoverage

/-! Direct lookup of the attained pivot detour for each full numbered
reference row. Parallel edges keep their own reference IDs. -/

noncomputable section

namespace UndirectedSSSP.ReferenceDetourIndex

open scoped NNReal
open ReferenceDetours (Pivot FullId Host Batch pivotHost)
open OriginalOutput (OriginalWalk)

variable {n m k : Nat} {s : Fin n} {es : OriginalMarks.Original n m}
  {p : OriginalMarks.Prepared es s k} {g : HardeningPipeline.Geometry es p}
  {included : ∀ x, OriginalMarks.selected p x=true → g.stage.hard.get x=true}

local notation "Result" => ReferencePivots.Result g included

private def put {out : Result} (batch : Batch out)
    (cursor : Vector (Option (Fin batch.count)) out.reference.rows.length)
    (slot : Fin batch.count) : Vector (Option (Fin batch.count)) out.reference.rows.length :=
  let id := (batch.jobs.get slot).id
  cursor.set id.val (some slot) id.isLt

private theorem put_read {out : Result} (batch : Batch out)
    (cursor : Vector (Option (Fin batch.count)) out.reference.rows.length)
    (slot : Fin batch.count) (row : FullId out) :
    (put batch cursor slot).get row =
      if (batch.jobs.get slot).id=row then some slot else cursor.get row := by
  unfold put
  by_cases same : (batch.jobs.get slot).id=row
  · rw [ite_eq_left same]
    change (cursor.set _ _ _)[row.val]=_
    simpa only [same] using (Vector.getElem_set_self (xs := cursor) (i := row.val) (x := some slot) row.isLt)
  · rw [ite_eq_right same]
    exact Vector.getElem_set_ne _ _ (fun h => same (Fin.ext h))

def index {out : Result} (batch : Batch out) :
    Vector (Option (Fin batch.count)) out.reference.rows.length :=
  (List.finRange batch.count).foldl (put batch) (Vector.replicate _ none)

private theorem fold_rows {out : Result} (batch : Batch out)
    (cursor : Vector (Option (Fin batch.count)) out.reference.rows.length)
    (slots : List (Fin batch.count)) (row : FullId out)
    (valid : ∀ s, cursor.get row=some s → (batch.jobs.get s).id=row) :
    (∀ s, (slots.foldl (put batch) cursor).get row=some s → (batch.jobs.get s).id=row) ∧
      (((cursor.get row).isSome=true ∨ ∃ s∈slots, (batch.jobs.get s).id=row) →
        ((slots.foldl (put batch) cursor).get row).isSome=true) := by
  induction slots generalizing cursor with
  | nil => exact ⟨valid,fun h => h.resolve_right (by simp)⟩
  | cons i tail ih =>
    simp only [List.foldl_cons]
    have more := ih (put batch cursor i) (by
      intro slot read
      rw [put_read] at read
      split at read
      · cases Option.some.inj read
        assumption
      · exact valid slot read)
    refine ⟨more.1,fun visited => more.2 ?_⟩
    by_cases same : (batch.jobs.get i).id=row
    · exact .inl (by rw [put_read,ite_eq_left same]; rfl)
    · rw [put_read,ite_eq_right same]
      rcases visited with saved | ⟨slot,inSlots,hit⟩
      · exact .inl saved
      · have remaining := (List.mem_cons.mp inSlots).resolve_left (fun eq => same (eq ▸ hit))
        exact .inr ⟨slot,remaining,hit⟩

theorem index_key {out : Result} (batch : Batch out) (row : FullId out) (slot : Fin batch.count)
    (found : (index batch).get row=some slot) : (batch.jobs.get slot).id=row := by
  have folded := fold_rows batch (Vector.replicate _ none) (List.finRange batch.count) row (by
    intro j h
    have empty : (Vector.replicate out.reference.rows.length (none : Option (Fin batch.count))).get row=none :=
      Vector.getElem_replicate row.isLt
    rw [empty] at h
    contradiction)
  exact folded.1 slot found

theorem index_present {out : Result} (batch : Batch out) (row : FullId out) :
    ((index batch).get row).isSome=true ↔ ∃ slot, (batch.jobs.get slot).id=row := by
  constructor
  · intro found
    obtain ⟨slot,read⟩ := Option.isSome_iff_exists.mp found
    exact ⟨slot,index_key batch row slot read⟩
  · rintro ⟨slot,identity⟩
    have folded := fold_rows batch (Vector.replicate _ none) (List.finRange batch.count) row (by
      intro j h
      have empty : (Vector.replicate out.reference.rows.length (none : Option (Fin batch.count))).get row=none :=
        Vector.getElem_replicate row.isLt
      rw [empty] at h
      contradiction)
    exact folded.2 (.inr ⟨slot,List.mem_finRange _,identity⟩)

private theorem indexed_request (out : Result) (positive : ∀ i, 0<(es i).cost)
    (j : Fin (ReferenceOwners.compileDetours out positive).count) :
    let r := (ReferenceOwners.compileDetours out positive).jobs.get j
    r.left=ReferenceOwnerCoverage.arm out (out.reference.edges.get r.id).left ∧
      r.right=ReferenceOwnerCoverage.arm out (out.reference.edges.get r.id).right := by
  let batch := ReferenceOwners.compileDetours out positive
  let r := batch.jobs.get j
  have found : r ∈ ReferenceDetours.requests out (ReferenceOwners.arms out) := by
    change (ReferenceDetours.requests out (ReferenceOwners.arms out))[j.val]'j.isLt ∈ _
    exact List.getElem_mem j.isLt
  obtain ⟨id,_,actual⟩ := List.mem_filterMap.mp found
  have readLeft := ReferenceOwnerCoverage.read_arm out (out.reference.edges.get id).left
  have readRight := ReferenceOwnerCoverage.read_arm out (out.reference.edges.get id).right
  by_cases diff : (ReferenceOwnerCoverage.arm out (out.reference.edges.get id).left).owner ≠
      (ReferenceOwnerCoverage.arm out (out.reference.edges.get id).right).owner
  · let known : ReferenceDetours.Request out := ⟨id,_,_,diff⟩
    have exactRow : some known=some r := by
      simpa only [ReferenceDetours.register,readLeft,readRight,dite_eq_left diff,known] using actual
    have equal := Option.some.inj exactRow
    change r.left=ReferenceOwnerCoverage.arm out (out.reference.edges.get r.id).left ∧
      r.right=ReferenceOwnerCoverage.arm out (out.reference.edges.get r.id).right
    rw [← equal]
    exact ⟨rfl,rfl⟩
  · simp only [ReferenceDetours.register,readLeft,readRight,dite_eq_right diff] at actual
    contradiction

def price (out : Result) (positive : ∀ i, 0<(es i).cost) : Vector ℝ≥0 out.reference.rows.length :=
  let batch := ReferenceOwners.compileDetours out positive
  (index batch).map (fun slot => (slot.map (ReferenceDetours.detour batch)).getD 0)

theorem price_exact (out : Result) (positive : ∀ i, 0<(es i).cost) (id : FullId out) :
    let batch := ReferenceOwners.compileDetours out positive
    let row := out.reference.edges.get id
    let left := ReferenceOwnerCoverage.arm out row.left
    let right := ReferenceOwnerCoverage.arm out row.right
    (left.owner=right.owner → (price out positive).get id=0) ∧
      (left.owner≠right.owner → ∃ slot : Fin batch.count,
        (index batch).get id=some slot ∧ (batch.jobs.get slot).id=id ∧
          (price out positive).get id=ReferenceDetours.detour batch slot ∧
          ∃ w, OriginalWalk out.reference.graph (pivotHost out left.owner) (pivotHost out right.owner) w ∧
            w≤(price out positive).get id) := by
  intro batch row left right
  have key (slot : Fin batch.count) (read : (index batch).get id=some slot) : (batch.jobs.get slot).id=id :=
    index_key batch id slot read
  have bounds (slot : Fin batch.count) (read : (index batch).get id=some slot) :
      (batch.keys.edges.get slot).left=left.owner ∧ (batch.keys.edges.get slot).right=right.owner := by
    obtain ⟨lo,hi⟩ := indexed_request out positive slot
    rw [batch.exactRow]
    change (batch.jobs.get slot).left.owner=left.owner ∧ (batch.jobs.get slot).right.owner=right.owner
    rw [lo,hi]
    rw [key slot read]
    exact ⟨rfl,rfl⟩
  have prices : (price out positive).get id =
      (((index batch).get id).map (ReferenceDetours.detour batch)).getD 0 := by
    unfold price
    exact Vector.getElem_map _ id.isLt
  rw [prices]
  constructor
  · intro same
    cases read : (index batch).get id with
    | none => rfl
    | some slot =>
      obtain ⟨lo,hi⟩ := bounds slot read
      have unequal : (batch.keys.edges.get slot).left ≠ (batch.keys.edges.get slot).right := by
        rw [batch.exactRow]
        exact (batch.jobs.get slot).distinct
      exact False.elim (unequal (lo.trans (same.trans hi.symm)))
  · intro apart
    obtain ⟨request,sameId,_,_⟩ := ReferenceOwnerCoverage.crossing_registered out positive id apart
    have present := (index_present batch id).mpr ⟨request,sameId⟩
    obtain ⟨slot,read⟩ := Option.isSome_iff_exists.mp present
    change (index batch).get id=some slot at read
    obtain ⟨lo,hi⟩ := bounds slot read
    obtain ⟨w,walk,short⟩ := ReferenceDetours.detour_walk batch slot
    rw [lo,hi] at walk
    have chosenPrice : (((index batch).get id).map (ReferenceDetours.detour batch)).getD 0 =
        ReferenceDetours.detour batch slot := by rw [read]; rfl
    exact ⟨slot,read,key slot read,chosenPrice,w,walk,chosenPrice.symm ▸ short⟩

end UndirectedSSSP.ReferenceDetourIndex
