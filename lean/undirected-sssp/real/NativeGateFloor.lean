import NativeGatePriceIndex

/-! A named finite family supplies a true dyadic floor in the materialized
shared price array. Any global predecessor is at least this witness. -/
namespace UndirectedSSSP.NativeGateFloor

open scoped NNReal
open NativeGatePriceIndex (Family Named doubling bandPrices prices coalesce sortBy finiteRows
  build materialize ValidInput)
open ReferenceGateWindows (GlobalPred)

noncomputable section

variable {n : Nat}

private theorem doubling_floor (fuel : Nat) (low high price : ℝ≥0)
    (start : low ≤ price) (limit : price ≤ high) (enough : price < low * 2^fuel) :
    ∃ bottom ∈ doubling fuel low high, bottom ≤ price ∧ price < bottom + bottom := by
  induction fuel generalizing low with
  | zero => simp at enough; exact (not_lt_of_ge start enough).elim
  | succ fuel ih =>
    have keep : ¬ high < low := not_lt_of_ge (start.trans limit)
    rw [doubling,ite_eq_right keep]
    by_cases nearby : price < low + low
    · exact ⟨low,List.mem_cons_self,start,nearby⟩
    · have budget : price < (low + low) * 2^fuel := by
        rw [pow_succ] at enough
        exact lt_of_lt_of_eq enough (by ring)
      obtain ⟨bottom,mem,lo,hi⟩ := ih (low + low) (le_of_not_gt nearby) budget
      exact ⟨bottom,List.mem_cons_of_mem _ mem,lo,hi⟩

theorem witnessed_floor (height : Nat) (input : Vector (Option (Family ℝ≥0)) n)
    (valid : ValidInput height input) {i : Fin n} {f : Family ℝ≥0} (found : input.get i = some f)
    {price : ℝ≥0} (low : f.low ≤ price) (high : price ≤ f.high) :
    ∃ bottom ∈ (build height input).values, bottom ≤ price ∧ price < bottom + bottom := by
  let rows := (sortBy Family.low (finiteRows input)).1
  let name : Named ℝ≥0 n := ⟨i,f⟩
  have reg : name ∈ rows :=
    (NativeGatePriceIndex.sort_perm Family.low _).mem_iff.2
      ((NativeGatePriceIndex.finiteRows_mem input name).2 found)
  have spread : ∀ w∈rows, NativeGatePriceIndex.Spread height w.family := by
    intro w seen
    apply valid w.id w.family
    exact (NativeGatePriceIndex.finiteRows_mem input w).1
      ((NativeGatePriceIndex.sort_perm Family.low _).mem_iff.1 seen)
  obtain ⟨b,used,inc⟩ := List.mem_flatMap.1 ((NativeGatePriceIndex.coalesce_partition rows).mem_iff.2 reg)
  have adm := NativeGatePriceIndex.coalesce_admissible height rows
    (NativeGatePriceIndex.sort_order Family.low _) spread b used
  have contain := adm.contained name inc
  have lowB : b.low ≤ price := contain.1.trans low
  have highB : price ≤ b.high := high.trans contain.2
  have strict : b.high < b.low * 2^((height + 1) * b.members.length + 1) := by
    apply adm.cap.trans_lt
    rw [pow_succ,←mul_assoc,mul_two]
    exact lt_add_of_pos_right _ (mul_pos adm.positive (pow_pos (by norm_num) _))
  obtain ⟨bottom,mem,lower,upper⟩ := doubling_floor _ _ _ _ lowB highB (highB.trans_lt strict)
  exact ⟨bottom,List.mem_flatMap.2 ⟨b,used,mem⟩,lower,upper⟩

theorem predecessor_floor (height : Nat) (input : Vector (Option (Family ℝ≥0)) n)
    (valid : ValidInput height input) {i : Fin n} {f : Family ℝ≥0} (found : input.get i = some f)
    {price : ℝ≥0} (low : f.low ≤ price) (high : price ≤ f.high) {index : Nat}
    (cut : GlobalPred (materialize height input valid) index price) :
    let value := (materialize height input valid).value index
    value ≤ price ∧ price < 2 * value := by
  let table := materialize height input valid
  obtain ⟨v,mem,below,above⟩ := witnessed_floor height input valid found low high
  obtain ⟨j,bound,read⟩ := List.mem_iff_getElem.1 mem
  let witness : Fin table.values.size := ⟨j,by simpa [table,materialize] using bound⟩
  let floor : Fin table.values.size := ⟨index, lt_trans (Nat.lt_succ_self _) cut.1⟩
  have actual : table.value witness.val = v := by
    rw [table.value_at witness]
    have inArray : j < (build height input).values.toArray.size := by simpa using bound
    exact (List.getElem_toArray inArray).trans read
  have ordered : witness ≤ floor := cut.2.2.2 witness (by rwa [actual])
  have grows := table.ascending witness floor ordered
  rw [←table.value_at witness,←table.value_at floor,actual] at grows
  exact ⟨cut.2.1,above.trans_le (by simpa [two_mul] using add_le_add grows grows)⟩

theorem named_floor (height : Nat) (input : Vector (Option (Family ℝ≥0)) n)
    (valid : ValidInput height input) {i : Fin n} {f : Family ℝ≥0} (found : input.get i = some f)
    (tag : ReferenceShadows.Stamp) (same : i.val = (ofLex tag).2)
    (low : f.low ≤ (ofLex tag).1) (high : (ofLex tag).1 ≤ f.high) :
    let table := materialize height input valid
    ∃ loc, ReferenceGateWindows.registered table tag = some loc ∧
      table.value loc.index ≤ (ofLex tag).1 ∧ (ofLex tag).1 < 2 * table.value loc.index := by
  obtain ⟨_,loc,_,atLoc,global,_,_⟩ :=
    NativeGatePriceIndex.named_predecessor height input valid found tag same low high
  exact ⟨loc,atLoc,predecessor_floor height input valid found low high global⟩

end

end UndirectedSSSP.NativeGateFloor
