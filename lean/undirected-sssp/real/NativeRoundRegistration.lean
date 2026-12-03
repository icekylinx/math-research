import NativeCopiedRounds

/-! Count the rows considered and retained by the all-hard copied solver.
The two directions of a non-loop quotient edge split all ordered pairs
of clock slots between them. Parallel input edges keep separate IDs. -/

noncomputable section

namespace UndirectedSSSP.NativeRoundRegistration

open scoped NNReal
open NativeRoles (Edges Table Operation Role Effect)
open NativeCopiedRows (physicalCandidates liveSlots register)
open NativeCopiedRounds (hard rootId placement forward Slots)
open OriginalOutput (Incident)

variable {n m b : Nat} {edges : Edges n m}

private def op (i : Fin m) (u v : Fin n) (edge : Incident (OriginalRows.graph edges) i u (edges.get i).weight v)
    (effect : Effect .hard) : Operation edges :=
  NativeRoles.attach edges i u v edge ⟨.hard,.direct ⟨u,.hard⟩⟩ ⟨.hard,effect⟩

private theorem direction (cache : Table n b) (factor : ℝ≥0) (marked : ∀ x, (cache.get x).hard = true)
    (i : Fin m) (u v : Fin n) (edge : Incident (OriginalRows.graph edges) i u (edges.get i).weight v) :
    NativeRoles.directed edges cache factor i u v edge =
      [op i u v edge (.write .direct),op i u v edge (.scalar rfl)] := by
  simp only [NativeRoles.directed,NativeRoles.externalSources,marked,Bool.not_true,Bool.false_and,Bool.false_eq_true,
    ite_false,ite_true]
  rfl

private theorem incidence (i : Fin m) : Incident (OriginalRows.graph edges) i
    (edges.get i).left (edges.get i).weight (edges.get i).right :=
  ⟨edges.get i,rfl,rfl,.inl ⟨rfl,rfl⟩⟩

private theorem edge_ops (cache : Table n b) (factor : ℝ≥0) (marked : ∀ x, (cache.get x).hard = true) (i : Fin m) :
    let e := edges.get i
    let inc := incidence (edges := edges) i
    NativeRoles.edgeRows edges cache factor i =
      [op i e.left e.right inc (.write .direct),op i e.left e.right inc (.scalar rfl),
       op i e.right e.left inc.reverse (.write .direct),op i e.right e.left inc.reverse (.scalar rfl)] :=
  congrArg₂ List.append (direction cache factor marked i _ _ (incidence i))
    (direction cache factor marked i _ _ (incidence i).reverse)

/-- Each input edge supplies a physical direct write and a scalar proposal
in both orientations, including parallel edges with distinct IDs. -/
theorem four_per_edge (cache : Table n b) (factor : ℝ≥0) (marked : ∀ x, (cache.get x).hard = true)
    (i : Fin m) : (NativeRoles.edgeRows edges cache factor i).length = 4 := by
  rw [edge_ops cache factor marked]
  rfl

private theorem live (v : Fin n) : liveSlots (placement n) ⟨v,.hard⟩ = List.finRange (Slots n) := by
  simp [liveSlots,placement]

private theorem candidates_op (i : Fin m) (u v : Fin n) (edge : Incident (OriginalRows.graph edges) i u (edges.get i).weight v)
    (effect : Effect .hard) (ordinal : Nat) :
    (physicalCandidates (placement n) (op i u v edge effect) ordinal).length = (Slots n)^2 := by
  rw [NativeCopiedRows.physicalCandidates_count]
  change (liveSlots (placement n) ⟨u,.hard⟩).length * (liveSlots (placement n) ⟨v,.hard⟩).length * 1 = _
  simp [live,pow_two]

private def indicator (u v : Fin n) (i j : Fin (Slots n)) : Nat :=
  if rootId (hard u i) < rootId (hard v j) then 1 else 0

private def pairCount (u v : Fin n) : Nat := ∑ i, ∑ j, indicator u v i j

private theorem sum_slots (f : Fin n → Nat) : ((List.finRange n).map f).sum = ∑ x, f x := by
  rw [← List.sum_toFinset _ (List.nodup_finRange n),List.toFinset_finRange]

private theorem singleton_count (x : α) (test : α → Bool) :
    ([x].filter test).length = (if test x then 1 else 0) := by
  cases h : test x <;> simp [h]

private theorem retained_op (i : Fin m) (u v : Fin n) (edge : Incident (OriginalRows.graph edges) i u (edges.get i).weight v)
    (effect : Effect .hard) (ordinal : Nat) :
    ((physicalCandidates (placement n) (op i u v edge effect) ordinal).filter forward).length = pairCount u v := by
  unfold physicalCandidates pairCount
  simp only [op,NativeRoles.attach,live,NativeCopiedRows.launchSlots,List.map_singleton,List.filter_flatMap,
    List.length_flatMap,singleton_count,sum_slots]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  change (if decide (rootId (hard u x) < rootId (hard v y)) = true then 1 else 0) = indicator u v x y
  exact ite_cond_congr decide_eq_true_eq

private theorem complementary {u v : Fin n} (distinct : u ≠ v) : pairCount u v + pairCount v u = (Slots n)^2 := by
  have split (i j : Fin (Slots n)) : indicator u v i j + indicator v u j i = 1 := by
    have unequal : rootId (hard u i) ≠ rootId (hard v j) := by
      intro eq
      exact distinct (congrArg Prod.snd (finProdFinEquiv.injective eq))
    rcases lt_or_gt_of_ne unequal with less | more
    · simp [indicator,less,not_lt_of_gt less]
    · simp [indicator,more,not_lt_of_gt more]
  unfold pairCount
  rw [Finset.sum_comm (f := indicator v u),← Finset.sum_add_distrib]
  simp_rw [← Finset.sum_add_distrib,split]
  simp [pow_two]

private theorem indexed_count {α β γ : Type*} (ids : List α) (rows : α → List β) (emit : β → Nat → List γ)
    (k start : Nat) (per : ∀ i ∈ ids, ∀ base,
      (((rows i).zipIdx base).flatMap (fun p => emit p.1 p.2)).length = k) :
    (((ids.flatMap rows).zipIdx start).flatMap (fun p => emit p.1 p.2)).length = ids.length*k := by
  induction ids generalizing start with
  | nil => simp
  | cons i tail ih =>
    rw [List.flatMap_cons,List.zipIdx_append,List.flatMap_append,List.length_append,
      per i List.mem_cons_self,ih _ (fun j mem => per j (List.mem_cons_of_mem _ mem)),List.length_cons,Nat.succ_mul,Nat.add_comm]

private theorem candidates_edge (cache : Table n b) (factor : ℝ≥0) (marked : ∀ x, (cache.get x).hard = true)
    (i : Fin m) (start : Nat) :
    (((NativeRoles.edgeRows edges cache factor i).zipIdx start).flatMap
      (fun p => physicalCandidates (placement n) p.1 p.2)).length = 4*(Slots n)^2 := by
  rw [edge_ops cache factor marked]
  simp only [List.zipIdx_cons,
    List.zipIdx_nil,List.flatMap_cons,List.flatMap_nil,List.length_append,List.length_nil,candidates_op]
  omega

private theorem retained_edge (cache : Table n b) (factor : ℝ≥0) (marked : ∀ x, (cache.get x).hard = true)
    (i : Fin m) (distinct : (edges.get i).left ≠ (edges.get i).right) (start : Nat) :
    (((NativeRoles.edgeRows edges cache factor i).zipIdx start).flatMap
      (fun p => (physicalCandidates (placement n) p.1 p.2).filter forward)).length = 2*(Slots n)^2 := by
  rw [edge_ops cache factor marked]
  simp only [List.zipIdx_cons,
    List.zipIdx_nil,List.flatMap_cons,List.flatMap_nil,List.length_append,List.length_nil,retained_op]
  have both := complementary distinct
  omega

open ExecutableFrontend (InputEdges SourceMask sourceMask)
open NativeGroupedSolve (Parameters geometry)

variable {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s}

private theorem transport_ends {a b m : Nat} (size : a = b) (edges : OriginalMarks.Original a m) (i : Fin m)
    (distinct : (edges i).x ≠ (edges i).y) :
    let shifted := (size ▸ edges : OriginalMarks.Original b m)
    (shifted i).x ≠ (shifted i).y := by
  subst b
  exact distinct

/-- Packing removes loops on zero-contraction representatives before the
numerical quotient enters the copied role compiler. -/
theorem quotient_nonloop (q : mask.Quotient) (i : Fin q.packed.size) :
    ((HardeningPipeline.edges q.numerical).get i).left ≠ ((HardeningPipeline.edges q.numerical).get i).right := by
  simp only [HardeningPipeline.edges_get]
  apply transport_ends q.addresses.size_eq.symm q.packed.numerical i
  obtain ⟨_,distinct,found⟩ := (mask.retained_iff _ _).mp (q.packed.edge_at i)
  change (q.packed.edge i).left ≠ (q.packed.edge i).right
  rw [found]
  exact distinct

/-- Exact counts for the lists traversed by the copied registration. The
candidate list counts the records presented to the permission predicate. -/
theorem counts (q : mask.Quotient) (params : Parameters) (unit : params.block = 1) :
    let plan := NativeCopiedRounds.layout q params
    let edges := HardeningPipeline.edges q.numerical
    let ops := NativeRoles.operations edges (NativeRoles.table (geometry q params)) params.guard
    ops.length = 4*q.packed.size ∧
      (ops.zipIdx.flatMap fun p => physicalCandidates plan.placement p.1 p.2).length =
        4*q.packed.size*(q.addresses.size+1)^2 ∧
      (register ops plan.placement plan.permits).length = 2*q.packed.size*(q.addresses.size+1)^2 := by
  let cache := NativeRoles.table (geometry q params)
  let edges := HardeningPipeline.edges q.numerical
  let rows := NativeRoles.edgeRows edges cache params.guard
  have marked := NativeUnitBlock.hard q params unit
  have logical : ((List.finRange q.packed.size).flatMap rows).length = q.packed.size*4 := by
    rw [List.length_flatMap]
    have all : List.map (fun i => (rows i).length) (List.finRange q.packed.size) =
        List.map (fun _ => 4) (List.finRange q.packed.size) :=
      List.map_congr_left (fun i _ => four_per_edge cache params.guard marked i)
    rw [all,sum_slots]
    simp
  have considered := indexed_count (List.finRange q.packed.size) rows (physicalCandidates (placement q.addresses.size))
    (4*(Slots q.addresses.size)^2) 0 (fun i _ => candidates_edge cache params.guard marked i)
  have kept := indexed_count (List.finRange q.packed.size) rows (fun op i => (physicalCandidates (placement q.addresses.size) op i).filter forward)
    (2*(Slots q.addresses.size)^2) 0 (fun i _ => retained_edge cache params.guard marked i (quotient_nonloop q i))
  refine ⟨logical.trans (Nat.mul_comm ..),?_,?_⟩
  · refine considered.trans ?_
    rw [List.length_finRange]
    ring
  · refine kept.trans ?_
    rw [List.length_finRange]
    ring

/-- The fixed copied solver registers this many rows on an original graph,
including graphs with zero-weight contraction or parallel edges. -/
theorem solve_registered (es : InputEdges n m ℝ≥0) (s : Fin n) :
    let q := (sourceMask es s).quotient
    let params := NativeCopiedRounds.parameters
    let plan := NativeCopiedRounds.layout q params
    let ops := NativeRoles.operations (HardeningPipeline.edges q.numerical)
      (NativeRoles.table (geometry q params)) params.guard
    (register ops plan.placement plan.permits).length =
      2 * q.packed.size * (q.addresses.size + 1)^2 :=
  (counts (sourceMask es s).quotient NativeCopiedRounds.parameters rfl).2.2

end UndirectedSSSP.NativeRoundRegistration
