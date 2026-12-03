import NativeReadyRegistration

/-! Number literal ready batches by their original edge, orientation,
and real receiver role. Positive tight paths never need self-loops. -/

noncomputable section

namespace UndirectedSSSP.NativeReadyIds

open scoped NNReal
open NativeRoles (Address Role Operation Source Target ReadyPlacement)
open NativeSelectedPaths (Context graph)
open NativeExteriorWriters (cache input)
open NativeReadyRegistration (OnceIds itemId readyOperation)
open OriginalOutput (Incident)

variable {n m k : Nat} {s : Fin n} {es : OriginalMarks.Original n m}
variable {p : OriginalMarks.Prepared es s k} {g : HardeningPipeline.Geometry es p}

def roleSlot : Role → Nat
  | .early => 1
  | .late => 2
  | _ => 0

def item (op : Operation (input es)) : Nat :=
  let direction := if op.tail.site = ((input es).get op.id).left then 0 else 3
  6*op.id.val + direction + roleSlot op.head.role

def placements (g : HardeningPipeline.Geometry es p) (physical : NativeRoles.Placement n) :
    Operation (input es) → Option ReadyPlacement
  | op =>
    match op.dispatch with
    | .ready =>
      if op.tail.site = op.head.site then none
      else some ⟨item op,physical.root ⟨op.tail.site,.sentinel⟩,
        (((cache g).get op.tail.site).body.map Fin.val).getD 0,
        physical.container ⟨op.tail.site,.sentinel⟩⟩
    | _ => none

private theorem items_batch (g : HardeningPipeline.Geometry es p) (physical : NativeRoles.Placement n)
    (op : Operation (input es)) :
    (op.batch (cache g) physical (placements g physical)).bind itemId =
      (placements g physical op).map ReadyPlacement.item := by
  cases run : op.dispatch <;> simp [NativeRoles.Operation.batch,placements,run,itemId]
  split <;> rfl

theorem configured (g : HardeningPipeline.Geometry es p) (physical : NativeRoles.Placement n)
    (id : Fin m) {x y} (edge : Incident (graph es) id x ((input es).get id).weight y)
    {role : Role} (real : NativeActivePropagation.ActiveHead role) (different : x ≠ y) :
    placements g physical (readyOperation id edge real) =
      some ⟨item (readyOperation id edge real),physical.root ⟨x,.sentinel⟩,(((cache g).get x).body.map Fin.val).getD 0,
        physical.container ⟨x,.sentinel⟩⟩ := by
  simp [placements,readyOperation,NativeRoles.attach,different]

private def scatter (id : Fin m) (x y : Fin n) (edge : Incident (graph es) id x ((input es).get id).weight y)
    (sources : List (Source n)) (destinations : List Target) : List (Operation (input es)) :=
  sources.flatMap fun donor => destinations.map (NativeRoles.attach (input es) id x y edge donor)

private abbrev idAt (g : HardeningPipeline.Geometry es p) (placed : NativeRoles.Placement n)
    (op : Operation (input es)) : Option Nat :=
  (placements g placed op).map ReadyPlacement.item

private theorem no_items (g : HardeningPipeline.Geometry es p) (placed : NativeRoles.Placement n)
    (id : Fin m) {x y : Fin n} (edge : Incident (graph es) id x ((input es).get id).weight y)
    (sources : List (Source n)) (destinations : List Target)
    (direct : ∀ a ∈ sources, a.launch ≠ .ready) :
    (scatter id x y edge sources destinations).filterMap (idAt g placed) = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro i present
  obtain ⟨op,inside,produces⟩ := List.mem_filterMap.mp present
  obtain ⟨source,sourceIn,following⟩ := List.mem_flatMap.mp inside
  obtain ⟨target,_,rfl⟩ := List.mem_map.mp following
  have notReady := direct source sourceIn
  cases h : source.launch <;> simp [placements,NativeRoles.attach,h] at produces notReady

private theorem exterior_sources (g : HardeningPipeline.Geometry es p) (factor : ℝ≥0) (x y : Fin n) (w : ℝ≥0) :
    ∀ a ∈ NativeRoles.externalSources (cache g) factor x y w, a.launch ≠ .ready := by
  intro a chosen
  unfold NativeRoles.externalSources at chosen
  split at chosen
  · obtain rfl := List.mem_singleton.mp chosen
    intro bad
    cases bad
  · split at chosen
    · simp only [List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at chosen
      rcases chosen with rfl | rfl | rfl | rfl <;> intro bad <;> cases bad
    · simp only [List.append_nil,List.mem_cons,List.not_mem_nil,or_false] at chosen
      rcases chosen with rfl | rfl <;> intro bad <;> cases bad

local instance boundaryDec (g : HardeningPipeline.Geometry es p) (x y : Fin n) :
    Decidable (NativeRoles.Boundary (cache g) x y) := by
  unfold NativeRoles.Boundary
  infer_instance

private theorem directed_items (C : Context g) (i : Fin m) {x y : Fin n}
    (e : Incident (graph es) i x ((input es).get i).weight y) :
    (NativeRoles.directed (input es) (cache g) C.factor i x y e).filterMap (idAt g C.placed) =
      if NativeRoles.Boundary (cache g) x y ∨ x = y then [] else
        let first := 6*i.val + if x = ((input es).get i).left then 0 else 3
        [first,first+1,first+2] := by
  by_cases outside : NativeRoles.Boundary (cache g) x y
  · rw [ite_eq_left (Or.inl outside)]
    unfold NativeRoles.Boundary at outside
    unfold NativeRoles.directed
    simp only [outside,Bool.false_eq_true,ite_false]
    apply no_items
    exact exterior_sources g C.factor x y _
  have interior := Bool.eq_true_of_not_eq_false outside
  unfold NativeRoles.directed
  rw [ite_eq_left interior]
  let passive : List (Source n) := [⟨.entry,.passive⟩,⟨.receipt,.passive⟩,
    ⟨.late,.direct ⟨x,.late⟩⟩,⟨.lateClone,.terminal ⟨x,.late⟩⟩]
  let targets : List Target := [⟨.receipt,.write .receipt⟩,⟨.earlyClone,.write .receipt⟩,⟨.lateClone,.write .receipt⟩]
  let ordinary : List (Source n) := [⟨.sentinel,.direct ⟨x,.sentinel⟩⟩,⟨.late,.direct ⟨x,.late⟩⟩,
    ⟨.lateClone,.terminal ⟨x,.late⟩⟩]
  let activate : List Target := [⟨.sentinel,.scalar rfl⟩,⟨.early,.scalar rfl⟩,⟨.late,.scalar rfl⟩]
  have early : (scatter i x y e passive targets).filterMap (idAt g C.placed) = [] := rfl
  have direct : (scatter i x y e ordinary activate).filterMap (idAt g C.placed) = [] := rfl
  change ((scatter i x y e passive targets ++
    scatter i x y e (ordinary ++ [⟨.receipt,.ready⟩]) activate).filterMap (idAt g C.placed)) = _
  rw [show scatter i x y e (ordinary ++ [⟨.receipt,.ready⟩]) activate =
      scatter i x y e ordinary activate ++ scatter i x y e [⟨.receipt,.ready⟩] activate from List.flatMap_append]
  simp only [List.filterMap_append,early,direct,List.nil_append,false_or,outside]
  by_cases same : x = y
  · simp [scatter,activate,placements,NativeRoles.attach,same]
  · simp [scatter,activate,placements,NativeRoles.attach,item,roleSlot,same]

private theorem edge_items (C : Context g) (i : Fin m) :
    let numbers := (NativeRoles.edgeRows (input es) (cache g) C.factor i).filterMap (idAt g C.placed)
    numbers.Nodup ∧ ∀ id ∈ numbers, 6*i.val ≤ id ∧ id < 6*i.val+6 := by
  dsimp only
  unfold NativeRoles.edgeRows
  let left := ((input es).get i).left
  let right := ((input es).get i).right
  have edge : Incident (graph es) i left ((input es).get i).weight right :=
    ⟨(input es).get i,rfl,rfl,.inl ⟨rfl,rfl⟩⟩
  rw [List.filterMap_append,directed_items C i edge,directed_items C i edge.reverse]
  let nums := (if NativeRoles.Boundary (cache g) left right ∨ left = right then [] else
      let first := 6*i.val + if left = left then 0 else 3
      [first,first+1,first+2]) ++
    (if NativeRoles.Boundary (cache g) right left ∨ right = left then [] else
      let first := 6*i.val + if right = left then 0 else 3
      [first,first+1,first+2])
  change nums.Nodup ∧ ∀ id ∈ nums, 6*i.val ≤ id ∧ id < 6*i.val+6
  by_cases loop : left = right
  · simp [nums,loop]
  · have back : right ≠ left := Ne.symm loop
    by_cases forwardBoundary : NativeRoles.Boundary (cache g) left right <;>
      by_cases reverseBoundary : NativeRoles.Boundary (cache g) right left <;>
      simp [nums,loop,back,forwardBoundary,reverseBoundary,List.nodup_cons]
    all_goals
      omega

private theorem wake_ids (C : Context g) :
    ((NativeRoles.wakes (cache g)).map (NativeRoles.Wake.batch (edges := input es) (cache g) C.placed)).filterMap itemId = [] := by
  rw [List.filterMap_map]
  induction NativeRoles.wakes (cache g) with
  | nil => rfl
  | cons h rest ih => exact ih

theorem compiled_ids (C : Context g) (layout : C.ready = placements g C.placed) :
    C.rows.batches.filterMap itemId =
      (List.finRange m).flatMap fun i =>
        (NativeRoles.edgeRows (input es) (cache g) C.factor i).filterMap (idAt g C.placed) := by
  unfold NativeSelectedPaths.Context.rows NativeRoles.compile
  rw [layout,List.filterMap_append,wake_ids,List.append_nil,List.filterMap_filterMap]
  simp only [items_batch,NativeRoles.operations,List.filterMap_flatMap]

/-- Six slots per original edge suffice for every configured ready
batch. Static allocation therefore provides distinct once-only IDs
for the actual compiled stream. -/
theorem once_ids (C : Context g) (layout : C.ready = placements g C.placed) : OnceIds C := by
  unfold OnceIds
  rw [compiled_ids C layout,List.nodup_flatMap]
  refine ⟨fun i _ => (edge_items C i).1,?_⟩
  apply (List.nodup_finRange m).imp
  intro a b different id left right
  have lower := (edge_items C a).2 id left
  have upper := (edge_items C b).2 id right
  apply different
  apply Fin.ext
  omega

theorem id_bound (C : Context g) (layout : C.ready = placements g C.placed)
    {id : Nat} (registered : id ∈ C.rows.batches.filterMap itemId) : id < 6*m := by
  rw [compiled_ids C layout] at registered
  obtain ⟨edge,_,inside⟩ := List.mem_flatMap.mp registered
  have bound := (edge_items C edge).2 _ inside
  have index := edge.isLt
  omega

/-- Any selected positive tight interior edge has the exact
configured once-only ready item, with no registration premise. -/
theorem selected_send (C : Context g) (layout : C.ready = placements g C.placed)
    (dist : Fin n → ℝ≥0) {j : Fin g.bodyCount} {x y : Fin n}
    (tail : NativeBodyPaths.BodySite g j x) (head : NativeBodyPaths.BodySite g j y)
    (id : Fin m) (edge : Incident (graph es) id x ((input es).get id).weight y)
    (positive : 0 < (es id).cost) (tight : dist x + ((input es).get id).weight = dist y)
    {role : Role} (real : NativeActivePropagation.ActiveHead role) :
    ∃ send : NativeReadyActivation.ReadySend C dist x ⟨y,role⟩, send.id = id ∧
      send.item.root = C.placed.root ⟨x,.sentinel⟩ ∧
      send.item.body = (((cache g).get x).body.map Fin.val).getD 0 ∧
      send.item.container = C.placed.container ⟨x,.sentinel⟩ := by
  have weight : 0 < ((input es).get id).weight := by
    simpa only [input,HardeningPipeline.edges_get] using positive
  have different : x ≠ y := by
    intro same
    subst y
    exact (ne_of_lt (lt_add_of_pos_right (dist x) weight)) tight.symm
  have assigned := configured g C.placed id edge real different
  rw [← layout] at assigned
  obtain ⟨send,original,_,root,body,container⟩ := NativeReadyRegistration.registered_send C
    (once_ids C layout) dist tail head id edge tight real _ assigned
  exact ⟨send,original,root,body,container⟩

end UndirectedSSSP.NativeReadyIds
