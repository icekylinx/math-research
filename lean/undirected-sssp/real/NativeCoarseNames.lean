import NativeOwnerMaxima
import NativeNamedMinimax

/-! When the coarse arm is more expensive than the old spoke, its
canonical maximum row is also the bottleneck between a real coarse
pivot and a real old mark. Deduplicate the emitted row IDs with integer
flags. The terminal-pair spectrum is used only to bound the number
of marked flags. -/
noncomputable section
namespace UndirectedSSSP.NativeCoarseNames
open scoped NNReal
open ReferenceDetours (Host)
open ReferenceCorridors (EdgeId)
open ReferenceOwners (PaidRoute)
open OriginalOutput (OriginalWalk Incident)
open TruncatedPrim (Walk)
variable {n m k : Nat} {s : Fin n} {es : OriginalMarks.Original n m}
  {p : OriginalMarks.Prepared es s k} {g : HardeningPipeline.Geometry es p}
  {included : ∀x,OriginalMarks.selected p x=true → g.stage.hard.get x=true}
local notation "Result" => ReferencePivots.Result g included

private abbrev red (out : Result) := HostReferencePairs.reduce out.reference.edges
private abbrev graph (out : Result) := ReferenceMarkedForest.graph (red out)
private abbrev ids (out : Result) := ReferenceMarkedForest.unionIds out.first out.connected
private abbrev key (out : Result) := NativeOwnerMaxima.key out
private abbrev d (out : Result) := NativeNamedMinimax.metric (graph out) (ids out) (ReferenceMarkedForest.union_spans out.first out.connected)
abbrev old (out : Result) (x : Host out) := g.stage.old.label (HostReference.site out.reference.index x)

private theorem radius_cap {out : Result} {a x vs rows r} (route : PaidRoute out a x vs rows r) {cap : ℝ≥0}
    (bound : ∀i∈rows,((red out).get i).weight≤cap) : r≤cap := by
  induction route with
  | seed => exact zero_le
  | step _ _ _ ih => exact max_le (ih (fun i h => bound i (List.mem_cons_of_mem _ h))) (bound _ List.mem_cons_self)

private theorem numeric_le {out : Result} {i j : EdgeId out} (le : key out i≤key out j) :
    ((red out).get i).weight≤((red out).get j).weight := by
  change toLex (((red out).get i).weight,i) ≤ toLex (((red out).get j).weight,j) at le
  rcases Prod.Lex.toLex_le_toLex.mp le with lower|⟨same,_⟩
  · exact lower.le
  · exact same.le

theorem heavyweight (out : Result) {x : Host out} (pos : 0<ReferenceGateRadii.radius out x) :
    ∃(i : EdgeId out) (a : Host out),(NativeOwnerMaxima.maxima out).get x=some i ∧
      ReferenceCorridors.pivotBits out a=true ∧ ((red out).get i).weight=ReferenceGateRadii.radius out x ∧
      (d out).value a x=(key out i : WithBot (ℝ≥0 ×ₗ EdgeId out)) := by
  obtain ⟨a,vs,rows,real,arm,maximum⟩ := NativeOwnerMaxima.arm out x
  cases stored : (NativeOwnerMaxima.maxima out).get x with
  | none =>
    rw [stored] at maximum
    obtain rfl : rows=[] := maximum
    exact (pos.not_ge (radius_cap arm (fun i h => (List.not_mem_nil h).elim))).elim
  | some i =>
    rw [stored] at maximum
    obtain ⟨inArm,dominates⟩ := maximum
    have retained : rows⊆ids out := fun j h => ReferenceOwnerRadii.named_in_selected out.tree.valid
      ((ReferenceOwners.uncut_iff out j).mp (ReferenceOwnerRadii.route_ids arm h)).1
    obtain ⟨cut⟩ := ReferenceOwnerSeparation.fundamental (graph out) (ids out)
      (fun j h => (ReferenceMarkedForest.union_fixed out.first out.connected j).mp h) (retained inArm)
    refine ⟨i,a,rfl,real,(ReferenceRadialArms.route_edges_paid out arm inArm).antisymm (radius_cap arm (fun j h => numeric_le (dominates j h))),?_⟩
    apply NativeNamedMinimax.named (graph out) (ids out) _ (retained inArm) cut (ReferenceOwnerRadii.route_cross arm cut inArm)
    exact TruncatedPrim.widen (fun j h => (NativeNamedMinimax.edge_mem _ _).mpr ⟨retained h,WithBot.coe_le_coe.mpr (dominates j h)⟩) (ReferenceOwnerRadii.route_walk arm)

private abbrev lower (out : Result) (i : EdgeId out) := (ids out).filter (fun j => decide (key out j<key out i))

private theorem cheap_row (out : Result) {i : EdgeId out} {r : ReferenceDetours.FullId out} {a b : Host out} {w : ℝ≥0}
    (row : Incident out.reference.graph r a w b) (lt : w<((red out).get i).weight) :
    Walk (graph out) (lower out i) a b := by
  obtain ⟨record,read,cost,ends⟩ := row
  have eq : out.reference.edges.get r=record := Option.some.inj read
  rw [←eq] at cost ends
  have physical := ReferenceMarkedForest.full_reference_bottleneck out.reference.edges out.first out.connected r
  have repl : Walk (graph out) (lower out i) (out.reference.edges.get r).left (out.reference.edges.get r).right := by
    apply physical.mono
    rintro x y ⟨dart,member,src,dst⟩
    obtain ⟨kept,capped⟩ := Finset.mem_filter.mp member
    rw [cost] at capped
    have strictly : key out dart.1<key out i := Prod.Lex.toLex_lt_toLex.mpr (Or.inl (capped.trans_lt lt))
    exact ⟨dart,List.mem_filter.mpr ⟨List.mem_toFinset.mp kept,decide_eq_true strictly⟩,src,dst⟩
  rcases ends with ⟨src,dst⟩|⟨dst,src⟩
  · exact src ▸ dst ▸ repl
  · have rev : Walk (graph out) (lower out i) (out.reference.edges.get r).right (out.reference.edges.get r).left :=
      Kruskal.reverse_path (fun ⟨⟨j,f⟩,keep,a,b⟩ => ⟨(j,!f),keep,by cases f <;> exact b,by cases f <;> exact a⟩) repl
    exact src ▸ dst ▸ rev

private theorem cheap_walk (out : Result) {i : EdgeId out} {x y : Host out} {w : ℝ≥0}
    (path : OriginalWalk out.reference.graph x y w) (lt : w<((red out).get i).weight) :
    Walk (graph out) (lower out i) x y := by
  induction path with
  | nil => exact .nil _
  | @snoc a b length price id prior row ok ih =>
    exact (ih ((le_add_right le_rfl).trans_lt lt)).append (cheap_row out row ((le_add_left le_rfl).trans_lt lt))

def terminals (out : Result) : Finset (Host out) :=
  Finset.univ.filter (fun x => ReferenceCorridors.pivotBits out x=true ∨ ReferenceMarkedForest.oldMarks out.reference x=true)

def paid (out : Result) : List (EdgeId out) :=
  let table := NativeOwnerMaxima.maxima out
  (List.finRange out.reference.index.size).filterMap (fun x =>
    if old out x<ReferenceGateRadii.radius out x then table.get x else none)

def names (out : Result) : List (EdgeId out) :=
  let bits := MSTTreeBuilder.flagIds _ (paid out)
  (List.finRange _).filter bits.get

theorem pays (out : Result) (i : EdgeId out) :
    i∈names out ↔ ∃x : Host out,old out x<ReferenceGateRadii.radius out x ∧ (NativeOwnerMaxima.maxima out).get x=some i := by
  have flag : i∈names out ↔ i∈paid out := by
    simp only [names,List.mem_filter,List.mem_finRange,true_and]
    exact MSTTreeBuilder.flagged _ _
  rw [flag]
  constructor
  · intro h
    obtain ⟨x,_,assign⟩ := List.mem_filterMap.mp h
    split at assign
    · exact ⟨x,by assumption,assign⟩
    · contradiction
  · rintro ⟨x,heavy,assign⟩
    exact List.mem_filterMap.mpr ⟨x,List.mem_finRange _,by simpa only [ite_eq_left heavy] using assign⟩

abbrev Spokes (out : Result) := ∀x : Host out,∃o : Host out,ReferenceMarkedForest.oldMarks out.reference o=true ∧
  OriginalWalk out.reference.graph x o (old out x)

set_option maxHeartbeats 1200000 in
theorem identified (out : Result) (spokes : Spokes out) {x : Host out} (heavy : old out x<ReferenceGateRadii.radius out x) :
    ∃i∈names out,(NativeOwnerMaxima.maxima out).get x=some i ∧ ((red out).get i).weight=ReferenceGateRadii.radius out x ∧
      (key out i : WithBot (ℝ≥0 ×ₗ EdgeId out))∈NativeTerminalBottlenecks.names (d out) (terminals out) := by
  obtain ⟨i,a,stored,pivot,weight,arm⟩ := heavyweight out (zero_le.trans_lt heavy)
  obtain ⟨o,oldMark,cheap⟩ := spokes x
  have small : (d out).value x o < (key out i : WithBot (ℝ≥0 ×ₗ EdgeId out)) := NativeNamedMinimax.strict (graph out) (ids out) (ReferenceMarkedForest.union_spans out.first out.connected) (cheap_walk out cheap (weight.symm ▸ heavy))
  have back : (d out).value x a=(key out i : WithBot (ℝ≥0 ×ₗ EdgeId out)) := ((d out).symm x a).trans arm
  have across : (d out).value o a=(key out i : WithBot (ℝ≥0 ×ₗ EdgeId out)) :=
    (NativeTerminalBottlenecks.transfer (d out) (x:=x) (a:=o) (b:=a) (small.trans_eq back.symm)).trans back
  exact ⟨i,(pays out i).mpr ⟨x,heavy,stored⟩,stored,weight,(NativeTerminalBottlenecks.member _ _ _).mpr
    ⟨WithBot.coe_ne_bot,o,Finset.mem_filter.mpr ⟨Finset.mem_univ _,Or.inr oldMark⟩,a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,Or.inl pivot⟩,across⟩⟩

theorem count (out : Result) (spokes : Spokes out) : (names out).length≤(terminals out).card-1 := by
  let weight (i : EdgeId out) : WithBot (ℝ≥0 ×ₗ EdgeId out) := key out i
  have toSpec (i : EdgeId out) (member : i∈(names out).toFinset) : weight i∈NativeTerminalBottlenecks.names (d out) (terminals out) := by
    obtain ⟨x,heavy,stored⟩ := (pays out i).mp (List.mem_toFinset.mp member)
    obtain ⟨j,_,other,_,cert⟩ := identified out spokes heavy
    exact (Option.some.inj (other.symm.trans stored)) ▸ cert
  have distinct : Function.Injective weight := fun _ _ same => (graph out).unique (WithBot.coe_injective same)
  have once : (names out).Nodup := (List.nodup_finRange _).filter _
  rw [←List.toFinset_card_of_nodup once]
  exact (Finset.card_le_card_of_injOn weight toSpec distinct.injOn).trans (NativeTerminalBottlenecks.count _ _)

end UndirectedSSSP.NativeCoarseNames
