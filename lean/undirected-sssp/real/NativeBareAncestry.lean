import NativeBareComponents

/-! The parent of each positive bare DFS entry has its own actual
dense-table slot. Its sum, depth and bottleneck are the numbers read
while the child was emitted. These equalities localize a shared dyadic
boundary to an actual vertex of the same comparison component. -/
noncomputable section
namespace UndirectedSSSP.NativeBareAncestry

open scoped NNReal
open OriginalSSSP (Edges)
open ReferenceFineMetrics (Entry child trace run)
open ReferenceMarkedForest (selectedRows)
open LocalArms (Uses)
variable {n m : Nat}

private def Pred (E : Edges n m) (rows : HardHosts.Rows n m) (all : List (Entry n m)) (r : Entry n m) : Prop :=
  r.length=0 ∨ ∃ u∈all,∃ i,(r.item.record.site,i)∈rows u.item.record.site ∧ r=child E u r.item.record.site i

private theorem parents (E : Edges n m) (rows : HardHosts.Rows n m) (all : List (Entry n m))
    (fuel : Nat) (seen : Vector Bool n) (todo : List (Entry n m))
    (sub : ∀ r∈run E rows fuel seen todo,r∈all)
    (good : ∀ r∈todo,Pred E rows all r) : ∀r∈run E rows fuel seen todo,Pred E rows all r := by
  induction fuel generalizing seen todo with
  | zero => simp [run]
  | succ f ih =>
    cases todo with
    | nil => simp [run]
    | cons x xs =>
      rw [run] at sub ⊢
      cases gone : seen.get x.item.record.site <;> simp only [gone,Bool.false_eq_true,ite_false,ite_true] at sub ⊢
      · intro r hr
        rcases List.mem_cons.mp hr with rfl|tail
        · exact good _ List.mem_cons_self
        · apply ih _ _ (fun z mem => sub z (List.mem_cons_of_mem _ mem)) ?_ r tail
          intro y mem
          rcases List.mem_append.mp mem with next|earlier
          · obtain ⟨⟨v,i⟩,raw,rfl⟩ := List.mem_map.mp next
            exact .inr ⟨x,sub x List.mem_cons_self,i,raw,rfl⟩
          · exact good y (List.mem_cons_of_mem _ earlier)
      · exact ih seen xs sub (fun r mem => good r (List.mem_cons_of_mem _ mem))

theorem predecessors (E : Edges n m) (ids : List (Fin m)) (mark : Fin n → Bool) (r : Entry n m)
    (found : r∈trace E ids mark) : r.length=0 ∨ ∃u∈trace E ids mark,∃i∈ids,
      Uses E u.item.record.site i r.item.record.site ∧ r=child E u r.item.record.site i := by
  have all := parents E (selectedRows E ids mark) (trace E ids mark) (n+2*m) (Vector.replicate n false)
    ((HardHosts.seeds mark).map ReferenceFineMetrics.seed) (fun _ h => h) (by
    rintro _ h
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp h
    exact .inl rfl) r found
  rcases all with empty|⟨prior,h,i,raw,eq⟩
  · exact .inl empty
  · obtain ⟨inc,keep,_⟩ := (ReferenceMarkedForest.selected_row E ids mark _ _ i).mp raw
    exact .inr ⟨prior,h,i,keep,inc,eq⟩

private theorem nodup (E : Edges n m) (ids : List (Fin m)) (mark : Fin n → Bool) :
    ((trace E ids mark).map (fun v => v.item.record.site)).Nodup := by
  have eq : (trace E ids mark).map (fun v => v.item.record.site)=
      (((trace E ids mark).map Entry.item).map HardHosts.Item.record).map Discovery.Record.site := by
    simp only [List.map_map,Function.comp_def]
  rw [eq,ReferenceFineMetrics.trace_projects,ReferenceMarkedForest.recovery_projects]
  exact Discovery.unique _ _ _

variable {k : Nat} {s : Fin n} {es : OriginalMarks.Original n m}
    {p : OriginalMarks.Prepared es s k} {g : HardeningPipeline.Geometry es p}
    {included : ∀ v,OriginalMarks.selected p v=true → g.stage.hard.get v=true}
variable (out : ReferencePivots.Result g included) (eta : ℝ≥0) (positive : ∀ i,0<(es i).cost) (limit : Nat) (nonzero : 0<limit)
set_option quotPrecheck false
local notation "F" => ReferenceFineScales.fine out eta positive limit nonzero
local notation "Q" => (ReferenceFinePhysical.index out eta positive limit nonzero).size
local notation "bare" => (F).bare
local notation "rad" => NativeBarePriceEdges.radius out eta positive limit nonzero
local notation "len" => NativeBarePriceEdges.length out eta positive limit nonzero
local notation "data" => NativeBarePriceEdges.data out eta positive limit nonzero
local notation "kept" => NativeBareCorridors.handles out eta positive limit nonzero
local notation "marks" => NativeBareMetrics.seeds out eta positive limit nonzero
local notation "comp" => NativeBareComponents.comparisonAt out eta positive limit nonzero

private theorem stored (x : Fin Q) : (data).get x∈trace bare kept marks ∧ ((data).get x).item.record.site=x := by
  have h := NativeBarePriceEdges.read out eta positive limit nonzero x
  rw [NativeBareMetrics.table_eq] at h
  have facts := ReferenceFineMetrics.table_read h
  exact ⟨facts.1,facts.2.1⟩

theorem parent (x : Fin Q) (nz : len x≠0) : ∃u : Fin Q, ∃i∈kept,
    Uses bare u i x ∧ ((data).get u).item.record.depth+1=((data).get x).item.record.depth ∧
    len x=len u+((bare).get i).weight ∧ rad x=max (rad u) ((bare).get i).weight := by
  obtain ⟨h,atX⟩ := stored out eta positive limit nonzero x
  obtain ⟨p,found,i,keep,inc,eq⟩ := (predecessors bare kept marks _ h).resolve_left nz
  let u := p.item.record.site
  obtain ⟨other,atU⟩ := stored out eta positive limit nonzero u
  have same : (data).get u=p := List.inj_on_of_nodup_map (nodup bare kept marks) other found atU
  refine ⟨u,i,keep,atX ▸ inc,?_,?_,?_⟩
  · rw [same,eq]; rfl
  · change ((data).get x).length=((data).get u).length+_
    rw [same,eq]; rfl
  · change ((data).get x).radius=max ((data).get u).radius _
    rw [same,eq]; rfl

/-- If a numerical level lies inside a vertex's expanded interval, move
up the actual tree to the first length that crosses it. A fixed vertex
can result from at most five consecutive doubling levels. -/
theorem localize (x : Fin Q) (b : ℝ≥0) (pos : 0<b) (floor : rad x≤16*b) (ceil : b≤len x) :
    ∃y : Fin Q,comp y=comp x ∧ b≤len y ∧ len y<17*b := by
  generalize eqDepth : ((data).get x).item.record.depth = fuel
  induction fuel using Nat.strong_induction_on generalizing x with
  | ind fuel ih =>
    obtain ⟨u,i,_,edge,dep,total,scale⟩ := parent out eta positive limit nonzero x (ne_of_gt (pos.trans_le ceil))
    by_cases previous : b≤len u
    · have floorU : rad u≤16*b := (le_max_left _ _).trans (scale ▸ floor)
      obtain ⟨y,cc,lo,hi⟩ := ih ((data).get u).item.record.depth (by omega) u floorU previous rfl
      have near : NativeBareComponents.Comparison out eta positive limit nonzero u x := by
        have monotone : rad u≤len u := (NativeBarePriceEdges.span out eta positive limit nonzero u).1
        have left : len u≤len x := total ▸ le_add_of_nonneg_right zero_le
        exact ⟨(monotone.trans left).trans (le_mul_of_one_le_left' (by norm_num)),floor.trans (mul_le_mul_of_nonneg_left previous (by norm_num))⟩
      exact ⟨y,cc.trans ((NativeBareComponents.comparison_exact out eta positive limit nonzero _ _).mpr (.cons ⟨i,edge,near⟩ (.nil _))),lo,hi⟩
    · refine ⟨x,rfl,ceil,?_⟩
      have w : ((bare).get i).weight≤16*b := (le_max_right _ _).trans (scale ▸ floor)
      rw [total]
      calc _ < b+16*b := add_lt_add_of_lt_of_le (lt_of_not_ge previous) w
           _ = _ := by ring


end UndirectedSSSP.NativeBareAncestry
