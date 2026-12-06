import ReferenceMarkedForest

/-! The fine owner traversal carries each route's sum, maximum, and depth.
Tentative arrivals are discarded at already visited physical sites. -/

noncomputable section

namespace UndirectedSSSP.ReferenceFineMetrics

open scoped NNReal
open OriginalOutput (Edge Incident OriginalWalk)
open Discovery (Record)

variable {n m : Nat}

structure Entry (n m : Nat) where
  item : HardHosts.Item n m
  length : ℝ≥0
  radius : ℝ≥0

def seed (item : HardHosts.Item n m) : Entry n m := ⟨item,0,0⟩

def child (E : OriginalSSSP.Edges n m) (p : Entry n m) (v : Fin n) (id : Fin m) : Entry n m :=
  ⟨⟨⟨v,some (p.item.record.site,id),p.item.record.depth+1⟩,p.item.host⟩,
    p.length + (E.get id).weight,max p.radius (E.get id).weight⟩

def children (E : OriginalSSSP.Edges n m) (adj : HardHosts.Rows n m) (p : Entry n m) :=
  (adj p.item.record.site).map (fun (v,id) => child E p v id)

def run (E : OriginalSSSP.Edges n m) (adj : HardHosts.Rows n m) :
    Nat → Vector Bool n → List (Entry n m) → List (Entry n m)
  | 0, _, _ => []
  | _+1, _, [] => []
  | fuel+1, seen, p::pending =>
    let x := p.item.record.site
    if seen.get x then run E adj fuel seen pending
    else p :: run E adj fuel (seen.set x.val true x.isLt) (children E adj p ++ pending)

theorem run_items (E : OriginalSSSP.Edges n m) (adj : HardHosts.Rows n m)
    (fuel : Nat) (seen : Vector Bool n) (pending : List (Entry n m)) :
    (run E adj fuel seen pending).map Entry.item =
      (HardHosts.runFor adj fuel seen (pending.map Entry.item)).items := by
  induction fuel generalizing pending seen with
  | zero => rfl
  | succ fuel ih =>
    cases pending with
    | nil => rfl
    | cons p rest =>
      cases gone : seen.get p.item.record.site
      · have next : (children E adj p).map Entry.item =
          (Discovery.children adj p.item.record).map (fun r => ⟨r,p.item.host⟩) := by
          simp [children,Discovery.children,List.map_map,Function.comp_def,child]
        have aligned := ih (seen.set p.item.record.site.val true p.item.record.site.isLt) (children E adj p ++ rest)
        rw [List.map_append,next] at aligned
        simp only [run,HardHosts.runFor,gone,Bool.false_eq_true,ite_false,List.map_cons]
        exact congrArg (p.item :: ·) aligned
      · simpa [run,HardHosts.runFor,gone] using ih seen rest

/-- The route is stored only as a certificate. The executable entry holds
the two numerical summaries and the original parent ID. -/
inductive Trail (E : OriginalSSSP.Edges n m) (ids : List (Fin m)) (mark : Fin n → Bool) :
    Entry n m → List (Fin n) → List (Fin m) → Prop
  | root (x : Fin n) (marked : mark x=true) : Trail E ids mark (seed ⟨⟨x,none,0⟩,x⟩) [x] []
  | step {p : Entry n m} {vs edges : List _} {x id}
      (before : Trail E ids mark p vs edges)
      (incident : Incident (OriginalSSSP.Graph E) id p.item.record.site (E.get id).weight x)
      (kept : id∈ids) (ordinary : mark x=false) :
      Trail E ids mark (child E p x id) (x::vs) (id::edges)

theorem Trail.head {E : OriginalSSSP.Edges n m} {ids : List (Fin m)} {mark : Fin n → Bool}
    {e : Entry n m} {vs edges} (trail : Trail E ids mark e vs edges) :
    ∃ tail, vs = e.item.record.site::tail := by
  cases trail <;> exact ⟨_,rfl⟩

theorem Trail.walk {E : OriginalSSSP.Edges n m} {ids : List (Fin m)} {mark : Fin n → Bool}
    {e : Entry n m} {vs edges} (trail : Trail E ids mark e vs edges) :
    OriginalWalk (OriginalSSSP.Graph E) e.item.host e.item.record.site e.length := by
  induction trail with
  | root => exact .nil
  | step _ row _ _ ih => exact .snoc ih row trivial

theorem Trail.depth {E : OriginalSSSP.Edges n m} {ids : List (Fin m)} {mark : Fin n → Bool}
    {e : Entry n m} {vs edges} (trail : Trail E ids mark e vs edges) :
    edges.length = e.item.record.depth ∧ vs.length = e.item.record.depth+1 := by
  induction trail with
  | root => exact ⟨rfl,rfl⟩
  | step _ _ _ _ ih =>
    simp only [child,List.length_cons]
    omega

theorem Trail.length_le {E : OriginalSSSP.Edges n m} {ids : List (Fin m)} {mark : Fin n → Bool}
    {e : Entry n m} {vs edges} (trail : Trail E ids mark e vs edges) :
    e.length ≤ e.item.record.depth * e.radius := by
  induction trail with
  | root => simp [seed]
  | @step p vs edges x id _ _ _ _ ih =>
    let w := (E.get id).weight
    change p.length+w ≤ (p.item.record.depth+1 : ℕ) * max p.radius w
    have h1 := mul_le_mul_of_nonneg_left (le_max_left p.radius w) (show 0≤(p.item.record.depth : ℝ≥0) from zero_le)
    calc
      p.length+w ≤ (p.item.record.depth : ℝ≥0) * max p.radius w + max p.radius w :=
        add_le_add (ih.trans h1) (le_max_right _ _)
      _ = _ := by push_cast; ring

private def Pending (E : OriginalSSSP.Edges n m) (ids : List (Fin m)) (mark : Fin n → Bool)
    (seen : Vector Bool n) (p : Entry n m) : Prop :=
  ∃ ancestors edges, Trail E ids mark p (p.item.record.site :: ancestors) edges ∧ ancestors.Nodup ∧
    ∀ x∈ancestors, seen.get x=true

theorem run_trail (E : OriginalSSSP.Edges n m) (ids : List (Fin m)) (mark : Fin n → Bool)
    (fuel : Nat) (seen : Vector Bool n) (pending : List (Entry n m))
    (good : ∀ p∈pending, Pending E ids mark seen p) :
    ∀ r ∈ run E (ReferenceMarkedForest.selectedRows E ids mark) fuel seen pending,
      ∃ vs edges, Trail E ids mark r vs edges ∧ vs.Nodup := by
  induction fuel generalizing pending seen with
  | zero => simp [run]
  | succ fuel ih =>
    cases pending with
    | nil => simp [run]
    | cons p rest =>
      rw [run]
      split
      · exact ih seen rest (fun x h => good x (List.mem_cons_of_mem _ h))
      · rename_i fresh
        let x := p.item.record.site
        let visited := seen.set x.val true x.isLt
        obtain ⟨ancestors,edges,trace,unique,prior⟩ := good p List.mem_cons_self
        have noRepeat : (x::ancestors).Nodup := by
          exact List.nodup_cons.mpr ⟨fun h => fresh (prior _ h),unique⟩
        have persists (z : Fin n) (earlier : seen.get z=true) : visited.get z=true := by
          by_cases eq : z=x
          · subst z
            exact Vector.getElem_set_self x.isLt
          · have read : visited.get z = seen.get z :=
              Vector.getElem_set_ne x.isLt z.isLt (fun h => eq (Fin.ext h.symm))
            rw [read,earlier]
        intro r found
        rcases List.mem_cons.mp found with rfl | later
        · exact ⟨x::ancestors,edges,trace,noRepeat⟩
        · apply ih visited _ _ r later
          intro next pending
          rcases List.mem_append.mp pending with new | old
          · obtain ⟨⟨y,id⟩,row,rfl⟩ := List.mem_map.mp new
            obtain ⟨incident,kept,unmarked⟩ :=
              (ReferenceMarkedForest.selected_row E ids mark x y id).mp row
            refine ⟨x::ancestors,id::edges,.step trace incident kept unmarked,noRepeat,?_⟩
            intro v h
            rcases List.mem_cons.mp h with rfl | earlier
            · exact Vector.getElem_set_self x.isLt
            · exact persists v (prior v earlier)
          · obtain ⟨vs,ds,cert,unique,history⟩ := good next (List.mem_cons_of_mem _ old)
            exact ⟨vs,ds,cert,unique,fun v h => persists v (history v h)⟩

def trace (E : OriginalSSSP.Edges n m) (ids : List (Fin m)) (mark : Fin n → Bool) : List (Entry n m) :=
  run E (ReferenceMarkedForest.selectedRows E ids mark) (n+2*m) (Vector.replicate n false)
    ((HardHosts.seeds mark).map seed)

theorem trace_projects (E : OriginalSSSP.Edges n m) (ids : List (Fin m)) (mark : Fin n → Bool) :
    (trace E ids mark).map Entry.item = (ReferenceMarkedForest.recover E ids mark).items := by
  unfold trace ReferenceMarkedForest.recover
  rw [run_items,List.map_map]
  simp [Function.comp_def,seed]

theorem trace_metrics (E : OriginalSSSP.Edges n m) (ids : List (Fin m)) (mark : Fin n → Bool)
    {r : Entry n m} (found : r ∈ trace E ids mark) :
    ∃ vs edges, Trail E ids mark r vs edges ∧ vs.Nodup := by
  apply run_trail E ids mark _ _ _ _ r found
  intro p member
  obtain ⟨item,source,rfl⟩ := List.mem_map.mp member
  unfold HardHosts.seeds at source
  obtain ⟨x,listed,rfl⟩ := List.mem_map.mp source
  exact ⟨[],[],.root x (List.mem_filter.mp listed).2,List.nodup_nil,by simp⟩


theorem Trail.marked {E : OriginalSSSP.Edges n m} {ids : List (Fin m)} {mark : Fin n → Bool}
    {e : Entry n m} {vs edges} (trail : Trail E ids mark e vs edges) :
    mark e.item.host=true := by
  induction trail with
  | root _ marked => exact marked
  | step _ _ _ _ ih => exact ih

theorem Trail.in_owner {E : OriginalSSSP.Edges n m} {ids : List (Fin m)} {mark : Fin n → Bool}
    {e : Entry n m} {vs edges} (trail : Trail E ids mark e vs edges) {x : Fin n}
    (here : x∈vs) (hit : mark x=true) : x=e.item.host := by
  induction trail with
  | root => exact List.mem_singleton.mp here
  | step _ _ _ ordinary ih =>
    rcases List.mem_cons.mp here with rfl | prior
    · rw [ordinary] at hit
      contradiction
    · exact ih prior

theorem Trail.all_edges {E : OriginalSSSP.Edges n m} {ids : List (Fin m)} {mark : Fin n → Bool}
    {r : Entry n m} {vs edges} (trail : Trail E ids mark r vs edges)
    {id : Fin m} (used : id∈edges) : id∈ids ∧ (E.get id).weight≤r.radius := by
  induction trail with
  | root => contradiction
  | step _ _ kept _ ih =>
    rcases List.mem_cons.mp used with rfl | earlier
    · exact ⟨kept,le_max_right _ _⟩
    · obtain ⟨retained,bound⟩ := ih earlier
      exact ⟨retained,bound.trans (le_max_left _ _)⟩

theorem Trail.radius_le {E : OriginalSSSP.Edges n m} {ids : List (Fin m)} {mark : Fin n → Bool}
    {r : Entry n m} {vs edges} (trail : Trail E ids mark r vs edges)
    {bound : ℝ≥0} (witness : ∀ id∈edges, (E.get id).weight≤bound) : r.radius≤bound := by
  induction trail with
  | root => exact zero_le
  | step _ _ _ _ ih =>
    exact max_le (ih (fun id h => witness id (List.mem_cons_of_mem _ h))) (witness _ List.mem_cons_self)

private def writeSlots (rows : List (Entry n m)) : Vector (Option (Entry n m)) n :=
  rows.foldr (fun row table => table.set row.item.record.site.val (some row) row.item.record.site.isLt)
    (Vector.replicate n none)

private theorem saved_at (rows : List (Entry n m)) (x : Fin n) :
    (writeSlots rows).get x = rows.find? (fun row => row.item.record.site == x) := by
  induction rows with
  | nil => exact Vector.getElem_replicate x.isLt
  | cons row rest ih =>
    by_cases same : row.item.record.site=x
    · have hit : (writeSlots (row::rest)).get x=some row := by
        rw [← same]
        exact Vector.getElem_set_self row.item.record.site.isLt
      simp [hit,same]
    · have apart : (writeSlots (row::rest)).get x=(writeSlots rest).get x :=
        Vector.getElem_set_ne row.item.record.site.isLt x.isLt (fun h => same (Fin.ext h))
      simp [apart,ih,same]

def table (E : OriginalSSSP.Edges n m) (ids : List (Fin m)) (mark : Fin n → Bool) :
    Vector (Option (Entry n m)) n :=
  writeSlots (trace E ids mark)

theorem table_read {E : OriginalSSSP.Edges n m} {ids : List (Fin m)} {mark : Fin n → Bool}
    {x : Fin n} {row : Entry n m} (read : (table E ids mark).get x=some row) :
    row ∈ trace E ids mark ∧ row.item.record.site=x ∧
      ∃ vs edges, Trail E ids mark row vs edges ∧ vs.Nodup := by
  change (writeSlots _).get x=some row at read
  rw [saved_at] at read
  have found := List.mem_of_find?_eq_some read
  have site := beq_iff_eq.mp (List.find?_some (p := fun (row : Entry n m) => row.item.record.site == x) read)
  exact ⟨found,site,trace_metrics E ids mark found⟩

theorem table_complete (E : OriginalSSSP.Edges n m) (ids : List (Fin m)) (mark : Fin n → Bool)
    (reaches : ∀ x, ∃ r, mark r=true ∧ TruncatedPrim.Walk (ReferenceMarkedForest.graph E) ids x r)
    (x : Fin n) : ∃ row, (table E ids mark).get x=some row := by
  obtain ⟨item,member,site⟩ := ReferenceMarkedForest.recovery_complete E ids mark reaches x
  rw [← trace_projects] at member
  obtain ⟨row,found,rfl⟩ := List.mem_map.mp member
  have sought := (List.find?_isSome (p := fun (row : Entry n m) => row.item.record.site == x)).mpr
    ⟨row,found,beq_iff_eq.mpr site⟩
  change ∃ row, (writeSlots _).get x=some row
  rw [saved_at]
  cases result : (trace E ids mark).find? (fun row => row.item.record.site == x) with
  | none => simp [result] at sought
  | some row => exact ⟨row,rfl⟩

end UndirectedSSSP.ReferenceFineMetrics
