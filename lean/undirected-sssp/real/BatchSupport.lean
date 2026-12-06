import SupportNames

/-! Deterministic support evolution. All classes of one matching batch read
the same support snapshot. Every successful or spanned request keeps a
physical route into all later snapshots. -/
namespace UndirectedSSSP.BatchSupport
open scoped NNReal
open Finset
open OriginalSSSP (Edges)
open OriginalOutput (OriginalWalk)
open SupportNames (Band Geometry)
variable {n m : Nat}

structure Class (n m : Nat) where
  requests : List (Fin m)
  band : Band
  octave : ℝ≥0
  images : Finset (Fin n)

noncomputable def failed (es : Edges n m) (ids : List (Fin m)) (top : Nat)
    (P : ℝ≥0) (c : Class n m) :=
  (c.requests.filter (fun i => decide (P*(es.get i).weight <
    SupportNames.estimate es ids c.band.threshold c.band.bottom top (es.get i).left (es.get i).right))).toFinset

noncomputable def newIds (es : Edges n m) (core : Finset (Fin m)) (ids : List (Fin m))
    (top : Nat) (P : ℝ≥0) (c : Class n m) :=
  PhysicalSpanner.selected es core (failed es ids top P c) c.band.threshold c.images

/-- Preserve the order of the input handles in each class. -/
noncomputable def insertions (es : Edges n m) (core : Finset (Fin m)) (ids : List (Fin m))
    (top : Nat) (P : ℝ≥0) (batch : List (Class n m)) :=
  batch.flatMap fun c => c.requests.filter (fun e => decide (e∈newIds es core ids top P c))

noncomputable def next (es : Edges n m) (core : Finset (Fin m)) (ids : List (Fin m))
    (top : Nat) (P : ℝ≥0) (batch : List (Class n m)) :=
  insertions es core ids top P batch ++ ids

def Fee (c : Class n m) := 6*(c.images.card.log2+1)+1

structure Good (es : Edges n m) (core : Finset (Fin m)) (top : Nat) (P : ℝ≥0) (c : Class n m) : Prop where
  band : ∀ i∈c.requests, Geometry es core c.band top i
  low : ∀ i∈c.requests, c.octave≤(es.get i).weight
  high : ∀ i∈c.requests, (es.get i).weight≤2*c.octave
  contraction : n*c.band.threshold≤c.octave
  ends : ∀ i∈c.requests,
    PhysicalSpanner.left es (PhysicalSpanner.group es core c.band.threshold) i ∈ c.images ∧
    PhysicalSpanner.right es (PhysicalSpanner.group es core c.band.threshold) i ∈ c.images
  cutoff : (Fee c:ℝ≥0)≤P

def Routed (es : Edges n m) (ids : List (Fin m)) (P : ℝ≥0) (i : Fin m) :=
  ∃ w, OriginalWalk (PhysicalSpanner.mask es ids.toFinset) (es.get i).left (es.get i).right w ∧ w≤P*(es.get i).weight

theorem bigger (es : Edges n m) {ids later : List (Fin m)} (h : ids.toFinset⊆later.toFinset)
    {P i} (r : Routed es ids P i) : Routed es later P i := by
  obtain ⟨w,walk,cut⟩ := r
  exact ⟨w,SupportNames.extend es h walk,cut⟩

theorem next_keeps (es : Edges n m) (core : Finset (Fin m)) (ids : List (Fin m))
    (top : Nat) (P : ℝ≥0) (batch : List (Class n m)) :
    ids.toFinset ⊆ (next es core ids top P batch).toFinset := by simp [next]

theorem added (es : Edges n m) (core : Finset (Fin m)) (ids : List (Fin m))
    (top : Nat) (P : ℝ≥0) {batch : List (Class n m)} {c : Class n m} (inBatch : c∈batch) :
    newIds es core ids top P c ⊆ (next es core ids top P batch).toFinset := by
  intro i h
  apply List.mem_toFinset.mpr
  apply List.mem_append_left
  have sub := (BallSpanner.build_spec (failed es ids top P c)
    (PhysicalSpanner.left es (PhysicalSpanner.group es core c.band.threshold))
    (PhysicalSpanner.right es (PhysicalSpanner.group es core c.band.threshold)) c.images).1 h
  exact List.mem_flatMap.mpr ⟨c,inBatch,List.mem_filter.mpr
    ⟨(List.mem_filter.mp (List.mem_toFinset.mp sub)).1,decide_eq_true h⟩⟩

theorem tested (es : Edges n m) {core : Finset (Fin m)} {ids : List (Fin m)}
    (keeps : core⊆ids.toFinset) {top : Nat} {P : ℝ≥0} {batch : List (Class n m)} {c : Class n m}
    (item : c∈batch) (g : Good es core top P c) (i : Fin m) (hi : i∈c.requests) :
    Routed es (next es core ids top P batch) P i := by
  let fails := failed es ids top P c
  have sub {e} (h : e∈fails) : e∈c.requests := (List.mem_filter.mp (List.mem_toFinset.mp h)).1
  by_cases hf : i∈fails
  · obtain ⟨_,_,covers⟩ := PhysicalSpanner.octave es core fails c.images g.contraction (fun e h => g.high e (sub h))
    obtain ⟨w,walk,bound⟩ := covers i (mem_filter.mpr ⟨hf,g.ends i hi⟩)
    have keep : core∪newIds es core ids top P c ⊆ (next es core ids top P batch).toFinset :=
      union_subset (keeps.trans (next_keeps ..)) (added _ _ _ _ _ item)
    exact ⟨w,SupportNames.extend es keep walk,bound.trans (mul_le_mul' g.cutoff (g.low i hi))⟩
  · have ok : SupportNames.estimate es ids c.band.threshold c.band.bottom top (es.get i).left (es.get i).right≤
        P*(es.get i).weight := by
      by_contra! bad
      exact hf (List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hi,decide_eq_true bad⟩))
    obtain ⟨w,walk,low,_⟩ := SupportNames.band_spec es ids keeps (g.band i hi)
    exact bigger es (next_keeps ..) ⟨w,walk,low.trans ok⟩

noncomputable def run (es : Edges n m) (core : Finset (Fin m)) (top : Nat) (P : ℝ≥0)
    (ids : List (Fin m)) (batches : List (List (Class n m))) :=
  batches.foldl (fun past batch => next es core past top P batch) ids

theorem run_spec (es : Edges n m) {core : Finset (Fin m)} {ids : List (Fin m)}
    (keeps : core⊆ids.toFinset) {top : Nat} {P : ℝ≥0} (batches : List (List (Class n m)))
    (good : ∀ batch∈batches, ∀ c∈batch, Good es core top P c) :
    let final := run es core top P ids batches
    ids.toFinset⊆final.toFinset ∧ ∀ batch∈batches, ∀ c∈batch, ∀ i∈c.requests, Routed es final P i := by
  induction batches generalizing ids with
  | nil => simp [run]
  | cons batch rest ih =>
    let mid := next es core ids top P batch
    have keepsMid : ids.toFinset⊆mid.toFinset := next_keeps ..
    obtain ⟨retained,done⟩ := ih (keeps.trans keepsMid) (fun b hb => good b (List.mem_cons_of_mem _ hb))
    refine ⟨keepsMid.trans retained,?_⟩
    intro f hf c hc i hin
    rcases List.mem_cons.mp hf with rfl | tail
    · exact bigger es retained (tested es keeps hc (good _ (List.mem_cons_self ..) _ hc) i hin)
    · exact done f tail c hc i hin

theorem named_support (es : Edges n m) {k : Nat} (initial : List (Fin m)) (Bs : Fin k → Band)
    (b : Fin m → Fin k) (top : Nat) (P : ℝ≥0) (batches : List (List (Class n m)))
    (geometry : ∀ i, Geometry es initial.toFinset (Bs (b i)) top i)
    (good : ∀ batch∈batches, ∀ c∈batch, Good es initial.toFinset top P c)
    (covered : ∀ i, ∃ batch∈batches, ∃ c∈batch, i∈c.requests) (i : Fin m) :
    let final := run es initial.toFinset top P initial batches
    let address := SupportNames.slot es final Bs top b
    let table := SupportNames.table (fun j => (es.get j).weight) address
    ∃ j w, table.get (address i)=some j ∧ (es.get j).weight≤(es.get i).weight ∧
      OriginalWalk (PhysicalSpanner.mask es final.toFinset) (es.get i).left (es.get i).right w ∧
      w≤4*SupportNames.degreeFactor es final (Bs (b i)) top*(P*(es.get j).weight) := by
  obtain ⟨retains,allRoutes⟩ := run_spec es (ids := initial) (Subset.rfl) batches good
  apply SupportNames.named es _ Bs top b retains geometry P _ i
  intro j
  obtain ⟨batch,inSet,c,hc,hj⟩ := covered j
  exact allRoutes batch inSet c hc j hj

theorem insertions_length (es : Edges n m) (core : Finset (Fin m)) (ids : List (Fin m))
    (top : Nat) (P : ℝ≥0) (batch : List (Class n m)) (unique : ∀ c∈batch, c.requests.Nodup) :
    (insertions es core ids top P batch).length ≤ 2*(batch.map (fun c => c.images.card)).sum := by
  induction batch with
  | nil => simp [insertions]
  | cons c rest ih =>
    let saved := newIds es core ids top P c
    let xs := c.requests.filter (fun i => decide (i∈saved))
    have ndup : xs.Nodup := (unique _ (List.mem_cons_self ..)).filter _
    have subset : xs.toFinset⊆saved := by
      intro x hx
      exact of_decide_eq_true (List.mem_filter.mp (List.mem_toFinset.mp hx)).2
    have size : xs.length≤2*c.images.card := calc
      _ = xs.toFinset.card := (List.toFinset_card_of_nodup ndup).symm
      _ ≤ saved.card := card_le_card subset
      _ ≤ _ := (BallSpanner.build_spec (failed es ids top P c)
        (PhysicalSpanner.left es (PhysicalSpanner.group es core c.band.threshold))
        (PhysicalSpanner.right es (PhysicalSpanner.group es core c.band.threshold)) c.images).2.1
    have after := ih (fun d hd => unique d (List.mem_cons_of_mem _ hd))
    change (xs++insertions es core ids top P rest).length≤2*(c.images.card+(rest.map _).sum)
    rw [List.length_append,Nat.mul_add]
    exact Nat.add_le_add size after

theorem final_length (es : Edges n m) (core : Finset (Fin m)) (top : Nat) (P : ℝ≥0)
    (ids : List (Fin m)) (batches : List (List (Class n m)))
    (unique : ∀ b∈batches, ∀ c∈b, c.requests.Nodup) :
    (run es core top P ids batches).length≤ids.length+2*((batches.flatten.map (fun c => c.images.card)).sum) := by
  induction batches generalizing ids with
  | nil => simp [run]
  | cons b rest ih =>
    have bonus := insertions_length es core ids top P b (unique b (List.mem_cons_self ..))
    have grand := ih (next es core ids top P b) (fun a ha => unique a (List.mem_cons_of_mem _ ha))
    simp only [next,List.length_append] at grand
    simp only [run,List.foldl_cons,List.flatten_cons,List.map_append,List.sum_append,Nat.mul_add]
    change (run es core top P (insertions es core ids top P b ++ ids) rest).length≤_
    omega

end UndirectedSSSP.BatchSupport
