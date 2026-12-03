import TightTreeRecovery
import HardeningPipeline

/-! Recover an attaining hard host and original incident parent for each
soft radius. The search starts at all hard marks and walks tight edges
outward in the original direct-address rows. -/

namespace UndirectedSSSP.HardHosts

open scoped BigOperators NNReal
open Discovery (Record)
open Hardening (Length)
open OriginalOutput

variable {n m : Nat}

structure Item (n m : Nat) where
  record : Record (Fin n) (Fin m)
  host : Fin n

abbrev Rows (n m : Nat) := Fin n → List (Fin n × Fin m)

private def children (adj : Rows n m) (p : Item n m) : List (Item n m) :=
  (Discovery.children adj p.record).map fun r => ⟨r,p.host⟩

structure Trace (n m : Nat) where
  items : List (Item n m)
  pops : Nat
  scans : Nat

/-- Record the first tight arrival and carry its marked source with it. -/
def runFor (adj : Rows n m) : Nat → Vector Bool n → List (Item n m) → Trace n m
  | 0, _, _ => ⟨[],0,0⟩
  | _+1, _, [] => ⟨[],0,0⟩
  | f+1, seen, p::pending =>
    if seen.get p.record.site then
      let rest := runFor adj f seen pending
      ⟨rest.items,rest.pops+1,rest.scans⟩
    else
      let u := p.record.site
      let row := children adj p
      let rest := runFor adj f (seen.set u.val true u.isLt) (row ++ pending)
      ⟨p :: rest.items,rest.pops+1,row.length + rest.scans⟩

theorem records (adj : Rows n m) (f : Nat) (seen : Vector Bool n) (todo : List (Item n m)) :
    let result := runFor adj f seen todo
    let expected := TightTreeRecovery.runFor adj f seen (todo.map Item.record)
    result.items.map Item.record = expected.records ∧ result.pops = expected.pops ∧
      result.scans = expected.scans := by
  induction f generalizing seen todo with
  | zero => simp [runFor,TightTreeRecovery.runFor]
  | succ f ih =>
    cases todo with
    | nil => simp [runFor,TightTreeRecovery.runFor]
    | cons p later =>
      cases gone : seen.get p.record.site
      · have eq := ih (seen.set p.record.site.val true p.record.site.isLt) (children adj p ++ later)
        simp only [children,List.map_append,List.map_map,Function.comp_def] at eq
        simpa [runFor,TightTreeRecovery.runFor,gone,children,
          Discovery.children,List.map_append,List.map_map,Function.comp_def] using eq
      · have eq := ih seen later
        simpa [runFor,TightTreeRecovery.runFor,gone] using eq

def seeds (hard : Fin n → Bool) : List (Item n m) :=
  ((List.finRange n).filter hard).map fun h => ⟨⟨h,none,0⟩,h⟩

private theorem seeds_length (hard : Fin n → Bool) : (seeds (m := m) hard).length ≤ n := by
  rw [seeds,List.length_map]
  exact (List.length_filter_le _ _).trans_eq List.length_finRange

variable {D : Type*} [Length D] [DecidableEq D]

def tightRows (es : OriginalRows.Input n m D) (radius : Fin n → D) : Rows n m :=
  let rows := OriginalRows.build es
  fun x => (rows.get x).filter fun (y,i) => decide (radius x + (es.get i).weight = radius y)

theorem tight_mem (es : OriginalRows.Input n m D) (radius : Fin n → D) (x y : Fin n)
    (id : Fin m) :
    (y,id) ∈ tightRows es radius x ↔
      Incident (OriginalRows.graph es) id x (es.get id).weight y ∧
      radius x + (es.get id).weight = radius y := by
  unfold tightRows
  rw [List.mem_filter,OriginalRows.incidence]
  simp

def collectTrace (es : OriginalRows.Input n m D) (radius : Fin n → D) (hard : Fin n → Bool) :
    Trace n m :=
  runFor (tightRows es radius) (n+2*m) (Vector.replicate n false) (seeds hard)

def collect (es : OriginalRows.Input n m D) (radius : Fin n → D) (hard : Fin n → Bool) :
    List (Item n m) :=
  (collectTrace es radius hard).items

def IsHost (es : OriginalRows.Input n m D) (radius : Fin n → D) (hard : Fin n → Bool)
    (p : Item n m) : Prop :=
  hard p.host = true ∧ OriginalWalk (OriginalRows.graph es) p.host p.record.site (radius p.record.site)

private theorem extendHost (es : OriginalRows.Input n m D) (radius : Fin n → D)
    (hard : Fin n → Bool) {p q : Item n m}
    (valid : IsHost es radius hard p) (mem : q ∈ children (tightRows es radius) p) :
    IsHost es radius hard q := by
  unfold children Discovery.children at mem
  rw [List.map_map] at mem
  obtain ⟨⟨y,id⟩,edge,rfl⟩ := List.mem_map.mp mem
  obtain ⟨step,cost⟩ := (tight_mem es radius p.record.site y id).mp edge
  exact ⟨valid.1,cost ▸ .snoc valid.2 step trivial⟩

theorem runFor_sound (es : OriginalRows.Input n m D) (radius : Fin n → D)
    (hard : Fin n → Bool) (f : Nat) (seen : Vector Bool n) (todo : List (Item n m))
    (valid : ∀ r ∈ todo, IsHost es radius hard r) :
    ∀ p ∈ (runFor (tightRows es radius) f seen todo).items, IsHost es radius hard p := by
  induction f generalizing todo seen with
  | zero => simp [runFor]
  | succ f ih =>
    cases todo with
    | nil => simp [runFor]
    | cons r rest =>
      simp only [runFor]
      split
      · exact ih _ _ (fun p hp => valid p (List.mem_cons_of_mem _ hp))
      · intro p hp
        have first := valid r List.mem_cons_self
        rcases List.mem_cons.mp hp with rfl | later
        · exact first
        · apply ih _ _ _ p later
          intro q hq
          rcases List.mem_append.mp hq with new | next
          · exact extendHost es radius hard first new
          · exact valid _ (List.mem_cons_of_mem _ next)

theorem collect_sound (es : OriginalRows.Input n m D) (radius : Fin n → D)
    (hard : Fin n → Bool) (zero : ∀ h, hard h = true → radius h = 0)
    (p : Item n m) (mem : p ∈ collect es radius hard) : IsHost es radius hard p := by
  apply runFor_sound es radius hard _ _ _ _ _ mem
  intro r hr
  obtain ⟨h,atH,rfl⟩ := List.mem_map.mp hr
  have hm := (List.mem_filter.mp atH).2
  exact ⟨hm,(zero h hm).symm ▸ .nil⟩

private theorem readyFuel (es : OriginalRows.Input n m D) (radius : Fin n → D)
    (hard : Fin n → Bool) :
    TightTreeRecovery.pendingWork (tightRows es radius) Finset.univ
      ((seeds (m := m) hard).map Item.record) ≤ n+2*m := by
  unfold TightTreeRecovery.pendingWork
  rw [List.length_map]
  apply Nat.add_le_add (seeds_length hard)
  rw [← OriginalRows.row_mass es]
  apply Finset.sum_le_sum
  intro v _
  unfold tightRows
  exact List.length_filter_le _ _

theorem collect_projects (es : OriginalRows.Input n m D) (radius : Fin n → D)
    (hard : Fin n → Bool) :
    (collect es radius hard).map Item.record =
      Discovery.run (tightRows es radius) Finset.univ ((seeds hard).map Item.record) := by
  unfold collect collectTrace
  rw [(records _ _ _ _).1]
  exact (TightTreeRecovery.runFor_spec (tightRows es radius) (n+2*m) (Vector.replicate n false)
    Finset.univ ((seeds hard).map Item.record) (by intro v; change (Vector.replicate n false)[v.val] = false ↔ _; simp)
    (readyFuel es radius hard)).1

theorem collect_counts (es : OriginalRows.Input n m D) (radius : Fin n → D)
    (hard : Fin n → Bool) :
    let run := collectTrace es radius hard
    run.pops ≤ n+2*m ∧ run.scans ≤ 2*m ∧ run.items.length ≤ n := by
  let todo := (seeds (m := m) hard).map Item.record
  let seen := Vector.replicate n false
  let adj := tightRows es radius
  have project := records adj (n+2*m) seen (seeds hard)
  intro run
  have scans := TightTreeRecovery.scans_le adj (n+2*m) seen Finset.univ todo
    (by intro v; change (Vector.replicate n false)[v.val] = false ↔ _; simp)
    (readyFuel es radius hard)
  have rows : (∑ v : Fin n, (adj v).length) ≤ 2*m := by
    rw [← OriginalRows.row_mass es]
    exact Finset.sum_le_sum (fun v _ => List.length_filter_le _ _)
  have nd := Discovery.unique adj Finset.univ todo
  have count := Finset.card_le_card
    (Finset.subset_univ (Discovery.sites (Discovery.run adj Finset.univ todo)).toFinset)
  rw [List.toFinset_card_of_nodup nd] at count
  have length := congrArg List.length (collect_projects es radius hard)
  simp only [List.length_map] at length
  change run.items.length = _ at length
  refine ⟨?_,?_,?_⟩
  · have eq : run.pops = (TightTreeRecovery.runFor adj (n+2*m) seen todo).pops := project.2.1
    rw [eq]
    exact TightTreeRecovery.pops_le adj (n+2*m) seen todo
  · have eq : run.scans = (TightTreeRecovery.runFor adj (n+2*m) seen todo).scans := project.2.2
    rw [eq]
    exact scans.trans rows
  · rw [length]
    simpa [Discovery.sites] using count

theorem discover_tight (es : OriginalRows.Input n m D) (radius : Fin n → D) (hard : Fin n → Bool)
    (h : Fin n) (marked : hard h = true) {x : Fin n}
    (path : Bottleneck.Path (fun u v => ∃ id, (v,id) ∈ tightRows es radius u) h x) :
    ∃ p ∈ collect es radius hard, p.record.site = x := by
  let todo := ((seeds (m := m) hard).map Item.record)
  let found := Discovery.run (tightRows es radius) Finset.univ todo
  have root : h ∈ Discovery.sites found := by
    let r : Record (Fin n) (Fin m) := ⟨h,none,0⟩
    have present : r ∈ todo := by
      unfold todo seeds
      rw [List.map_map]
      exact List.mem_map.mpr ⟨h,List.mem_filter.mpr ⟨List.mem_finRange h,marked⟩,rfl⟩
    exact Discovery.pending (tightRows es radius) Finset.univ todo r present (Finset.mem_univ _)
  have forward {u v : Fin n} (hu : u ∈ Discovery.sites found)
      (step : ∃ id, (v,id) ∈ tightRows es radius u) : v ∈ Discovery.sites found := by
    obtain ⟨id,dart⟩ := step
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hu
    exact Discovery.closed (tightRows es radius) Finset.univ todo p hp v id dart (Finset.mem_univ _)
  have reach_from {u v : Fin n} (path : Bottleneck.Path
      (fun u v => ∃ id, (v,id) ∈ tightRows es radius u) u v) :
      u ∈ Discovery.sites found → v ∈ Discovery.sites found := by
    induction path with
    | nil => exact id
    | cons edge _ ih => exact fun here => ih (forward here edge)
  have reach := reach_from path root
  change x ∈ Discovery.sites (Discovery.run (tightRows es radius) Finset.univ ((seeds hard).map Item.record)) at reach
  rw [← collect_projects es radius hard] at reach
  unfold Discovery.sites at reach
  rw [List.map_map] at reach
  exact List.mem_map.mp reach

def NearestLabels (es : OriginalRows.Input n m D) (radius : Fin n → D)
    (hard : Fin n → Bool) : Prop :=
  (∀ x, ∃ h, hard h = true ∧ OriginalWalk (OriginalRows.graph es) h x (radius x)) ∧
  (∀ {h x w}, hard h = true → OriginalWalk (OriginalRows.graph es) h x w → radius x ≤ w)

private theorem tight_path (es : OriginalRows.Input n m D) (radius : Fin n → D)
    (hard : Fin n → Bool) (correct : NearestLabels es radius hard)
    (antisymm : ∀ {a b : D}, a ≤ b → b ≤ a → a = b) {h x : Fin n} {d : D}
    (hm : hard h = true) (walk : OriginalWalk (OriginalRows.graph es) h x d) (exactCost : d = radius x) :
    Bottleneck.Path (fun u v => ∃ id, (v,id) ∈ tightRows es radius u) h x := by
  induction walk with
  | nil => exact .nil _
  | @snoc u v a w id pre edge _ ih =>
    have lower := correct.2 hm pre
    obtain ⟨g,marked,short⟩ := correct.1 u
    have alternative : radius v ≤ radius u+w :=
      correct.2 marked (.snoc short edge trivial)
    have le : a ≤ radius u := Length.cancel (exactCost.symm ▸ alternative)
    have eq := antisymm le lower
    have actual := edge
    obtain ⟨record,atId,weight,_⟩ := edge
    cases Option.some.inj atId
    have tight : (v,id) ∈ tightRows es radius u := by
      apply (tight_mem es radius u v id).mpr
      rw [weight]
      exact ⟨actual,eq ▸ exactCost⟩
    exact (ih eq).append (.cons ⟨id,tight⟩ (.nil _))

omit [DecidableEq D] in
private theorem marked_zero (es : OriginalRows.Input n m D) (radius : Fin n → D)
    (hard : Fin n → Bool) (correct : NearestLabels es radius hard)
    (antisymm : ∀ {a b : D}, a ≤ b → b ≤ a → a = b)
    (h : Fin n) (marked : hard h = true) : radius h = 0 :=
  antisymm (correct.2 marked (.nil (source := h))) (Length.nonneg _)

theorem collect_complete (es : OriginalRows.Input n m D) (radius : Fin n → D)
    (hard : Fin n → Bool) (correct : NearestLabels es radius hard)
    (antisymm : ∀ {a b : D}, a ≤ b → b ≤ a → a = b) (x : Fin n) :
    ∃ p ∈ collect es radius hard, p.record.site = x ∧ IsHost es radius hard p := by
  obtain ⟨h,hm,nearest⟩ := correct.1 x
  obtain ⟨p,hp,xp⟩ := discover_tight es radius hard h hm
    (tight_path es radius hard correct antisymm hm nearest rfl)
  exact ⟨p,hp,xp,collect_sound es radius hard (marked_zero es radius hard correct antisymm) p hp⟩

private def hostSlots (items : List (Item n m)) : Vector (Option (Fin n)) n :=
  items.foldr (fun r table => table.set r.record.site.val (some r.host) r.record.site.isLt)
    (Vector.replicate n none)

private theorem slot_valid (items : List (Item n m)) (x : Fin n) :
    (hostSlots items).get x = none ↔ ∀ r ∈ items, r.record.site ≠ x := by
  induction items with
  | nil =>
    have empty : (hostSlots ([] : List (Item n m))).get x = none :=
      Vector.getElem_replicate x.isLt
    simp [empty]
  | cons r rest ih =>
    by_cases hit : r.record.site = x
    · have atSite : (hostSlots (r::rest)).get x = some r.host := by
        rw [← hit]
        exact Vector.getElem_set_self r.record.site.isLt
      constructor
      · simp [atSite]
      · intro h
        exact False.elim ((h r List.mem_cons_self) hit)
    · have skip : (hostSlots (r::rest)).get x = (hostSlots rest).get x :=
        Vector.getElem_set_ne r.record.site.isLt x.isLt (fun e => hit (Fin.ext e))
      rw [skip, ih]
      constructor
      · intro h t ht
        rcases List.mem_cons.mp ht with rfl | later
        · exact hit
        · exact h _ later
      · exact fun h t ht => h _ (List.mem_cons_of_mem _ ht)

private theorem slot_origin (items : List (Item n m)) (x h : Fin n)
    (read : (hostSlots items).get x = some h) :
    ∃ r ∈ items, r.record.site = x ∧ r.host = h := by
  induction items with
  | nil =>
    have empty : (hostSlots ([] : List (Item n m))).get x = none :=
      Vector.getElem_replicate x.isLt
    rw [empty] at read
    contradiction
  | cons r rest ih =>
    by_cases hit : r.record.site = x
    · have atSite : (hostSlots (r::rest)).get x = some r.host := by
        rw [← hit]
        exact Vector.getElem_set_self r.record.site.isLt
      rw [atSite] at read
      exact ⟨r,List.mem_cons_self,hit,Option.some.inj read⟩
    · have skip : (hostSlots (r::rest)).get x = (hostSlots rest).get x :=
        Vector.getElem_set_ne r.record.site.isLt x.isLt (fun e => hit (Fin.ext e))
      rw [skip] at read
      obtain ⟨p,hp,hx,hh⟩ := ih read
      exact ⟨p,List.mem_cons_of_mem _ hp,hx,hh⟩

def table (es : OriginalRows.Input n m D) (radius : Fin n → D) (hard : Fin n → Bool) :
    Vector (Option (Fin n)) n :=
  hostSlots (collect es radius hard)

theorem table_exact (es : OriginalRows.Input n m D) (radius : Fin n → D)
    (hard : Fin n → Bool) (correct : NearestLabels es radius hard)
    (antisymm : ∀ {a b : D}, a ≤ b → b ≤ a → a = b) (x : Fin n) :
    ∃ h, (table es radius hard).get x = some h ∧ hard h = true ∧
      OriginalWalk (OriginalRows.graph es) h x (radius x) := by
  cases atX : (table es radius hard).get x with
  | none =>
    obtain ⟨p,hp,hit,_⟩ := collect_complete es radius hard correct antisymm x
    exact False.elim ((slot_valid (collect es radius hard) x).mp atX p hp hit)
  | some h =>
    obtain ⟨p,hp,hx,hh⟩ := slot_origin (collect es radius hard) x h atX
    have valid := collect_sound es radius hard (marked_zero es radius hard correct antisymm) p hp
    exact ⟨h,rfl,hh ▸ valid.1,hh ▸ (hx ▸ valid.2)⟩

omit [DecidableEq D] in
private theorem reverse_walk {g : Graph (Fin n) D (Fin m)} {x y : Fin n} {p : D}
    (walk : OriginalWalk g x y p) : OriginalWalk g y x p := by
  induction walk with
  | nil => exact .nil
  | @snoc u v a w id _ step _ earlier =>
    have one : OriginalWalk g v u (0+w) := .snoc .nil step.reverse trivial
    rw [Length.zero_add] at one
    simpa only [Length.comm w a] using one.append earlier

private theorem numbered_step (es : OriginalMarks.Original n m) (u v : Fin n) (w : ℝ≥0) :
    OriginalMarks.Arc es u w v ↔
      ∃ id, Incident (OriginalRows.graph (HardeningPipeline.edges es)) id u w v := by
  constructor
  · rintro ⟨id,cost,ways⟩
    refine ⟨id,(HardeningPipeline.edges es).get id,rfl,?_,?_⟩
    · simpa using cost
    · simpa using ways.imp (fun q => q) And.symm
  · rintro ⟨id,e,he,cost,ways⟩
    cases Option.some.inj he
    refine ⟨id,?_,?_⟩
    · simpa using cost
    · simpa using ways.imp (fun q => q) And.symm

private theorem numbered_walk (es : OriginalMarks.Original n m) (u v : Fin n) (w : ℝ≥0) :
    Hardening.Walk (OriginalMarks.Arc es) u v w ↔
      OriginalWalk (OriginalRows.graph (HardeningPipeline.edges es)) u v w := by
  constructor
  · intro p
    induction p with
    | nil => exact .nil
    | snoc _ arc prev =>
      obtain ⟨_,edge⟩ := (numbered_step es _ _ _).mp arc
      exact .snoc prev edge trivial
  · intro p
    induction p with
    | nil => exact .nil
    | snoc _ step _ prev => exact .snoc prev ((numbered_step es _ _ _).mpr ⟨_,step⟩)

section Packed

variable [DecidableEq ℝ≥0]
variable {es : OriginalMarks.Original n m} {s : Fin n} {k : Nat}
variable {p : OriginalMarks.Prepared es s k}

def fromGeometry (g : HardeningPipeline.Geometry es p) : Vector (Option (Fin n)) n :=
  table (HardeningPipeline.edges es) g.stage.radii.label g.stage.hard.get

theorem fromGeometry_exact (g : HardeningPipeline.Geometry es p) (x : Fin n) :
    ∃ h, (fromGeometry g).get x = some h ∧ g.stage.hard.get h = true ∧
      OriginalWalk (OriginalRows.graph (HardeningPipeline.edges es)) h x (g.stage.radii.label x) := by
  apply table_exact _ _ _ _ (@le_antisymm ℝ≥0 _) x
  constructor
  · intro v
    obtain ⟨⟨h,mark,walk⟩,_⟩ := g.stage.radii.exact v
    exact ⟨h,mark,reverse_walk ((numbered_walk es _ _ _).mp walk)⟩
  · intro h v w mark path
    exact (g.stage.radii.exact v).2 h w mark ((numbered_walk es _ _ _).mpr (reverse_walk path))

theorem host_arm (g : HardeningPipeline.Geometry es p) (x : Fin n)
    (distance : Fin n → ℝ≥0)
    (exact : ∀ v, IsDistance (OriginalRows.graph (HardeningPipeline.edges es)) s v (distance v)) :
    ∃ h, (fromGeometry g).get x = some h ∧
      distance h ≤ distance x + g.stage.radii.label x := by
  obtain ⟨h,atH,_,walk⟩ := fromGeometry_exact g x
  exact ⟨h,atH,(exact h).2 _ ((exact x).1.append (reverse_walk walk))⟩

end Packed

end UndirectedSSSP.HardHosts
