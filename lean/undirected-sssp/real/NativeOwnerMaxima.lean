import ReferencePivotBlocks

/-! Keep the canonical maximum original row of every actual coarse
owner arm. A child performs one query of its earlier parent's register
and at most one comparison of tagged real weight and row ID. -/
noncomputable section
namespace UndirectedSSSP.NativeOwnerMaxima
open scoped NNReal
open ReferenceDetours (Host)
open ReferenceCorridors (EdgeId)
open ReferenceOwners (Item PaidRoute)
variable {n m k : Nat} {s : Fin n} {es : OriginalMarks.Original n m}
  {p : OriginalMarks.Prepared es s k} {g : HardeningPipeline.Geometry es p}
  {included : ∀x,OriginalMarks.selected p x=true → g.stage.hard.get x=true}
local notation "Result" => ReferencePivots.Result g included
set_option quotPrecheck false
private abbrev reduced (out : Result) := HostReferencePairs.reduce out.reference.edges
private abbrev tagged (out : Result) := ReferenceMarkedForest.graph (reduced out)
private abbrev records (out : Result) := (ReferenceOwners.trace out).items

abbrev key (out : Result) (i : EdgeId out) : ℝ≥0 ×ₗ EdgeId out := ((tagged out).edge i).cost

def admit {A W : Type*} [LinearOrder W] (w : A → W) (prior : Option A) (i : A) : Option A :=
  some (prior.elim i (fun j => if w i<w j then j else i))

def Best {A W : Type*} [LinearOrder W] (w : A → W) (ids : List A) : Option A → Prop
  | none => ids=[]
  | some j => j∈ids ∧ ∀i∈ids,w i≤w j

private theorem best_step {A W : Type*} [LinearOrder W] (w : A → W) {ls : List A} {o : Option A}
    (prev : Best w ls o) (i : A) : Best w (i::ls) (admit w o i) := by
  cases o with
  | none =>
    obtain rfl : ls=[] := prev
    simp [admit,Best]
  | some j =>
    obtain ⟨member,high⟩ := prev
    by_cases lower : w i<w j
    · simp only [admit,Option.elim_some,ite_eq_left lower,Best]
      exact ⟨List.mem_cons_of_mem _ member,fun k h => (List.mem_cons.mp h).elim (fun e => e ▸ lower.le) (high k)⟩
    · simp only [admit,Option.elim_some,ite_eq_right lower,Best]
      exact ⟨List.mem_cons_self,fun k h => (List.mem_cons.mp h).elim (fun e => e ▸ le_rfl) (fun h => (high k h).trans (le_of_not_gt lower))⟩

def update (out : Result) (w : EdgeId out → ℝ≥0 ×ₗ EdgeId out) (table : Vector (Option (EdgeId out)) out.reference.index.size) (r : Item out) : Vector (Option (EdgeId out)) out.reference.index.size :=
  let next : Option (EdgeId out) := r.record.parent.bind (fun (v,i) => admit w (table.get v) i)
  table.set r.record.site.val next r.record.site.isLt

def maxima (out : Result) : Vector (Option (EdgeId out)) out.reference.index.size :=
  let reduced := reduced out
  let price := fun i : EdgeId out => toLex ((reduced.get i).weight,i)
  (records out).foldl (update out price) (Vector.replicate _ none)

private theorem missing (out : Result) (tab : Vector (Option (EdgeId out)) out.reference.index.size) (rs : List (Item out)) (x : Host out)
    (fresh : x∉rs.map (fun a : Item out => a.record.site)) :
    (rs.foldl (update out (key out)) tab).get x=tab.get x := by
  induction rs generalizing tab with
  | nil => rfl
  | cons a as ih =>
    rw [List.foldl_cons,ih _ (fun h => fresh (List.mem_cons_of_mem _ h))]
    exact Vector.getElem_set_ne a.record.site.isLt x.isLt (fun eq => fresh (List.mem_cons.mpr (.inl (Fin.ext eq.symm))))

theorem parent_value (out : Result) (r : Item out) (present : r∈records out) :
    (maxima out).get r.record.site = r.record.parent.bind (fun (e : Host out × EdgeId out) => admit (key out) ((maxima out).get e.1) e.2) := by
  obtain ⟨pre,post,split⟩ := List.append_of_mem present
  change (ReferenceOwners.trace out).items=_ at split
  let t := pre.foldl (update out (key out)) (Vector.replicate _ none)
  have uniq := ReferenceOwners.trace_nodup out
  rw [split,List.map_append,List.map_cons] at uniq
  have unused := (List.nodup_cons.mp (List.nodup_append.mp uniq).2.1).1
  have finish (v : Host out) : (maxima out).get v=(post.foldl (update out (key out)) (update out (key out) t r)).get v := by
    change ((ReferenceOwners.trace out).items.foldl (update out (key out)) (Vector.replicate _ none)).get v=_
    rw [split,List.foldl_append,List.foldl_cons]
  have atR : (update out (key out) t r).get r.record.site=r.record.parent.bind (fun (y,i) => admit (key out) (t.get y) i) := Vector.getElem_set_self _
  rw [finish r.record.site,missing out _ _ _ unused,atR]
  cases par : r.record.parent with
  | none => rfl
  | some entry =>
    rcases entry with ⟨y,i⟩
    have order := ReferenceOwners.trace_parent_order out
    rw [split,List.map_append,List.map_cons] at order
    have noY : y∉post.map (fun q : Item out => q.record.site) := by
      intro h
      obtain ⟨q,inPost,site⟩ := List.mem_map.mp h
      exact (List.pairwise_cons.mp (List.pairwise_append.mp order).2.1).1 q.record (List.mem_map.mpr ⟨q,inPost,rfl⟩) i (site.symm ▸ par)
    obtain ⟨p,atP,j,parent,depth,adj⟩ := (ReferenceRadialArms.trace_kind out present).resolve_left (fun h => by rw [h.1] at par; contradiction)
    have same := Prod.mk.inj (Option.some.inj (parent.symm.trans par))
    have different : r.record.site≠y := by
      intro equal
      have left : (ReferenceOwners.recover out).get y=some r := (ReferenceOwners.recovered out y r).mpr ⟨present,equal⟩
      have right : (ReferenceOwners.recover out).get y=some p := (ReferenceOwners.recovered out y p).mpr ⟨atP,same.1⟩
      obtain rfl := Option.some.inj (left.symm.trans right)
      omega
    have parentRead : (update out (key out) t r).get y=t.get y :=
      Vector.getElem_set_ne r.record.site.isLt y.isLt (fun eq => different (Fin.ext eq))
    have cached : (maxima out).get y=t.get y := (finish y).trans ((missing out _ _ _ noY).trans parentRead)
    simp only [Option.bind_some,cached]

private theorem traced (out : Result) (depth : Nat) : ∀(r : Item out),r∈records out → r.record.depth=depth →
    ∃(root : Host out) (vs : List (Host out)) (ids : List (EdgeId out)),ReferenceCorridors.pivotBits out root=true ∧ PaidRoute out root r.record.site vs ids (ReferenceGateRadii.radius out r.record.site) ∧
      Best (key out) ids ((maxima out).get r.record.site) ∧ ∀(v : Host out),v∈vs → ∃p : Item out,(ReferenceOwners.recover out).get v=some p ∧ p.record.depth≤depth := by
  induction depth using Nat.strong_induction_on with
  | ind depth ih =>
    intro r found rank
    have own : (ReferenceOwners.recover out).get r.record.site=some r := (ReferenceOwners.recovered out _ r).mpr ⟨found,rfl⟩
    have stored := parent_value out r found
    rcases ReferenceRadialArms.trace_kind out found with ⟨root,_,pivot⟩|⟨u,atU,i,parent,depthEq,edge⟩
    · rw [root] at stored
      have z := ReferencePivotBlocks.pivot_radius out r.record.site pivot
      refine ⟨r.record.site,[r.record.site],[],pivot,?_,?_,?_⟩
      · rw [z]; exact .seed
      · rw [stored]; rfl
      · intro v atV
        obtain rfl := List.mem_singleton.mp atV
        exact ⟨r,own,rank.le⟩
    · have small : u.record.depth<depth := by omega
      obtain ⟨root,vs,ids,pivot,past,valid,storedV⟩ := ih _ small u atU rfl
      have fresh : r.record.site∉vs := by
        intro visited
        obtain ⟨v,read,le⟩ := storedV r.record.site visited
        obtain rfl := Option.some.inj (read.symm.trans own)
        omega
      have grow := ReferenceRadialArms.parent_radius out found parent
      rw [parent] at stored
      refine ⟨root,r.record.site::vs,i::ids,pivot,?_,?_,?_⟩
      · change PaidRoute _ _ _ _ _ ((ReferenceRadialArms.prices out).get r.record.site).radius
        rw [grow]; exact .step past edge fresh
      · rw [stored]; exact best_step (key out) valid i
      · intro v mem
        rcases List.mem_cons.mp mem with eq|old
        · exact ⟨r,eq.symm ▸ own,rank.le⟩
        · obtain ⟨p,atV,early⟩ := storedV v old
          exact ⟨p,atV,early.trans small.le⟩

theorem arm (out : Result) (x : Host out) :
    ∃(a : Host out) (vs : List (Host out)) (ids : List (EdgeId out)),ReferenceCorridors.pivotBits out a=true ∧ PaidRoute out a x vs ids (ReferenceGateRadii.radius out x) ∧ Best (key out) ids ((maxima out).get x) := by
  obtain ⟨r,read⟩ := ReferenceOwnerCoverage.complete out x
  obtain ⟨found,site⟩ := (ReferenceOwners.recovered out x r).mp read
  obtain ⟨a,vs,ids,pivot,path,certificate,_⟩ := traced out r.record.depth r found rfl
  exact ⟨a,vs,ids,pivot,site ▸ path,site ▸ certificate⟩

theorem writes (out : Result) : (records out).length≤out.reference.index.size := by simpa using (ReferenceOwners.trace_nodup out).length_le_card

end UndirectedSSSP.NativeOwnerMaxima
