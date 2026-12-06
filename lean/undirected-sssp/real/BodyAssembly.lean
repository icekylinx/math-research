import DirectReceipts
import EndToEndOutput
import ExecutionBridge
import OriginalRows
import OriginalSSSP

/-! Multisource completion from the recorded exterior bank. Finite keys carry
walks starting from actual seeds. Missing seeds remain absent throughout the
executable raw-minimum sweep. -/

namespace UndirectedSSSP.BodyAssembly

open Hardening (Length)
open RawRetirement (Bank Covers eligible minimum retire)

variable {V : Type u} {D : Type v} [Length D]

/-- A walk from a finite entry of the initial seed bank. -/
inductive SeedWalk (rows : V → List (V × D)) (seed : V → Option D) : V → D → Prop
  | start {v p} : seed v = some p → SeedWalk rows seed v p
  | step {u v p w} : SeedWalk rows seed u p → (v,w) ∈ rows u → SeedWalk rows seed v (p+w)

variable {rows : V → List (V × D)} {seed : V → Option D}

theorem SeedWalk.member {sites : List V} {v : V} {p : D}
    (path : SeedWalk rows seed v p)
    (seedSites : ∀ {x d}, seed x = some d → x ∈ sites)
    (rowSites : ∀ {x y w}, x ∈ sites → (y,w) ∈ rows x → y ∈ sites) : v ∈ sites := by
  induction path with
  | start hp => exact seedSites hp
  | step _ edge ih => exact rowSites ih edge

def always (_ : V) (_ : D) : Prop := True

private instance (v : V) (d : D) : Decidable (always v d) := isTrue trivial

variable [DecidableEq V] [DecidableRel (fun (a b : D) => a ≤ b)]

private structure Good (rows : V → List (V × D)) (seed : V → Option D) (bank : Bank V D) :
    Prop where
  rawPath : ∀ {v d}, bank.raw v = some d → SeedWalk rows seed v d
  donePath : ∀ {v d}, bank.done v = some d → SeedWalk rows seed v d
  seeded : ∀ {v d}, seed v = some d → Covers (bank.raw v) d
  relaxed : ∀ {x y w p}, bank.done x = some p → (y,w) ∈ rows x →
    Covers (bank.raw y) (p+w)
  best : ∀ {v d p}, bank.done v = some d → SeedWalk rows seed v p → d ≤ p

private theorem write_path {raw : V → Option D}
    (old : ∀ {v p}, raw v = some p → SeedWalk rows seed v p)
    {x : V} {d : D} (fresh : SeedWalk rows seed x d) {v : V} {p : D}
    (got : RawRetirement.write raw x d v = some p) : SeedWalk rows seed v p := by
  by_cases eq : v = x
  · subst v
    cases hv : raw x with
    | none =>
      have h : d = p := by simpa [RawRetirement.write, RawRetirement.improved, hv] using got
      exact h ▸ fresh
    | some q =>
      by_cases le : q ≤ d
      · have h : q = p := by simpa [RawRetirement.write, RawRetirement.improved, hv, le] using got
        exact h ▸ old hv
      · have h : d = p := by simpa [RawRetirement.write, RawRetirement.improved, hv, le] using got
        exact h ▸ fresh
  · exact old (by simpa [RawRetirement.write, eq] using got)

private theorem relax_paths {raw : V → Option D}
    (old : ∀ {v p}, raw v = some p → SeedWalk rows seed v p)
    {x : V} {d : D} (prefixPath : SeedWalk rows seed x d) (edges : List (V × D))
    (sub : ∀ e ∈ edges, e ∈ rows x) :
    ∀ {v p}, RawRetirement.relax raw d edges v = some p → SeedWalk rows seed v p := by
  induction edges generalizing raw with
  | nil => exact old
  | cons edge rest ih =>
    obtain ⟨y,w⟩ := edge
    exact ih (fun got => write_path old (.step prefixPath (sub _ List.mem_cons_self)) got)
      (fun e he => sub e (List.mem_cons_of_mem _ he))

omit [DecidableEq V] [DecidableRel (fun (a b : D) => a ≤ b)] in
private theorem frontier {bank : Bank V D} (good : Good rows seed bank) {sites : List V}
    (seedSites : ∀ {x d}, seed x = some d → x ∈ sites)
    (rowSites : ∀ {x y w}, x ∈ sites → (y,w) ∈ rows x → y ∈ sites)
    {v : V} {d : D} (path : SeedWalk rows seed v d) (live : bank.done v = none) :
    ∃ x ∈ sites, ∃ p, eligible bank always x = some p ∧ p ≤ d := by
  induction path with
  | @start x p origin =>
    obtain ⟨q,got,le⟩ := good.seeded origin
    exact ⟨x,seedSites origin,q,RawRetirement.eligible_some.mpr ⟨live,got,trivial⟩,le⟩
  | @step x y p w earlier edge ih =>
    cases hx : bank.done x with
    | none =>
      obtain ⟨u,hu,q,hq,le⟩ := ih hx
      have rise : p ≤ p+w := by
        simpa only [Length.add_zero] using Length.add_mono (Length.refl p) (Length.nonneg w)
      exact ⟨u,hu,q,hq,Length.trans le rise⟩
    | some q =>
      obtain ⟨z,found,le⟩ := good.relaxed hx edge
      have below := Length.add_mono (good.best hx earlier) (Length.refl w)
      exact ⟨y,rowSites (earlier.member seedSites rowSites) edge,z,
        RawRetirement.eligible_some.mpr ⟨live,found,trivial⟩,Length.trans le below⟩

private theorem retire_good {bank : Bank V D} (good : Good rows seed bank) {sites : List V}
    (seedSites : ∀ {x d}, seed x = some d → x ∈ sites)
    (rowSites : ∀ {x y w}, x ∈ sites → (y,w) ∈ rows x → y ∈ sites)
    {x : V} {p : D} (selection : RawRetirement.MinimumSpec (eligible bank always) sites (some (x,p))) :
    Good rows seed (retire bank rows x p) := by
  obtain ⟨live,stored,_⟩ := RawRetirement.eligible_some.mp selection.2.1
  have prefixPath := good.rawPath stored
  refine ⟨relax_paths good.rawPath prefixPath (rows x) (fun _ h => h),?_,?_,?_,?_⟩
  · intro v d hd
    by_cases eq : v = x
    · subst v
      have h : p = d := by simpa [retire, RawRetirement.mark] using hd
      exact h ▸ prefixPath
    · exact good.donePath (by simpa [retire, RawRetirement.mark, eq] using hd)
  · intro v d h
    exact RawRetirement.relax_preserves (good.seeded h) p (rows x)
  · intro u v w d hd edge
    by_cases eq : u = x
    · subst u
      have h : p = d := by simpa [retire, RawRetirement.mark] using hd
      subst d
      exact RawRetirement.covers_all_rows bank.raw p (rows x) edge
    · have old : bank.done u = some d := by simpa [retire, RawRetirement.mark, eq] using hd
      exact RawRetirement.relax_preserves (good.relaxed old edge) p (rows x)
  · intro v d c hd path
    by_cases eq : v = x
    · subst v
      have h : p = d := by simpa [retire, RawRetirement.mark] using hd
      subst d
      obtain ⟨u,hu,q,hq,le⟩ := frontier good seedSites rowSites path live
      exact Length.trans (selection.2.2 u hu q hq) le
    · exact good.best (by simpa [retire, RawRetirement.mark, eq] using hd) path

private def start (seed : V → Option D) : Bank V D := ⟨seed, fun _ => none⟩

omit [DecidableEq V] [DecidableRel (fun (a b : D) => a ≤ b)] in
private theorem start_good (rows : V → List (V × D)) (seed : V → Option D) :
    Good rows seed (start seed) where
  rawPath h := SeedWalk.start h
  donePath h := by cases h
  seeded h := ⟨_,h,Length.refl _⟩
  relaxed h _ := by cases h
  best h _ := by cases h

/-- Finish every site reachable from the recorded exterior offers. The
priority operation is the raw bank's deterministic minimum scan. -/
def solve (rows : V → List (V × D)) (seed : V → Option D) (sites : List V) : V → Option D :=
  (RawRetirement.run always rows sites sites.length (start seed)).done

omit [Length D] [DecidableEq V] [DecidableRel (fun (a b : D) => a ≤ b)] in
private theorem empty_liveCount (sites : List V) :
    RawRetirement.liveCount (fun _ : V => (none : Option D)) sites = sites.length := by
  induction sites with
  | nil => rfl
  | cons i is ih => simp [RawRetirement.liveCount, ih, Nat.add_comm]

/-- The body proof needs only an actual minimum at every step. A
different tie order can select a different witness for the same distance. -/
inductive MinimumTrace (rows : V → List (V × D)) (seed : V → Option D) (sites : List V) :
    Bank V D → Prop
  | start : MinimumTrace rows seed sites ⟨seed, fun _ => none⟩
  | step {bank : Bank V D} {x : V} {p : D}
      (earlier : MinimumTrace rows seed sites bank)
      (minimum : RawRetirement.MinimumSpec (eligible bank always) sites (some (x,p))) :
      MinimumTrace rows seed sites (retire bank rows x p)

private theorem MinimumTrace.good {sites : List V} {bank : Bank V D}
    (trace : MinimumTrace rows seed sites bank)
    (seedSites : ∀ {x d}, seed x = some d → x ∈ sites)
    (rowSites : ∀ {x y w}, x ∈ sites → (y,w) ∈ rows x → y ∈ sites) :
    Good rows seed bank := by
  induction trace with
  | start => exact start_good rows seed
  | step _ minimum prior => exact retire_good prior seedSites rowSites minimum

theorem MinimumTrace.exact {sites : List V} {bank : Bank V D}
    (trace : MinimumTrace rows seed sites bank)
    (seedSites : ∀ {x d}, seed x = some d → x ∈ sites)
    (rowSites : ∀ {x y w}, x ∈ sites → (y,w) ∈ rows x → y ∈ sites)
    (empty : RawRetirement.MinimumSpec (eligible bank always) sites none) :
    (∀ {v d}, bank.done v = some d →
      SeedWalk rows seed v d ∧ ∀ {p}, SeedWalk rows seed v p → d ≤ p) ∧
    (∀ v, bank.done v = none ↔ ¬ ∃ p, SeedWalk rows seed v p) := by
  have good := trace.good seedSites rowSites
  refine ⟨fun got => ⟨good.donePath got, fun walk => good.best got walk⟩, ?_⟩
  intro v
  constructor
  · rintro live ⟨p,walk⟩
    obtain ⟨u,hu,q,hq,_⟩ := frontier good seedSites rowSites walk live
    rw [empty u hu] at hq
    contradiction
  · intro absent
    cases got : bank.done v with
    | none => rfl
    | some q => exact False.elim (absent ⟨q, good.donePath got⟩)

private theorem scan_trace (sites : List V) (fuel : Nat) (bank : Bank V D)
    (trace : MinimumTrace rows seed sites bank) :
    MinimumTrace rows seed sites (RawRetirement.run always rows sites fuel bank) := by
  induction fuel generalizing bank with
  | zero => exact trace
  | succ fuel ih =>
    cases sel : minimum (eligible bank always) sites with
    | none => simpa only [RawRetirement.run,sel] using trace
    | some pair =>
      obtain ⟨x,p⟩ := pair
      have chosen := RawRetirement.minimum_spec (eligible bank always) sites
      rw [sel] at chosen
      simpa only [RawRetirement.run,sel] using ih (retire bank rows x p) (.step trace chosen)

theorem solve_spec (rows : V → List (V × D)) (seed : V → Option D) (sites : List V)
    (seedSites : ∀ {x d}, seed x = some d → x ∈ sites)
    (rowSites : ∀ {x y w}, x ∈ sites → (y,w) ∈ rows x → y ∈ sites) :
    (∀ {v d}, solve rows seed sites v = some d →
      SeedWalk rows seed v d ∧ ∀ {p}, SeedWalk rows seed v p → d ≤ p) ∧
    (∀ v, solve rows seed sites v = none ↔ ¬ ∃ p, SeedWalk rows seed v p) := by
  let out := RawRetirement.run always rows sites sites.length (start seed)
  have trace : MinimumTrace rows seed sites out := scan_trace sites sites.length (start seed) .start
  have enough : RawRetirement.liveCount (start seed).done sites ≤ sites.length := by
    change RawRetirement.liveCount (fun _ : V => (none : Option D)) sites ≤ sites.length
    rw [empty_liveCount]
  have drained : minimum (eligible out always) sites = none :=
    RawRetirement.run_drains rows sites sites.length (start seed) enough
  have empty := RawRetirement.minimum_spec (eligible out always) sites
  rw [drained] at empty
  exact trace.exact seedSites rowSites empty

section Induced

open OriginalOutput (Graph Incident OriginalWalk IsDistance LocalCandidate)

variable {B : Type b} {Id : Type i} [DecidableEq B]

/-- Retain the rows with both ends in the selected body. -/
def inducedRows (rows : V → List (V × D)) (body : V → B) (part : B) (x : V) : List (V × D) :=
  if body x = part then (rows x).filter (fun edge => decide (body edge.1 = part)) else []

/-- Use only the exterior entries whose head lies in the selected body. -/
def inducedSeeds (exterior : V → Option D) (body : V → B) (part : B) (x : V) : Option D :=
  if body x = part then exterior x else none

omit [Length D] [DecidableEq V] [DecidableRel (fun (a b : D) => a ≤ b)] in
theorem mem_inducedRows {body : V → B} {part : B} {x y : V} {w : D} :
    (y,w) ∈ inducedRows rows body part x ↔ body x = part ∧ body y = part ∧ (y,w) ∈ rows x := by
  by_cases h : body x = part <;> simp [inducedRows,h,and_comm]

omit [Length D] [DecidableEq V] [DecidableRel (fun (a b : D) => a ≤ b)] in
theorem inducedSeeds_some {body : V → B} {part : B} {v : V} {d : D} :
    inducedSeeds seed body part v = some d ↔ body v = part ∧ seed v = some d := by
  by_cases h : body v = part <;> simp [inducedSeeds,h]

def OriginalRows (g : Graph V D Id) (rows : V → List (V × D)) : Prop :=
  ∀ x y w, (y,w) ∈ rows x ↔ ∃ id, Incident g id x w y

variable {g : Graph V D Id} {body : V → B} {part : B}

omit [DecidableEq V] [DecidableRel (fun (a b : D) => a ≤ b)] in
theorem seedWalk_iff_candidate (faithful : OriginalRows g rows) {v : V} {d : D} :
    SeedWalk (inducedRows rows body part) (inducedSeeds seed body part) v d ↔
      LocalCandidate g body seed part v d := by
  constructor
  · intro path
    induction path with
    | @start x p origin =>
      obtain ⟨inside,entry⟩ := inducedSeeds_some.mp origin
      exact ⟨x,p,0,inside,entry,.nil,Length.add_zero _⟩
    | @step x y p w _ edge ih =>
      obtain ⟨before,after,original⟩ := mem_inducedRows.mp edge
      obtain ⟨id,inc⟩ := (faithful x y w).mp original
      obtain ⟨entry,a,b,entryInside,seeded,walk,rfl⟩ := ih
      exact ⟨entry,a,b+w,entryInside,seeded,.snoc walk inc ⟨before,after⟩,
        (Length.assoc a b w).symm⟩
  · rintro ⟨entry,a,b,inside,seeded,walk,rfl⟩
    have rooted : SeedWalk (inducedRows rows body part) (inducedSeeds seed body part) entry a :=
      .start (inducedSeeds_some.mpr ⟨inside,seeded⟩)
    induction walk with
    | nil => simpa only [Length.add_zero] using rooted
    | @snoc x y p w id _ edge allowed ih =>
      have row := (faithful x y w).mpr ⟨id,edge⟩
      exact (Length.assoc a p w).symm ▸
        SeedWalk.step ih (mem_inducedRows.mpr ⟨allowed.1,allowed.2,row⟩)

/-- Apply the local solver to one native list of body vertices. -/
def solveBody (rows : V → List (V × D)) (exterior : V → Option D) (body : V → B)
    (part : B) (sites : List V) : V → Option D :=
  solve (inducedRows rows body part) (inducedSeeds exterior body part) sites

theorem solveBody_spec (faithful : OriginalRows g rows) (sites : List V)
    (enumerates : ∀ x, body x = part → x ∈ sites) :
    (∀ {v d}, solveBody rows seed body part sites v = some d →
      LocalCandidate g body seed part v d ∧ ∀ {p}, LocalCandidate g body seed part v p → d ≤ p) ∧
    (∀ v, solveBody rows seed body part sites v = none ↔ ¬ ∃ p, LocalCandidate g body seed part v p) := by
  have spec := solve_spec (inducedRows rows body part) (inducedSeeds seed body part) sites
    (fun {x _} h => enumerates x (inducedSeeds_some.mp h).1)
    (fun {_ y _} _ h => enumerates y (mem_inducedRows.mp h).2.1)
  refine ⟨?_,?_⟩
  · intro v d out
    have h := spec.1 out
    exact ⟨(seedWalk_iff_candidate faithful).mp h.1,fun candidate =>
      h.2 ((seedWalk_iff_candidate faithful).mpr candidate)⟩
  · intro v
    change solve (inducedRows rows body part) (inducedSeeds seed body part) sites v = none ↔ _
    simpa only [seedWalk_iff_candidate faithful] using spec.2 v

/-- A feasible exterior bank and one attained shortest candidate suffice.
The local minimum and its witnessing walk are both derived from the run. -/
theorem solveBody_exact (antisymm : ∀ {a b : D}, a ≤ b → b ≤ a → a = b)
    (faithful : OriginalRows g rows) (sites : List V)
    (enumerates : ∀ x, body x = part → x ∈ sites) {s v : V} {d : D}
    (honest : ∀ x p, seed x = some p → OriginalWalk g s x p)
    (shortest : IsDistance g s v d) (entry : LocalCandidate g body seed part v d) :
    solveBody rows seed body part sites v = some d := by
  have spec := solveBody_spec (seed := seed) faithful sites enumerates
  cases out : solveBody rows seed body part sites v with
  | none => exact ((spec.2 v).mp out ⟨d,entry⟩).elim
  | some q =>
    obtain ⟨chosen,best⟩ := spec.1 out
    have lower := shortest.2 q (chosen.feasible honest)
    exact congrArg some (antisymm (best entry) lower)

end Induced

section Partition

open OriginalOutput (Graph OriginalWalk IsDistance Reachable LocalCandidate)
open scoped BigOperators

variable {Id : Type i} {b : Nat} {g : Graph V D Id}

private def bodyBuckets {n : Nat} (body : Fin n → Option (Fin b)) (x : Fin n)
    (bank : Vector (List (Fin n)) b) : Vector (List (Fin n)) b :=
  match body x with
  | none => bank
  | some j => bank.set j.val (x::bank.get j) j.isLt

private def bodySitesFrom {n : Nat} (body : Fin n → Option (Fin b)) (xs : List (Fin n)) :
    Vector (List (Fin n)) b := xs.foldr (bodyBuckets body) (Vector.replicate b [])

private theorem bodySitesFrom_get {n : Nat} (body : Fin n → Option (Fin b))
    (xs : List (Fin n)) (j : Fin b) :
    (bodySitesFrom body xs).get j = xs.filter (fun x => decide (body x = some j)) := by
  induction xs with
  | nil => simp [bodySitesFrom,Vector.get]
  | cons x xs ih =>
    change (bodyBuckets body x (bodySitesFrom body xs)).get j = _
    cases owner : body x with
    | none => simpa [bodyBuckets,owner] using ih
    | some k =>
      rw [bodyBuckets,owner]
      by_cases same : k = j
      · subst k
        change ((bodySitesFrom body xs).set j.val (x::(bodySitesFrom body xs).get j) j.isLt)[j.val] = _
        rw [Vector.getElem_set_self,ih]
        simp [owner]
      · have distinct : k.val ≠ j.val := fun eq => same (Fin.ext eq)
        change ((bodySitesFrom body xs).set k.val (x::(bodySitesFrom body xs).get k) k.isLt)[j.val] = _
        rw [Vector.getElem_set_ne k.isLt j.isLt distinct]
        change (bodySitesFrom body xs).get j = _
        simpa [owner,same] using ih

/-- Group the original addresses in one pass with one bucket update per
soft site. The hard sites use their own direct slots. -/
def bodySites {n : Nat} (body : Fin n → Option (Fin b)) : Vector (List (Fin n)) b :=
  bodySitesFrom body (List.finRange n)

theorem bodySites_mem {n : Nat} (body : Fin n → Option (Fin b)) (j : Fin b) (x : Fin n) :
    x ∈ (bodySites body).get j ↔ body x = some j := by
  simp [bodySites,bodySitesFrom_get]

theorem bodySites_nodup {n : Nat} (body : Fin n → Option (Fin b)) (j : Fin b) :
    ((bodySites body).get j).Nodup := by
  rw [bodySites,bodySitesFrom_get]
  exact (List.nodup_finRange n).filter _

omit [Length D] [DecidableEq V] [DecidableRel (fun (a b : D) => a ≤ b)] in
/-- Every original incidence is inspected in at most one body. This count
includes boundary darts discarded by the induced-row filter. -/
theorem partition_row_mass {n : Nat} (rows : Fin n → List (Fin n × D))
    (body : Fin n → Option (Fin b)) :
    (∑ j : Fin b, ∑ x : Fin n, if body x = some j then (rows x).length else 0) ≤
      ∑ x : Fin n, (rows x).length := by
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro x _
  cases body x with
  | none => simp
  | some j =>
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ different
      simp [different.symm]
    · simp

/-- Materialize one local solve for each numbered soft body. Vertices without
a soft body use the hard-site labels from propagation. -/
def assemble (rows : V → List (V × D)) (exterior hard : V → Option D)
    (body : V → Option (Fin b)) (sites : Vector (List V) b) : V → Option D :=
  let solved := Vector.ofFn fun j => solveBody rows exterior body (some j) (sites.get j)
  fun v => match body v with
    | none => hard v
    | some j => (solved.get j) v

theorem assemble_hard (rows : V → List (V × D)) (exterior hard : V → Option D)
    (body : V → Option (Fin b)) (sites : Vector (List V) b) {v : V}
    (owner : body v = none) : assemble rows exterior hard body sites v = hard v := by
  simp only [assemble,owner]

theorem assemble_soft (rows : V → List (V × D)) (exterior hard : V → Option D)
    (body : V → Option (Fin b)) (sites : Vector (List V) b) {v : V} {j : Fin b}
    (owner : body v = some j) :
    assemble rows exterior hard body sites v = solveBody rows exterior body (some j) (sites.get j) v := by
  simp only [assemble,owner]
  exact congrFun (Vector.getElem_ofFn j.isLt) v

/-- Assemble every hard and soft label, including infinity, from the
propagation certificate and the induced-graph solves. -/
theorem assemble_spec (antisymm : ∀ {a b : D}, a ≤ b → b ≤ a → a = b)
    (faithful : OriginalRows g rows) (hard : V → Option D) (s : V)
    (body : V → Option (Fin b)) (sites : Vector (List V) b)
    (enumerates : ∀ j x, body x = some j → x ∈ sites.get j)
    (attains : ∀ v, Reachable g s v → ∃ d, IsDistance g s v d)
    (honest : ∀ v d, seed v = some d → OriginalWalk g s v d)
    (hardExact : ∀ v, body v = none → ∀ d, hard v = some d ↔ IsDistance g s v d)
    (entries : ∀ v j d, body v = some j → IsDistance g s v d →
      LocalCandidate g body seed (some j) v d) :
    let answer := assemble rows seed hard body sites
    (∀ v d, answer v = some d ↔ IsDistance g s v d) ∧
      (∀ v, answer v = none ↔ ¬ Reachable g s v) := by
  let answer := assemble rows seed hard body sites
  change (∀ v d, answer v = some d ↔ IsDistance g s v d) ∧
    (∀ v, answer v = none ↔ ¬ Reachable g s v)
  have complete (v : V) (d : D) (best : IsDistance g s v d) : answer v = some d := by
    change assemble rows seed hard body sites v = some d
    cases owner : body v with
    | none =>
      rw [assemble_hard rows seed hard body sites owner]
      exact (hardExact v owner d).mpr best
    | some j =>
      rw [assemble_soft rows seed hard body sites owner]
      exact solveBody_exact antisymm faithful (sites.get j) (enumerates j) honest best
        (entries v j d owner best)
  have finite (v : V) (d : D) : answer v = some d ↔ IsDistance g s v d := by
    refine ⟨?_,complete v d⟩
    intro found
    cases owner : body v with
    | none =>
      change assemble rows seed hard body sites v = some d at found
      rw [assemble_hard rows seed hard body sites owner] at found
      exact (hardExact v owner d).mp found
    | some j =>
      have localResult := (assemble_soft rows seed hard body sites owner).symm.trans found
      have spec := solveBody_spec (seed := seed) faithful (sites.get j) (enumerates j)
      obtain ⟨candidate,_⟩ := spec.1 localResult
      obtain ⟨p,best⟩ := attains v ⟨d,candidate.feasible honest⟩
      exact (Option.some.inj (found.symm.trans (complete v p best))).symm ▸ best
  refine ⟨finite,?_⟩
  intro v
  constructor
  · intro missing reachable
    obtain ⟨d,best⟩ := attains v reachable
    have found := complete v d best
    rw [missing] at found
    contradiction
  · intro unreachable
    cases found : answer v with
    | none => rfl
    | some d => exact (unreachable ⟨d,((finite v d).mp found).1⟩).elim

end Partition

section LastCrossing

open OriginalOutput (Graph Incident OriginalWalk IsDistance Walk)

variable {B : Type b} {Id : Type i} {g : Graph V D Id} {body : V → B}

omit [DecidableEq V] [DecidableRel (fun (a b : D) => a ≤ b)] in
/-- Decompose an original walk at its last entry. Its prefix can visit the
same body earlier. The suffix lies entirely in the final body. -/
theorem last_crossing {s v : V} {d : D} {part : B}
    (walk : OriginalWalk g s v d) (outside : body s ≠ part) (inside : body v = part) :
    ∃ x y id p w q, body x ≠ part ∧ body y = part ∧ OriginalWalk g s x p ∧ Incident g id x w y ∧
      Walk g (fun u _ z => body u = part ∧ body z = part) y v q ∧ p+w+q=d := by
  classical
  induction walk with
  | nil => exact (outside inside).elim
  | @snoc u v p w id prefixPath edge _ ih =>
    by_cases previous : body u = part
    · obtain ⟨x,y,i,a,b,c,excluded,included,first,cross,last,eq⟩ := ih previous
      exact ⟨x,y,i,a,b,c+w,excluded,included,first,cross,.snoc last edge ⟨previous,inside⟩,
        (Length.assoc _ _ _).symm.trans (congrArg (·+w) eq)⟩
    · exact ⟨u,v,id,p,w,0,previous,inside,prefixPath,edge,.nil,Length.add_zero _⟩

omit [DecidableEq V] [DecidableRel (fun (a b : D) => a ≤ b)] in
theorem shortest_prefix {s u v : V} {a b : D} (first : OriginalWalk g s u a)
    (last : OriginalWalk g u v b) (shortest : IsDistance g s v (a+b)) :
    IsDistance g s u a := by
  refine ⟨first,?_⟩
  intro z candidate
  exact Length.cancel (shortest.2 _ (candidate.append last))

end LastCrossing

section Native

open OriginalOutput (Incident)
open scoped BigOperators

def weightedRows {n m : Nat} (es : UndirectedSSSP.OriginalRows.Input n m D) :
    Fin n → List (Fin n × D) :=
  let adjacent := UndirectedSSSP.OriginalRows.build es
  fun x => (adjacent.get x).map (fun (y,id) => (y,(es.get id).weight))

omit [Length D] [DecidableEq V] [DecidableRel (fun (a b : D) => a ≤ b)] in
theorem weightedRows_match {n m : Nat} (es : UndirectedSSSP.OriginalRows.Input n m D) :
    OriginalRows (UndirectedSSSP.OriginalRows.graph es) (weightedRows es) := by
  intro x y w
  constructor
  · intro mem
    obtain ⟨⟨z,id⟩,entry,equality⟩ := List.mem_map.mp mem
    have site : z = y := congrArg Prod.fst equality
    have weight : (es.get id).weight = w := congrArg Prod.snd equality
    subst z
    rw [← weight]
    exact ⟨id,(UndirectedSSSP.OriginalRows.incidence es x y id).mp entry⟩
  · rintro ⟨id,e,found,weight,orientation⟩
    have realEdge : es.get id = e := Option.some.inj found
    subst e
    exact List.mem_map.mpr ⟨(y,id),
      (UndirectedSSSP.OriginalRows.incidence es x y id).mpr ⟨es.get id,rfl,rfl,orientation⟩,
      Prod.ext rfl weight⟩

omit [Length D] [DecidableEq V] [DecidableRel (fun (a b : D) => a ≤ b)] in
theorem weightedRows_mass {n m : Nat} (es : UndirectedSSSP.OriginalRows.Input n m D) :
    ∑ x : Fin n, (weightedRows es x).length = 2*m := by
  simpa only [weightedRows,List.length_map] using UndirectedSSSP.OriginalRows.row_mass es

omit [Length D] [DecidableEq V] [DecidableRel (fun (a b : D) => a ≤ b)] in
theorem native_body_row_mass {n m b : Nat} (es : UndirectedSSSP.OriginalRows.Input n m D)
    (body : Fin n → Option (Fin b)) :
    (∑ j : Fin b, ∑ x : Fin n, if body x = some j then (weightedRows es x).length else 0) ≤ 2*m :=
  (partition_row_mass (weightedRows es) body).trans_eq (weightedRows_mass es)

end Native

noncomputable section Forest

open scoped NNReal
open OriginalOutput (Graph Incident OriginalWalk IsDistance LocalCandidate)

variable {T A V Id B : Type*} [DecidableEq T] [DecidableEq A] [DecidableEq V] [DecidableEq B]
variable {g : Graph V ℝ≥0 Id} {point : T → V}

/-- The physical callback contract needed at the final crossing into one
body on a shortest walk to the target. -/
def LastCrossingRecorded (graphRows : PhysicalBusiness.GraphRows g point)
    (book : ClosedPhysicalRoot.Book A T) (body : V → B) (part : B) (port : V → T)
    (src v : V) (d : ℝ≥0) : Prop :=
  ∀ {x y id p w q}, body x ≠ part → body y = part → Incident g id x w y →
    IsDistance g src x p → IsDistance g src y (p+w) →
    OriginalOutput.Walk g (fun u _ z => body u = part ∧ body z = part) y v q →
    p+w+q = d → Nonempty (GraphForest.Exterior graphRows book x (port y) id p w)

omit [DecidableEq T] [DecidableEq A] [DecidableEq V] [DecidableEq B] in
/-- Convert the retained last write into a local candidate of the true
global cost. Its sender's and receiver's distances follow from shortestness
of the complete original walk. -/
theorem candidate_of_recorded_crossing
    {graphRows : PhysicalBusiness.GraphRows g point} {book : ClosedPhysicalRoot.Book A T}
    {body : V → B} {part : B} {port : V → T} {src v : V} {d : ℝ≥0}
    (ports : ∀ x, point (port x) = x) (inside : body v = part) (outside : body src ≠ part)
    (sound : PhysicalBusiness.Sound g src point book.physical)
    (reports : GraphForest.Honors graphRows book)
    (shortest : IsDistance g src v d)
    (writes : LastCrossingRecorded graphRows book body part port src v d) :
    LocalCandidate g body (fun x => book.physical.exterior (port x)) part v d := by
  obtain ⟨x,y,id,p,w,q,excluded,included,prefixPath,edge,suffixPath,cost⟩ :=
    last_crossing shortest.1 outside inside
  have edgePath : OriginalWalk g x y w := by
    simpa only [Length.zero_add] using (OriginalOutput.Walk.snoc (.nil : OriginalWalk g x x 0) edge trivial)
  have beforeHead : OriginalWalk g src y (p+w) := .snoc prefixPath edge trivial
  have headDistance : IsDistance g src y (p+w) :=
    shortest_prefix beforeHead suffixPath.forget (cost.symm ▸ shortest)
  have tailDistance : IsDistance g src x p := shortest_prefix prefixPath edgePath headDistance
  obtain ⟨emitted⟩ := writes excluded included edge tailDistance headDistance suffixPath cost
  have offer := reports emitted.record emitted.fired emitted.batch emitted.installed p emitted.donor
    (port y) id w emitted.edge emitted.registered
  have exactAtPort : IsDistance g src (point (port y)) (p+w) := by
    simpa only [ports] using headDistance
  exact ⟨y,p+w,q,included,ExteriorWrites.exact_slot sound .exterior exactAtPort offer,suffixPath,cost⟩

/-- Run the body completion directly on the final exterior prices of the
physical forest. The recorded route supplies its last entry and the
multisource sweep proves that the selected local result is exact. -/
theorem forest_exact (graphRows : PhysicalBusiness.GraphRows g point) (seeds : List Nat)
    (roots : List (GraphForest.Root A T)) (src v : V) (source : T) (atSource : point source = src)
    (body : V → B) (part : B) (port : V → T) (ports : ∀ x, point (port x) = x)
    (inside : body v = part) (outside : body src ≠ part)
    (native : V → List (V × ℝ≥0)) (faithful : OriginalRows g native)
    (sites : List V) (enumerates : ∀ x, body x = part → x ∈ sites)
    (d : ℝ≥0) (shortest : IsDistance g src v d)
    (route : GraphForest.Route graphRows
      (GraphForest.run graphRows seeds roots (GraphForest.initial source)) body port src v d) :
    let book := GraphForest.run graphRows seeds roots (GraphForest.initial source)
    solveBody native (fun x => book.physical.exterior (port x)) body part sites v = some d := by
  have actual := GraphForest.actual_forest graphRows seeds roots src source atSource
  have entry := GraphForest.last_entry graphRows seeds roots src v source atSource
    part body port ports inside outside d shortest route
  apply solveBody_exact le_antisymm faithful sites enumerates ?_ shortest entry
  intro x q got
  simpa only [ports] using actual.1.2.2 (port x) q got

/-- It also suffices to certify the actual last crossing alone. Its tight
prefix and its internal suffix follow from an attained shortest walk. -/
theorem forest_exact_of_crossing (graphRows : PhysicalBusiness.GraphRows g point) (seeds : List Nat)
    (roots : List (GraphForest.Root A T)) (src v : V) (source : T) (atSource : point source = src)
    (body : V → B) (part : B) (port : V → T) (ports : ∀ x, point (port x) = x)
    (inside : body v = part) (outside : body src ≠ part)
    (native : V → List (V × ℝ≥0)) (faithful : OriginalRows g native)
    (sites : List V) (enumerates : ∀ x, body x = part → x ∈ sites)
    (d : ℝ≥0) (shortest : IsDistance g src v d)
    (writes : LastCrossingRecorded graphRows
      (GraphForest.run graphRows seeds roots (GraphForest.initial source)) body part port src v d) :
    let book := GraphForest.run graphRows seeds roots (GraphForest.initial source)
    solveBody native (fun x => book.physical.exterior (port x)) body part sites v = some d := by
  have actual := GraphForest.actual_forest graphRows seeds roots src source atSource
  have candidate := candidate_of_recorded_crossing ports inside outside actual.1 actual.2 shortest writes
  apply solveBody_exact le_antisymm faithful sites enumerates ?_ shortest candidate
  intro x z got
  simpa only [ports] using actual.1.2.2 (port x) z got

/-- The native finite graph, its hard-site labels, and the final exterior
prices determine the whole distance vector. Shortest-walk attainment is
used only in this proof; the body solves read the actual exterior banks. -/
theorem forest_assembly {n m b : Nat} (es : UndirectedSSSP.OriginalRows.Input n m ℝ≥0)
    (point : T → Fin n)
    (graphRows : PhysicalBusiness.GraphRows (UndirectedSSSP.OriginalRows.graph es) point)
    (seeds : List Nat) (roots : List (GraphForest.Root A T)) (src : Fin n) (source : T)
    (atSource : point source = src) (port : Fin n → T) (ports : ∀ x, point (port x) = x)
    (body : Fin n → Option (Fin b)) (sites : Vector (List (Fin n)) b)
    (sourceHard : body src = none) (hard : Fin n → Option ℝ≥0)
    (enumerates : ∀ j x, body x = some j → x ∈ sites.get j)
    (hardExact : ∀ v, body v = none → ∀ d,
      hard v = some d ↔ IsDistance (UndirectedSSSP.OriginalRows.graph es) src v d)
    (writes : ∀ v j d, body v = some j → IsDistance (UndirectedSSSP.OriginalRows.graph es) src v d →
      LastCrossingRecorded graphRows (GraphForest.run graphRows seeds roots (GraphForest.initial source))
        body (some j) port src v d) :
    let book := GraphForest.run graphRows seeds roots (GraphForest.initial source)
    let answer := assemble (weightedRows es) (fun x => book.physical.exterior (port x)) hard body sites
    (∀ v d, answer v = some d ↔ IsDistance (UndirectedSSSP.OriginalRows.graph es) src v d) ∧
      (∀ v, answer v = none ↔ ¬ OriginalOutput.Reachable (UndirectedSSSP.OriginalRows.graph es) src v) := by
  have actual := GraphForest.actual_forest graphRows seeds roots src source atSource
  refine assemble_spec le_antisymm (weightedRows_match es) hard src body sites enumerates ?_ ?_ hardExact ?_
  · intro v witness
    obtain ⟨p,path⟩ := witness
    obtain ⟨d,found,_⟩ := OriginalSSSP.reachable_label (es := es) path
    exact ⟨d,OriginalSSSP.exact_label found⟩
  · intro x z got
    simpa only [ports] using actual.1.2.2 (port x) z got
  · intro v j d owner best
    have outside : body src ≠ some j := by simp [sourceHard]
    exact candidate_of_recorded_crossing ports owner outside actual.1 actual.2 best (writes v j d owner best)

end Forest

noncomputable section NativeForest

open scoped NNReal
open ClosedPhysicalRoot (Book Ports)
open GraphForest (Root)
open LocalCopies (Copy)
open NativeCuts (Cut Clock)
open OriginalOutput (Graph Incident OriginalWalk IsDistance LocalCandidate)
open PhysicalBusiness (Body Batch GraphRows Row)
open ProxyCalendar (Fire)
local instance : Clock ℝ := ProxyCalendar.realClock

variable {T A V Id : Type*} [DecidableEq T] [DecidableEq A]
variable {g : Graph V ℝ≥0 Id} {point : T → V}

omit [DecidableEq A] in
private theorem work_keeps_slot (ports : Ports A T) (rows : GraphRows g point) (cuts : A → Cut ℝ)
    (a : A) (key : ℝ) (old : Book A T) (ticket : T) (order : PhysicalBusiness.Order) (p : ℝ≥0)
    (covered : DirectReceipts.Covers old.physical ticket order p) :
    DirectReceipts.Covers (ClosedPhysicalRoot.work ports rows cuts a key old).1.physical ticket order p := by
  let fire := ClosedPhysicalRoot.event ports a key old.next
  let gate := ClosedPhysicalRoot.gate ports cuts
  let snapshot := rows.passive gate fire old.physical
  exact ExteriorWrites.sends_keep fire snapshot (fun y => cuts (ports.destination y)) rows.batches
    (snapshot,[]) ticket order p (DirectReceipts.passive rows gate fire old.physical ticket order p covered)

/-- Physical slot offers survive the rest of the actual forest, even across
roots that open only when a forward scalar has been retained. -/
theorem forest_keeps_slot (rows : GraphRows g point) (seeds : List Nat) (roots : List (Root A T))
    (old : Book A T) (ticket : T) (order : PhysicalBusiness.Order) (p : ℝ≥0)
    (covered : DirectReceipts.Covers old.physical ticket order p) :
    DirectReceipts.Covers (GraphForest.run rows seeds roots old).physical ticket order p := by
  induction roots generalizing old with
  | nil => exact covered
  | cons r later ih =>
    by_cases openRoot : GraphForest.rootEnabled seeds old r.ports.root
    · simp only [GraphForest.run,ite_eq_left openRoot]
      apply ih
      exact GraphForest.pass r.ports rows
        (P := fun b => DirectReceipts.Covers b.physical ticket order p)
        (fun cuts a key b h => work_keeps_slot r.ports rows cuts a key b ticket order p h)
        _ id _ covered
    · simpa only [GraphForest.run,ite_eq_right openRoot] using ih old covered

/-- Only the actual source's initialization and registered direct writes
are needed to certify the hard-site output. -/
theorem hard_direct_exact (rows : GraphRows g point) (seeds : List Nat) (roots : List (Root A T))
    (src : V) (source : T) (atSource : point source = src) (ticket : T) (d : ℝ≥0)
    (best : IsDistance g src (point ticket) d)
    (observed : ticket = source ∨ ∃ r ∈ (GraphForest.run rows seeds roots
      (GraphForest.initial source)).samples, DirectReceipts.Written rows r ticket .direct d) :
    (GraphForest.run rows seeds roots (GraphForest.initial source)).physical.direct ticket = some d := by
  have sound := (GraphForest.actual_forest rows seeds roots src source atSource).1
  apply ExteriorWrites.exact_slot sound .direct best
  rcases observed with sourceTicket | ⟨r,seen,written⟩
  · subst ticket
    have sourceWalk : OriginalWalk g src (point source) 0 := atSource.symm ▸ OriginalOutput.Walk.nil
    have zero : d = 0 := le_antisymm (best.2 _ sourceWalk) zero_le
    subst d
    apply forest_keeps_slot rows seeds roots _ source .direct 0
    exact ⟨0, by simp [GraphForest.initial,PhysicalBusiness.initial,ExteriorWrites.slot,RawRetirement.write,
      RawRetirement.improved],le_refl _⟩
  · exact (DirectReceipts.forest rows seeds roots source).delivered r seen ticket .direct d written

/-- A direct writer or a terminal clone reads its own price from the
recorded callback, with the registered address checked in both cases. -/
def SnapshotDonor (batch : Batch g point) (r : Fire × Body T) (p : ℝ≥0) : Prop :=
  (batch.donor = .direct r.1.address ∧ r.2.direct batch.ticket = some p) ∨
  (batch.donor = .terminal r.1.address ∧ r.2.bank.done batch.ticket = some p)

omit [DecidableEq T] [DecidableEq A] in
theorem SnapshotDonor.fixed {batch : Batch g point} {r : Fire × Body T} {p : ℝ≥0}
    (has : SnapshotDonor batch r p) : ExteriorWrites.FixedSource batch r.1 r.2 p := by
  rcases has with ⟨address,price⟩ | ⟨address,price⟩
  · exact ExteriorWrites.direct_source batch r.1 r.2 p address price
  · exact ExteriorWrites.terminal_source batch r.1 r.2 p address price

/-- A recorded callback's own donor, together with its named writable row.
The witness can be obtained from either incoming direct prices or terminal
retirements of the actual passive phase. -/
def RecordedExterior (rows : GraphRows g point) (book : Book A T) (x : V) (y : T)
    (id : Id) (p w : ℝ≥0) : Prop :=
  ∃ r ∈ book.samples, ∃ batch ∈ rows.batches, point batch.ticket = x ∧ SnapshotDonor batch r p ∧
    ∃ edge : Incident g id (point batch.ticket) w (point y),
      Row.physical y id w edge .exterior ∈ batch.rows

omit [DecidableEq T] [DecidableEq A] in
theorem RecordedExterior.physical {rows : GraphRows g point} {book : Book A T} {x : V} {y : T}
    {id : Id} {p w : ℝ≥0} (seen : RecordedExterior rows book x y id p w) :
    Nonempty (GraphForest.Exterior rows book x y id p w) := by
  obtain ⟨r,sampled,b,installed,tail,donor,edge,registered⟩ := seen
  exact ⟨⟨r,sampled,b,installed,tail,donor.fixed,edge,registered⟩⟩

omit [DecidableEq T] [DecidableEq A] in
theorem RecordedExterior.covered {rows : GraphRows g point} {book : Book A T} {x : V} {y : T}
    {id : Id} {p w : ℝ≥0} (seen : RecordedExterior rows book x y id p w)
    (honors : GraphForest.Honors rows book) : RawRetirement.Covers (book.physical.exterior y) (p+w) := by
  obtain ⟨r,sampled,b,installed,_,donor,edge,registered⟩ := seen
  exact honors r sampled b installed p donor.fixed y id w edge registered

/-- A genuinely earlier direct write is read at its actual later callback.
The callback reads its own slot before sending the registered exterior row. -/
theorem recorded_exterior_of_direct (rows : GraphRows g point) (seeds : List Nat) (roots : List (Root A T))
    (src : V) (source : T) (atSource : point source = src) (writer receiver : Fire × Body T)
    (written : writer ∈ (GraphForest.run rows seeds roots (GraphForest.initial source)).samples)
    (sampled : receiver ∈ (GraphForest.run rows seeds roots (GraphForest.initial source)).samples)
    (earlier : writer.1.serial < receiver.1.serial)
    (batch : Batch g point) (installed : batch ∈ rows.batches)
    (address : batch.donor = .direct receiver.1.address) (y : T) (id : Id) (p w : ℝ≥0)
    (write : DirectReceipts.Written rows writer batch.ticket .direct p)
    (best : IsDistance g src (point batch.ticket) p)
    (edge : Incident g id (point batch.ticket) w (point y))
    (registered : Row.physical y id w edge .exterior ∈ batch.rows) :
    RecordedExterior rows (GraphForest.run rows seeds roots (GraphForest.initial source))
      (point batch.ticket) y id p w := by
  have value := DirectReceipts.exact rows seeds roots src source atSource writer receiver written sampled
    earlier batch.ticket .direct p write best
  exact ⟨receiver,sampled,batch,installed,rfl,.inl ⟨address,value⟩,edge,registered⟩

/-- Read hard labels from their designated direct slots. The soft solves
start from the exterior slots at their own original vertices. -/
def nativeLabels {n m b : Nat} (es : OriginalSSSP.Edges n m)
    (rows : GraphRows (ExecutionBridge.augmented es) (Copy.site (n := n)))
    (seeds : List Nat) (roots : List (Root A (Copy n))) (source : Copy n)
    (hard exterior : Fin n → Copy n) (body : Fin n → Option (Fin b))
    (sites : Vector (List (Fin n)) b) : Fin n → Option ℝ≥0 :=
  let result := GraphForest.run rows seeds roots (GraphForest.initial source)
  assemble (weightedRows es) (fun v => result.physical.exterior (exterior v))
    (fun v => result.physical.direct (hard v)) body sites

/-- Native correctness uses observed hard and tight-exit callbacks. The
witnessed last crossing is extracted from original shortestness and does
not require a supplied path or a chosen sequence of callbacks. -/
theorem native_assembly {n m b : Nat} (es : OriginalSSSP.Edges n m)
    (rows : GraphRows (ExecutionBridge.augmented es) (Copy.site (n := n)))
    (seeds : List Nat) (roots : List (Root A (Copy n))) (src : Fin n) (source : Copy n)
    (hard exterior : Fin n → Copy n) (hardAt : ∀ v, (hard v).site = v)
    (exteriorAt : ∀ v, (exterior v).site = v) (initialAt : hard src = source)
    (body : Fin n → Option (Fin b)) (sites : Vector (List (Fin n)) b)
    (sourceHard : body src = none) (enumerates : ∀ j x, body x = some j → x ∈ sites.get j)
    (hardWritten : ∀ v d, v ≠ src → body v = none → IsDistance (OriginalSSSP.Graph es) src v d →
      ∃ r ∈ (GraphForest.run rows seeds roots (GraphForest.initial source)).samples,
        DirectReceipts.Written rows r (hard v) .direct d)
    (crossed : ∀ x y i p w j, body x ≠ some j → body y = some j →
      Incident (OriginalSSSP.Graph es) i x w y → IsDistance (OriginalSSSP.Graph es) src x p →
      IsDistance (OriginalSSSP.Graph es) src y (p+w) →
      RecordedExterior rows (GraphForest.run rows seeds roots (GraphForest.initial source))
        x (exterior y) (.inl i) p w) :
    let answer := nativeLabels es rows seeds roots source hard exterior body sites
    (∀ v d, answer v = some d ↔ IsDistance (OriginalSSSP.Graph es) src v d) ∧
      (∀ v, answer v = none ↔ ¬ OriginalOutput.Reachable (OriginalSSSP.Graph es) src v) := by
  let result := GraphForest.run rows seeds roots (GraphForest.initial source)
  let hardPrice := fun v => result.physical.direct (hard v)
  let exteriorPrice := fun v => result.physical.exterior (exterior v)
  have atSource : source.site = src := initialAt ▸ hardAt src
  have actual := GraphForest.actual_forest rows seeds roots src source atSource
  have sound := ExecutionBridge.sound_augmented_iff.mp actual.1
  have attains (v : Fin n) (reachable : OriginalOutput.Reachable (OriginalSSSP.Graph es) src v) :
      ∃ d, IsDistance (OriginalSSSP.Graph es) src v d := by
    obtain ⟨z,walk⟩ := reachable
    obtain ⟨d,found,_⟩ := OriginalSSSP.reachable_label walk
    exact ⟨d,OriginalSSSP.exact_label found⟩
  have hardComplete (v : Fin n) (hardSite : body v = none) (d : ℝ≥0)
      (best : IsDistance (OriginalSSSP.Graph es) src v d) : hardPrice v = some d := by
    have distance : IsDistance (ExecutionBridge.augmented es) src (hard v).site d := by
      rw [hardAt]
      exact ExecutionBridge.augmented_distance_iff.mpr best
    apply hard_direct_exact rows seeds roots src source atSource (hard v) d distance
    by_cases sourceSite : v = src
    · simpa only [sourceSite] using Or.inl initialAt
    · exact .inr (hardWritten v d sourceSite hardSite best)
  have hardExact (v : Fin n) (hardSite : body v = none) (d : ℝ≥0) :
      hardPrice v = some d ↔ IsDistance (OriginalSSSP.Graph es) src v d := by
    refine ⟨?_,hardComplete v hardSite d⟩
    intro found
    have walk : OriginalWalk (OriginalSSSP.Graph es) src v d := by
      simpa only [hardAt] using sound.2.1 (hard v) d found
    obtain ⟨q,best⟩ := attains v ⟨d,walk⟩
    exact (Option.some.inj (found.symm.trans (hardComplete v hardSite q best))).symm ▸ best
  have exteriorSound (v : Fin n) (d : ℝ≥0) (stored : exteriorPrice v = some d) :
      OriginalWalk (OriginalSSSP.Graph es) src v d := by
    simpa only [exteriorAt] using sound.2.2 (exterior v) d stored
  refine assemble_spec le_antisymm (weightedRows_match es) hardPrice src body sites enumerates
    attains exteriorSound hardExact ?_
  intro v j d inside best
  have outside : body src ≠ some j := by simp [sourceHard]
  obtain ⟨x,y,id,p,w,q,excluded,included,prefixPath,edge,suffixPath,cost⟩ :=
    last_crossing best.1 outside inside
  have edgePath : OriginalWalk (OriginalSSSP.Graph es) x y w := by
    simpa only [Length.zero_add] using (OriginalOutput.Walk.snoc (.nil :
      OriginalWalk (OriginalSSSP.Graph es) x x 0) edge trivial)
  have headDistance : IsDistance (OriginalSSSP.Graph es) src y (p+w) :=
    shortest_prefix (.snoc prefixPath edge trivial) suffixPath.forget (cost.symm ▸ best)
  have tailDistance := shortest_prefix prefixPath edgePath headDistance
  have offer := (crossed x y id p w j excluded included edge tailDistance headDistance).covered actual.2
  have distance : IsDistance (ExecutionBridge.augmented es) src (exterior y).site (p+w) := by
    rw [exteriorAt]
    exact ExecutionBridge.augmented_distance_iff.mpr headDistance
  have exactOffer := ExteriorWrites.exact_slot actual.1 .exterior distance offer
  exact ⟨y,p+w,q,included,exactOffer,suffixPath,cost⟩

omit [DecidableEq A] in
/-- An admitted terminal exit uses whichever registered lift of a shortest
walk reaches its site. The actual passive run supplies its retired price
and the matching terminal batch supplies the named exterior write. -/
theorem recorded_exterior_of_due {n m : Nat} {es : OriginalSSSP.Edges n m}
    (marked : Fin n → Bool) (large : 2 ≤ n) {src x : Fin n} {d w : ℝ≥0}
    (best : IsDistance (OriginalSSSP.Graph es) src x d)
    (business : List (Batch (ExecutionBridge.augmented es) (Copy.site (n := n))))
    (gate : Fire → Copy n → ℝ≥0 → Bool) (fire : Fire) (old : Body (Copy n))
    (book : Book A (Copy n)) (y : Copy n) (id : Fin m)
    (sampled : (fire, (ExecutionBridge.rows es (OriginalLocal.graph es marked)
      (LocalAdmission.macroRow es (OriginalLocal.forest es marked)) business).passive gate fire old) ∈ book.samples)
    (ready : RawRetirement.ReadyState old.bank (fun c => c = LocalCopies.native src .inward)
      (ExecutionBridge.Tight es (OriginalLocal.graph es marked)
        (LocalAdmission.macroRow es (OriginalLocal.forest es marked)) src)
      (ExecutionBridge.truth es src) (fun c z => gate fire c z = true))
    (due : ∀ c, c.site = x → LocalCopies.legal (OriginalLocal.graph es marked) c → gate fire c d = true)
    (registered : ∀ c, c.site = x → LocalCopies.legal (OriginalLocal.graph es marked) c →
      ∃ b ∈ business, b.ticket = c ∧ b.donor = .terminal fire.address ∧
        ∃ e : Incident (ExecutionBridge.augmented es) (.inl id) b.ticket.site w y.site,
          Row.physical y (.inl id) w e .exterior ∈ b.rows) :
    let rows := ExecutionBridge.rows es (OriginalLocal.graph es marked)
      (LocalAdmission.macroRow es (OriginalLocal.forest es marked)) business
    RecordedExterior rows book x y (.inl id) d w := by
  let mesh := OriginalLocal.graph es marked
  let mac := LocalAdmission.macroRow es (OriginalLocal.forest es marked)
  let rows := ExecutionBridge.rows es mesh mac business
  let snap := rows.passive gate fire old
  obtain ⟨q,hq,bound⟩ := OriginalSSSP.reachable_label best.1
  have label : OriginalSSSP.labels es src x = some d :=
    le_antisymm bound (best.2 q (OriginalSSSP.exact_label hq).1) ▸ hq
  obtain ⟨c,atX,valid,path⟩ := ExecutionBridge.reachable_registered marked large label
  have atC : OriginalSSSP.labels es src c.site = some d := atX ▸ label
  have price : ExecutionBridge.truth es src c = d := by
    simp only [ExecutionBridge.truth,atC,Option.getD_some]
  have admitted : gate fire c (ExecutionBridge.truth es src c) = true := by
    rw [price]
    exact due c atX valid
  have retired := (ExecutionBridge.passive_protected business gate fire old ready).2
    (path.protected atC) admitted
  rw [price] at retired
  obtain ⟨batch,has,atTicket,address,edge,installed⟩ := registered c atX valid
  have batchPrice : snap.bank.done batch.ticket = some d := atTicket.symm ▸ retired
  exact ⟨(fire,snap),sampled,batch,has,(congrArg Copy.site atTicket).trans atX,
    .inr ⟨address,batchPrice⟩,edge,installed⟩

end NativeForest

noncomputable section CompactOutput

open scoped NNReal
open OriginalOutput (Graph OriginalWalk IsDistance)
open ExecutableFrontend (Packed SourceMask)

/-- The propagation input uses dense edge indices. The packed table keeps
the original IDs for the distance equivalence used during expansion. -/
def packedEdges {k m : Nat} {g : Graph (Fin k) ℝ≥0 (Fin m)} (packed : Packed g) :
    OriginalSSSP.Edges k packed.size := packed.rows.map Prod.snd

theorem packedEdges_graph {k m : Nat} {g : Graph (Fin k) ℝ≥0 (Fin m)} (packed : Packed g) :
    OriginalSSSP.Graph (packedEdges packed) = packed.graph := by
  funext i
  simp [packedEdges,ExecutableFrontend.Packed.graph,ExecutableFrontend.Packed.edge,Vector.get]

private theorem input_walk_to_packed {k m : Nat} {g : Graph (Fin k) ℝ≥0 (Fin m)}
    (packed : Packed g) {s t : Fin k} {d : ℝ≥0} (walk : OriginalWalk g s t d) :
    OriginalWalk (OriginalSSSP.Graph (packedEdges packed)) s t d := by
  rw [packedEdges_graph]
  induction walk with
  | nil => exact .nil
  | snoc _ edge _ ih =>
    obtain ⟨e,read,cost,ends⟩ := edge
    obtain ⟨j,atJ⟩ := (packed.complete _ _).mp read
    have stored : packed.graph j = some e := congrArg (some ∘ Prod.snd) atJ
    exact .snoc ih ⟨e,stored,cost,ends⟩ trivial

/-- Exact labels over the packed propagation graph yield a checked original
distance vector and shortest-path tree using the retained dense address map. -/
theorem finish_packed_checked {n m : Nat} {edges : ExecutableFrontend.InputEdges n m ℝ≥0} {s : Fin n}
    (mask : SourceMask edges s) (ready : mask.Quotient)
    (answer : EndToEndOutput.CompactVertex mask → Option ℝ≥0)
    (verified : ∀ v d, answer v = some d ↔ IsDistance (OriginalSSSP.Graph (packedEdges ready.packed))
      (mask.addresses.owner s) v d) :
    OutputChecker.check (EndToEndOutput.finishWith mask ready.addresses (Vector.ofFn answer)) s = true := by
  apply EndToEndOutput.finishWith_checked mask ready.addresses ready.addresses_eq _ le_antisymm
  apply EndToEndOutput.compactLabels_of_packed mask ready.packed
  intro v
  obtain ⟨p,path⟩ := mask.compact_connected v
  obtain ⟨d,found,_⟩ := OriginalSSSP.reachable_label (input_walk_to_packed ready.packed path)
  have best := OriginalSSSP.exact_label found
  have label := (verified v d).mpr best
  exact ⟨d,(Vector.getElem_ofFn v.isLt).trans label,packedEdges_graph ready.packed ▸ best⟩

/-- Complete the native callback run from its recorded hard and exterior
writes, expand the quotient labels, and check the original-edge tree. -/
theorem finish_native_checked {n m b : Nat} {A : Type*} [DecidableEq A]
    {edges : ExecutableFrontend.InputEdges n m ℝ≥0} {s : Fin n}
    (mask : SourceMask edges s) (ready : mask.Quotient)
    (rows : PhysicalBusiness.GraphRows (ExecutionBridge.augmented (packedEdges ready.packed))
      LocalCopies.Copy.site)
    (seeds : List Nat) (roots : List (GraphForest.Root A (LocalCopies.Copy
      (ExecutableFrontend.fixedPoints mask.projection).length)))
    (source : LocalCopies.Copy (ExecutableFrontend.fixedPoints mask.projection).length)
    (hard exterior : EndToEndOutput.CompactVertex mask → LocalCopies.Copy
      (ExecutableFrontend.fixedPoints mask.projection).length)
    (hardAt : ∀ v, (hard v).site = v) (exteriorAt : ∀ v, (exterior v).site = v)
    (initialAt : hard (mask.addresses.owner s) = source)
    (body : EndToEndOutput.CompactVertex mask → Option (Fin b))
    (sourceHard : body (mask.addresses.owner s) = none)
    (hardWritten : let g := OriginalSSSP.Graph (packedEdges ready.packed)
      let src := mask.addresses.owner s
      ∀ v d, v ≠ src → body v = none → IsDistance g src v d →
        ∃ r ∈ (GraphForest.run rows seeds roots (GraphForest.initial source)).samples,
          DirectReceipts.Written rows r (hard v) .direct d)
    (crossed : let g := OriginalSSSP.Graph (packedEdges ready.packed)
      let src := mask.addresses.owner s
      ∀ x y i p w j, body x ≠ some j → body y = some j →
        OriginalOutput.Incident g i x w y → IsDistance g src x p → IsDistance g src y (p+w) →
        RecordedExterior rows (GraphForest.run rows seeds roots (GraphForest.initial source))
          x (exterior y) (.inl i) p w) :
    let answer := nativeLabels (packedEdges ready.packed) rows seeds roots source hard exterior body (bodySites body)
    OutputChecker.check (EndToEndOutput.finishWith mask ready.addresses (Vector.ofFn answer)) s = true :=
  finish_packed_checked mask ready _
    (native_assembly (packedEdges ready.packed) rows seeds roots (mask.addresses.owner s) source
      hard exterior hardAt exteriorAt initialAt body (bodySites body) sourceHard
      (fun j x => (bodySites_mem body j x).mpr) hardWritten crossed).1

end CompactOutput

end UndirectedSSSP.BodyAssembly
