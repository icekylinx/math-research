import SSSP.ThresholdCalendar

/-! Single-source threshold queries on an arbitrary finite adjacency table.
An artificial seed above the query cutoff implements the infinite entries
using only finite registers. -/
namespace UndirectedSSSP.SingleSource
open UndirectedSSSP.Hardening
open UndirectedSSSP.ThresholdCalendar
variable {D : Type u} [Length D] [DecidableRel ((· ≤ ·) : D → D → Prop)]
variable {V : Type v} [DecidableEq V]

def edge (adj : V → List (V × D)) (x : V) (w : D) (y : V) : Prop := (y,w) ∈ adj x

def seed (s : V) (outside : D) (v : V) := if v=s then 0 else outside

omit [DecidableRel ((· ≤ ·) : D → D → Prop)] in
theorem source_offer {adj : V → List (V × D)} {s v : V} {outside p : D}
    (w : Walk (edge adj) s v p) : SeedPath adj (seed s outside) v p := by
  induction w with
  | nil =>
    simpa [seed] using
      (OfferPath.start (adj := adj) (seed := seed s outside) (extra := fun _ _ => False) s)
  | snoc w e ih => exact .step ih e

omit [DecidableRel ((· ≤ ·) : D → D → Prop)] in
theorem offer_source {adj : V → List (V × D)} {s v : V} {outside p cap : D}
    (high : ¬outside ≤ cap)
    (w : SeedPath adj (seed s outside) v p) (within : p ≤ cap) :
    Walk (edge adj) s v p := by
  induction w with
  | start x =>
    by_cases h : x=s
    · subst x
      simpa [seed] using (Walk.nil (edge := edge adj) (s := s))
    · exact (high (by simpa [seed,h] using within)).elim
  | arrival bad => exact bad.elim
  | @step x price y wt earlier inc ih =>
    have le : price ≤ price+wt := by
      have h := Length.add_mono (Length.refl price) (Length.nonneg wt)
      simpa only [Length.add_zero] using h
    exact .snoc (ih (Length.trans le within)) inc

theorem sweep_honest (adj : V → List (V × D)) (val : V → D) (test : D → Bool)
    (n : Nat) (st : State V D) (h : Honest adj val st.label (fun _ _ => False)) :
    Honest adj val (sweep adj test n st).label (fun _ _ => False) := by
  induction n generalizing st with
  | zero => exact h
  | succ n ih =>
    simp only [sweep]
    split
    · exact h
    · split
      · apply ih
        apply relax_honest h
      · exact h

def query {n : Nat} (adj : Fin n → List (Fin n × D)) (s : Fin n)
    (cap outside : D) (v : Fin n) : Option D :=
  let out := solveAtom adj (seed s outside) cap true
  if out.label v ≤ cap then some (out.label v) else none

theorem query_spec {n : Nat} (adj : Fin n → List (Fin n × D)) (s v : Fin n)
    (cap outside : D) (high : ¬outside ≤ cap) (price : D) :
    query adj s cap outside v = some price →
    Walk (edge adj) s v price ∧ price ≤ cap ∧ ∀ q, Walk (edge adj) s v q → price ≤ q := by
  let init : State (Fin n) D := ⟨List.finRange n,seed s outside⟩
  let out := solveAtom adj (seed s outside) cap true
  have honest : Honest adj (seed s outside) out.label (fun _ _ => False) :=
    sweep_honest adj _ _ n init (fun x => .start x)
  intro h
  change (if out.label v ≤ cap then some (out.label v) else none) = some price at h
  split at h <;> rename_i test
  · have eq := Option.some.inj h
    have seedpath := honest v
    have trueWalk := offer_source high seedpath test
    have cert := solveAtom_correct adj (seed s outside) cap true seedpath
      (by simp [ThresholdCalendar.within,test])
    exact eq ▸ ⟨trueWalk,test,fun _ w => cert.2.2 (source_offer w)⟩
  · contradiction

theorem query_exists {n : Nat} (adj : Fin n → List (Fin n × D)) (s v : Fin n)
    (cap outside : D) {p : D} (path : Walk (edge adj) s v p) (small : p ≤ cap) :
    ∃ label, query adj s cap outside v = some label := by
  have cert := solveAtom_correct adj (seed s outside) cap true (source_offer path)
    (by simp [ThresholdCalendar.within,small])
  have bound := Length.trans (cert.2.2 (source_offer path)) small
  exact ⟨(solveAtom adj (seed s outside) cap true).label v,by simp [query,bound]⟩

end UndirectedSSSP.SingleSource
