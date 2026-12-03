import Std

/-! Warm hanging regions on a static heavy path (§9). Branches have positive
depths. A callback following the heavy path to its end may use its full
length as its exit depth for these comparisons. -/

namespace UndirectedSSSP.WarmDepths

/-- Depths strictly above the old cursor and up to the new one. -/
def crossed (lo hi : Nat) : List Nat := List.range' (lo+1) (hi-lo)

@[simp] theorem mem_crossed {d lo hi : Nat} : d ∈ crossed lo hi ↔ lo < d ∧ d ≤ hi := by
  simp only [crossed, List.mem_range'_1]
  omega

@[simp] theorem length_crossed (lo hi : Nat) : (crossed lo hi).length = hi-lo := by
  simp [crossed]

private theorem count_crossed (lo hi d : Nat) :
    (crossed lo hi).count d = if lo < d ∧ d ≤ hi then 1 else 0 := by
  have distinct : (crossed lo hi).Nodup := List.nodup_range' ..
  simpa only [mem_crossed] using (distinct.count (a := d))

def peak : List Nat → Nat
  | [] => 0
  | d::ds => max d (peak ds)

theorem peak_le {ds : List Nat} {bound : Nat} (small : ∀ d ∈ ds, d ≤ bound) :
    peak ds ≤ bound := by
  induction ds with
  | nil => exact Nat.zero_le _
  | cons d ds ih =>
    exact Nat.max_le.mpr ⟨small d List.mem_cons_self, ih (fun x hx => small x (.tail _ hx))⟩

private theorem le_max_iff (a b c : Nat) : a ≤ max b c ↔ a ≤ b ∨ a ≤ c := by omega

theorem le_peak_iff {t : Nat} (ht : 0 < t) (ds : List Nat) :
    t ≤ peak ds ↔ ∃ d ∈ ds, t ≤ d := by
  induction ds with
  | nil => simp [peak, Nat.not_le_of_lt ht]
  | cons d ds ih =>
    simp only [peak, le_max_iff, ih, List.mem_cons]
    constructor
    · rintro (atHead | ⟨x,hx,high⟩)
      · exact ⟨d,Or.inl rfl,atHead⟩
      · exact ⟨x,Or.inr hx,high⟩
    · rintro ⟨x,rfl | hx,high⟩
      · exact Or.inl high
      · exact Or.inr ⟨x,hx,high⟩

/-- The reverse pass computes the inclusive future maximum once per visit. -/
private def suffixes : List Nat → Nat × List (Nat × Nat)
  | [] => (0,[])
  | d::ds =>
    let later := suffixes ds
    let high := max d later.1
    (high,(d,high)::later.2)

private theorem suffixes_peak (ds : List Nat) : (suffixes ds).1 = peak ds := by
  induction ds with
  | nil => rfl
  | cons d ds ih => simp only [suffixes,peak,ih]

structure Visit where
  exitDepth : Nat
  past : Nat
  future : Nat
  previous : Nat
  deriving Repr

def Visit.limit (v : Visit) := min v.past v.future

def Visit.entering (v : Visit) := crossed v.previous v.limit

def Visit.leaving (v : Visit) := crossed v.limit v.previous

/-- Between observations only the changed interval is enumerated. At the end
the remaining warm depths are released by one final interval. -/
structure Sweep where
  visits : List Visit
  finalRelease : List Nat
  deriving Repr

private def forward (past previous : Nat) : List (Nat × Nat) → Sweep
  | [] => ⟨[],crossed 0 previous⟩
  | (d,future)::ds =>
    let seen := max past d
    let visit : Visit := ⟨d,seen,future,previous⟩
    let tail := forward seen visit.limit ds
    ⟨visit::tail.visits,tail.finalRelease⟩

def resume (past previous : Nat) (depths : List Nat) : Sweep :=
  forward past previous (suffixes depths).2

@[simp] theorem resume_nil (past previous : Nat) :
    resume past previous [] = ⟨[],crossed 0 previous⟩ := rfl

theorem resume_cons (past previous d : Nat) (ds : List Nat) :
    let v : Visit := ⟨d,max past d,max d (peak ds),previous⟩
    let tail := resume v.past v.limit ds
    resume past previous (d::ds) = ⟨v::tail.visits,tail.finalRelease⟩ := by
  simp only [resume,suffixes,forward,suffixes_peak]

def run (depths : List Nat) : Sweep := resume 0 0 depths

private theorem forward_at (pre : List Nat) (d : Nat) (post : List Nat) (past previous : Nat) :
    ∃ v, (forward past previous (suffixes (pre ++ d::post)).2).visits[pre.length]? = some v ∧
      v.exitDepth = d ∧ v.past = max past (max (peak pre) d) ∧ v.future = max d (peak post) := by
  induction pre generalizing past previous with
  | nil =>
    simp only [List.nil_append,List.length_nil,suffixes,forward,List.getElem?_cons_zero]
    exact ⟨_,rfl,rfl,by simp [peak],by rw [suffixes_peak]⟩
  | cons x xs ih =>
    simp only [List.cons_append,List.length_cons,suffixes,forward,List.getElem?_cons_succ]
    obtain ⟨v,found,exit,seen,later⟩ := ih (max past x) _
    exact ⟨v,found,exit,by simpa only [peak,Nat.max_assoc] using seen,later⟩

/-- The reported status at a chronological callback includes that callback
in both maxima. A depth is warm exactly when it has witnesses on both sides. -/
theorem visit_at (pre : List Nat) (d : Nat) (post : List Nat) :
    ∃ v, (run (pre ++ d::post)).visits[pre.length]? = some v ∧ v.exitDepth = d ∧
      v.past = max (peak pre) d ∧ v.future = max d (peak post) ∧
      (∀ t, 0 < t → (t ≤ v.limit ↔
        (t ≤ d ∨ ∃ x ∈ pre, t ≤ x) ∧ (t ≤ d ∨ ∃ x ∈ post, t ≤ x))) := by
  obtain ⟨v,found,exit,seen,later⟩ := forward_at pre d post 0 0
  rw [Nat.zero_max] at seen
  refine ⟨v,found,exit,seen,later,?_⟩
  intro t ht
  simp only [Visit.limit,seen,later,Nat.le_min,le_max_iff,le_peak_iff ht]
  grind

theorem cold_deeper (pre : List Nat) (d : Nat) (post : List Nat) {v : Visit}
    (actual : (run (pre ++ d::post)).visits[pre.length]? = some v) {t : Nat}
    (cold : v.limit < t) : d < t := by
  obtain ⟨w,atTime,_,seen,later,_⟩ := visit_at pre d post
  have eq : w = v := Option.some.inj (atTime.symm.trans actual)
  subst v
  unfold Visit.limit at cold
  rw [seen,later] at cold
  omega

private theorem forward_size (ds : List Nat) (past previous : Nat) :
    (forward past previous (suffixes ds).2).visits.length = ds.length := by
  induction ds generalizing past previous with
  | nil => rfl
  | cons d ds ih => simp only [suffixes,forward,List.length_cons,ih]

@[simp] theorem visits_length (ds : List Nat) : (run ds).visits.length = ds.length :=
  forward_size ds 0 0

/-- The actual depth lists emitted while warming and cooling. -/
def Sweep.entries (s : Sweep) := s.visits.flatMap Visit.entering

def Sweep.releases (s : Sweep) := s.visits.flatMap Visit.leaving ++ s.finalRelease

private theorem forward_work (ds : List Nat) (past previous : Nat)
    (old : previous ≤ past) (next : min past (peak ds) ≤ previous) :
    let s := forward past previous (suffixes ds).2
    s.entries.length + past = max past (peak ds) ∧
      s.releases.length + past = previous + max past (peak ds) := by
  induction ds generalizing past previous with
  | nil => simp [suffixes,forward,Sweep.entries,Sweep.releases,peak]
  | cons d ds ih =>
    let seen := max past d
    let high := max d (peak ds)
    let level := min seen high
    change min past high ≤ previous at next
    have upper : level ≤ seen := Nat.min_le_left _ _
    have lower : min seen (peak ds) ≤ level := by dsimp [level,high]; omega
    have entry : level-previous = seen-past := by dsimp [level,seen,high] at *; omega
    obtain ⟨entries,releases⟩ := ih seen level upper lower
    simp only [Sweep.entries,Sweep.releases,suffixes,forward,List.flatMap_cons,List.length_append,
      Visit.entering,Visit.leaving,Visit.limit,peak,suffixes_peak,length_crossed] at entries releases ⊢
    let tail := forward seen level (suffixes ds).2
    change (tail.visits.flatMap Visit.entering).length + seen = max seen (peak ds) at entries
    change (tail.visits.flatMap Visit.leaving).length + tail.finalRelease.length + seen =
      level + max seen (peak ds) at releases
    change level - previous + (tail.visits.flatMap Visit.entering).length + past = max past high ∧
      previous - level + (tail.visits.flatMap Visit.leaving).length + tail.finalRelease.length + past =
        previous + max past high
    have roof : max seen (peak ds) = max past high := Nat.max_assoc ..
    have grows : past ≤ seen := Nat.le_max_left _ _
    omega

/-- With the terminal cleanup, the exact total is one entry and one release
per reached depth, irrespective of how many callbacks revisit that depth. -/
theorem transition_work (ds : List Nat) :
    (run ds).entries.length = peak ds ∧ (run ds).releases.length = peak ds := by
  simpa only [run,resume,Nat.add_zero,Nat.zero_add,Nat.zero_max] using
    forward_work ds 0 0 (Nat.le_refl _) (by simp)

private theorem forward_count (ds : List Nat) (t past previous : Nat) (pos : 0 < t)
    (old : previous ≤ past) (next : min past (peak ds) ≤ previous) :
    let s := forward past previous (suffixes ds).2
    s.entries.count t = (if past < t ∧ t ≤ peak ds then 1 else 0) ∧
      s.releases.count t = (if t ≤ previous ∨ (past < t ∧ t ≤ peak ds) then 1 else 0) := by
  induction ds generalizing past previous with
  | nil =>
    simp [suffixes,forward,Sweep.entries,Sweep.releases,peak,count_crossed,pos,Nat.not_le_of_lt pos]
  | cons d ds ih =>
    let seen := max past d
    let high := max d (peak ds)
    let level := min seen high
    change min past high ≤ previous at next
    have upper : level ≤ seen := Nat.min_le_left _ _
    have lower : min seen (peak ds) ≤ level := by dsimp [level,high]; omega
    obtain ⟨entries,releases⟩ := ih seen level upper lower
    simp only [suffixes,forward,Sweep.entries,Sweep.releases,List.flatMap_cons,List.count_append,
      Visit.entering,Visit.leaving,Visit.limit,peak,suffixes_peak,count_crossed] at entries releases ⊢
    change (if previous < t ∧ t ≤ level then 1 else 0) + _ = (if past < t ∧ t ≤ high then 1 else 0) ∧
      (if level < t ∧ t ≤ previous then 1 else 0) + _ + _ =
        (if t ≤ previous ∨ (past < t ∧ t ≤ high) then 1 else 0)
    rw [entries,Nat.add_assoc,releases]
    dsimp [level,seen,high] at *
    (repeat' split) <;> omega

/-- Every reached position occurs once in each emitted list. This includes
an insertion at the first observation and release after the last one. -/
theorem transition_once (ds : List Nat) (t : Nat) (pos : 0 < t) :
    (run ds).entries.count t = (if t ≤ peak ds then 1 else 0) ∧
    (run ds).releases.count t = (if t ≤ peak ds then 1 else 0) := by
  simpa [run,resume,pos,Nat.not_le_of_lt pos] using
    forward_count ds t 0 0 pos (Nat.le_refl _) (by simp)

theorem path_work (ds : List Nat) (width : Nat) (bound : ∀ d ∈ ds, d ≤ width) :
    (run ds).visits.length + (run ds).entries.length + (run ds).releases.length ≤ ds.length + 2*width := by
  obtain ⟨entries,releases⟩ := transition_work ds
  rw [visits_length,entries,releases]
  have roof := peak_le bound
  omega

end UndirectedSSSP.WarmDepths
