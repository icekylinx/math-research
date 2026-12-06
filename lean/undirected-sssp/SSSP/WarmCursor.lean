import SSSP.WarmDepths

/-! An online cursor for the warm prefix of a heavy path. Registration needs
the multiset of exit depths. Each callback removes its own occurrence and
finds the next maximum by moving the cursor down through empty buckets. -/

namespace UndirectedSSSP.WarmCursor

open WarmDepths (peak Visit Sweep)

private def read (a : Array Nat) (i : Nat) := a[i]?.getD 0

private theorem read_set (a : Array Nat) (i j z : Nat) (inside : i < a.size) :
    read (a.setIfInBounds i z) j = if j = i then z else read a j := by
  by_cases eq : j = i
  · subst j
    simp [read,Array.getElem?_setIfInBounds_self_of_lt inside]
  · simp [read,Array.getElem?_setIfInBounds_ne (Ne.symm eq),eq]

private def insert (a : Array Nat) (d : Nat) := a.setIfInBounds d (read a d+1)

private theorem fill_counts (a : Array Nat) (roster : List Nat) (j : Nat)
    (inside : ∀ d ∈ roster, d < a.size) :
    read (roster.foldl insert a) j = read a j + roster.count j := by
  induction roster generalizing a with
  | nil => simp
  | cons d ds ih =>
    have hd := inside d List.mem_cons_self
    have tail : ∀ k ∈ ds, k < (insert a d).size := by
      simpa only [insert,Array.size_setIfInBounds] using
        (fun k (hk : k∈ds) => inside k (List.mem_cons_of_mem _ hk))
    rw [List.foldl_cons,ih _ tail]
    unfold insert
    rw [read_set _ _ _ _ hd]
    by_cases eq : j = d
    · subst j; simp [Nat.add_assoc,Nat.add_comm 1]
    · simp [eq,List.count_cons_of_ne (Ne.symm eq)]

/-- `past` is inclusive of all previous callbacks. `high` is the largest
pending depth before the next callback, or zero for an empty roster. -/
structure Cursor where
  buckets : Array Nat
  high : Nat
  past : Nat
  previous : Nat

def prepare (width : Nat) (registered : List Nat) : Cursor :=
  ⟨registered.foldl insert (Array.replicate (width+1) 0),peak registered,0,0⟩

/-- Return the new maximum and count the bucket probes. Zero is a sentinel
and requires no probe even when callbacks at depth zero are still pending. -/
def seek (buckets : Array Nat) : Nat → Nat × Nat
  | 0 => (0,0)
  | h+1 =>
    if read buckets (h+1) = 0 then
      let below := seek buckets h
      (below.1,below.2+1)
    else (h+1,1)

theorem seek_work (buckets : Array Nat) (old : Nat) :
    (seek buckets old).1 + (seek buckets old).2 ≤ old+1 := by
  induction old with
  | zero => simp [seek]
  | succ h ih =>
    simp only [seek]
    split <;> omega

private theorem member_le {d : Nat} {ds : List Nat} (found : d ∈ ds) : d ≤ peak ds := by
  cases d with
  | zero => exact Nat.zero_le _
  | succ d => exact (WarmDepths.le_peak_iff (Nat.zero_lt_succ _) ds).mpr ⟨_,found,Nat.le_refl _⟩

private theorem seek_exact (a : Array Nat) (ds : List Nat) (old : Nat)
    (counts : ∀ j, read a j = ds.count j) (upper : peak ds ≤ old) :
    (seek a old).1 = peak ds := by
  induction old with
  | zero => change 0 = peak ds; omega
  | succ h ih =>
    by_cases empty : read a (h+1) = 0
    · have absent : h+1 ∉ ds := List.count_eq_zero.mp ((counts _).symm.trans empty)
      have lower : peak ds ≤ h := by
        apply WarmDepths.peak_le
        intro d found
        have bound := Nat.le_trans (member_le found) upper
        have ne : d ≠ h+1 := fun eq => absent (eq ▸ found)
        omega
      simpa only [seek,empty,ite_true] using ih lower
    · have occurs : h+1 ∈ ds := List.count_pos_iff.mp (by rw [← counts]; omega)
      have top := Nat.le_antisymm (member_le occurs) upper
      simpa only [seek,empty,ite_false] using top

structure Step where
  visit : Visit
  cursor : Cursor
  probes : Nat

/-- This entry point sees only the current exit and the retained counters. -/
def observe (cur : Cursor) (d : Nat) : Step :=
  let v : Visit := ⟨d,max cur.past d,cur.high,cur.previous⟩
  let buckets := cur.buckets.setIfInBounds d (read cur.buckets d-1)
  let next := seek buckets cur.high
  ⟨v,⟨buckets,next.1,v.past,v.limit⟩,next.2⟩

structure Playback where
  sweep : Sweep
  probes : Nat

/-- Drive the online entry point by the actual callback stream. -/
def replay (cur : Cursor) : List Nat → Playback
  | [] => ⟨⟨[],WarmDepths.crossed 0 cur.previous⟩,0⟩
  | d::ds =>
    let step := observe cur d
    let rest := replay step.cursor ds
    ⟨⟨step.visit::rest.sweep.visits,rest.sweep.finalRelease⟩,step.probes+rest.probes⟩

theorem replay_probes (cur : Cursor) (ds : List Nat) :
    (replay cur ds).probes ≤ ds.length+cur.high := by
  induction ds generalizing cur with
  | nil => simp [replay]
  | cons d ds ih =>
    have next := ih (observe cur d).cursor
    have cursor := seek_work (cur.buckets.setIfInBounds d (read cur.buckets d-1)) cur.high
    change (observe cur d).cursor.high+(observe cur d).probes ≤ cur.high+1 at cursor
    change (observe cur d).probes+(replay (observe cur d).cursor ds).probes ≤ ds.length+1+cur.high
    omega

private theorem replay_exact (cur : Cursor) (ds : List Nat)
    (counts : ∀ j, read cur.buckets j = ds.count j) (upper : cur.high = peak ds)
    (fits : ∀ d ∈ ds, d < cur.buckets.size) :
    (replay cur ds).sweep = WarmDepths.resume cur.past cur.previous ds := by
  induction ds generalizing cur with
  | nil => rfl
  | cons d ds ih =>
    let st := observe cur d
    have room := fits d List.mem_cons_self
    have nextCounts (j : Nat) : read st.cursor.buckets j = ds.count j := by
      change read (cur.buckets.setIfInBounds d (read cur.buckets d-1)) j = _
      rw [read_set _ _ _ _ room]
      by_cases eq : j = d
      · subst j; simp [counts]
      · simp [eq,counts,List.count_cons_of_ne (Ne.symm eq)]
    have nextHigh : st.cursor.high = peak ds := by
      apply seek_exact _ ds _ nextCounts
      rw [upper]
      exact Nat.le_max_right _ _
    have nextFits : ∀ j ∈ ds, j < st.cursor.buckets.size := by
      intro j member
      exact (Array.size_setIfInBounds ..).symm ▸ fits j (List.mem_cons_of_mem _ member)
    have eq := ih st.cursor nextCounts nextHigh nextFits
    change (⟨st.visit :: (replay st.cursor ds).sweep.visits,(replay st.cursor ds).sweep.finalRelease⟩ : Sweep) = _
    rw [eq,WarmDepths.resume_cons]
    change cur.high = max d (peak ds) at upper
    simp only [st,observe,upper]

private theorem peak_perm {xs ys : List Nat} (eq : xs.Perm ys) : peak xs = peak ys := by
  induction eq with
  | nil => rfl
  | cons _ _ ih => simp only [peak,ih]
  | swap => simp only [peak,Nat.max_left_comm]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Any callback order exhausting the registered multiset yields exactly
the reference warm statuses and transitions. The terminal maximum search
over the whole stream costs at most one probe per callback plus the width.
Registration uses one bucket increment per member of the original roster. -/
theorem registered_replay (width : Nat) (registered actual : List Nat)
    (bounded : ∀ d ∈ registered, d ≤ width) (complete : registered.Perm actual) :
    let out := replay (prepare width registered) actual
    out.sweep = WarmDepths.run actual ∧ out.probes ≤ actual.length+width := by
  let empty := Array.replicate (width+1) 0
  have inside (d : Nat) (h : d ∈ registered) : d < empty.size := by
    simpa only [empty,Array.size_replicate] using Nat.lt_succ_of_le (bounded d h)
  have size (xs : List Nat) (a : Array Nat) : (xs.foldl insert a).size = a.size := by
    induction xs generalizing a with
    | nil => rfl
    | cons d ds ih => simp [ih,insert]
  have counts (j : Nat) : read (prepare width registered).buckets j = actual.count j := by
    change read (registered.foldl insert empty) j = _
    rw [fill_counts empty registered j inside,complete.count_eq]
    have zero : read empty j = 0 := by
      by_cases bound : j < width+1
      · simp [empty,read,Array.getElem?_eq_getElem (by simpa [empty] using bound : j < empty.size),
          Array.getElem_replicate]
      · simp [empty,read,Array.getElem?_eq_none_iff.mpr (by simpa [empty] using Nat.le_of_not_lt bound : empty.size ≤ j)]
    rw [zero,Nat.zero_add]
  have fits (d : Nat) (h : d ∈ actual) : d < (prepare width registered).buckets.size := by
    change d < (registered.foldl insert empty).size
    rw [size]
    exact inside d (complete.mem_iff.mpr h)
  refine ⟨replay_exact _ _ counts (peak_perm complete) fits,?_⟩
  exact Nat.le_trans (replay_probes (prepare width registered) actual)
    (Nat.add_le_add_left (WarmDepths.peak_le bounded) _)

end UndirectedSSSP.WarmCursor
