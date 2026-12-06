import NativeBranchPieceHorizons

/-! One pass over already integer-ordered representative slots groups
equal widths without allocating a piece-by-rank rectangular table.
Each nonempty group retains precisely its original subsequence. -/
namespace UndirectedSSSP.NativeBranchWidthRuns
structure Run (A : Type*) where
  first : A
  tail : List A

def Run.sites (r : Run A) := r.first::r.tail

def groups (rank : A→Nat) : List A→List (Run A)
  | [] => []
  | x::xs =>
    match groups rank xs with
    | [] => [⟨x,[]⟩]
    | r::rs => if rank x=rank r.first then ⟨x,r.sites⟩::rs else ⟨x,[]⟩::r::rs

theorem expand (rank : A→Nat) (xs : List A) : (groups rank xs).flatMap Run.sites=xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases eq : groups rank xs with
    | nil =>
      rw [eq] at ih
      simpa [groups,eq,Run.sites] using congrArg (List.cons x) ih
    | cons r rs =>
      rw [eq,List.flatMap_cons] at ih
      simp only [groups,eq]; split <;> simp [Run.sites,List.flatMap_cons,←ih]

theorem level (rank : A→Nat) (xs : List A) {r : Run A} (mem : r∈groups rank xs) {x} (here : x∈r.sites) : rank x=rank r.first := by
  induction xs generalizing x r with
  | nil => contradiction
  | cons y ys ih =>
    rw [groups] at mem
    cases eq : groups rank ys with
    | nil =>
      simp only [eq] at mem
      obtain rfl := List.mem_singleton.mp mem
      exact congrArg rank (List.mem_singleton.mp here)
    | cons a ls =>
      simp only [eq] at mem
      split at mem
      next same =>
        rcases List.mem_cons.mp mem with rfl|later
        · rcases List.mem_cons.mp here with rfl|tail
          · rfl
          · exact (ih (eq ▸ List.mem_cons_self) tail).trans same.symm
        · exact ih (eq ▸ List.mem_cons_of_mem _ later) here
      next diff =>
        rcases List.mem_cons.mp mem with rfl|earlier
        · exact congrArg rank (List.mem_singleton.mp here)
        · exact ih (eq ▸ earlier) here

theorem ordered (rank : A→Nat) (xs : List A) (sorted : xs.Pairwise (fun x y => rank x≤rank y)) :
    (groups rank xs).Pairwise (fun a b => rank a.first<rank b.first) := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    obtain ⟨first,rest⟩ := List.pairwise_cons.mp sorted
    have lower {r : Run A} (present : r∈groups rank xs) : rank x≤rank r.first := by
      apply first
      rw [←expand rank xs]
      exact List.mem_flatMap.mpr ⟨r,present,List.mem_cons_self⟩
    cases eq : groups rank xs with
    | nil => simp [groups,eq]
    | cons r rs =>
      have old := ih rest
      rw [eq,List.pairwise_cons] at old
      have atR : r∈groups rank xs := eq ▸ List.mem_cons_self
      simp only [groups,eq]
      split
      next same =>
        apply List.pairwise_cons.mpr ⟨?_,old.2⟩
        intro b after_
        exact same ▸ old.1 b after_
      next diff =>
        apply List.pairwise_cons.mpr ⟨?_,List.pairwise_cons.mpr old⟩
        intro b inside
        have strict := lt_of_le_of_ne (lower atR) diff
        rcases List.mem_cons.mp inside with rfl|late
        · exact strict
        · exact strict.trans (old.1 b late)

theorem extracts (rank : A→Nat) {xs : List A} (sorted : xs.Pairwise (fun x y => rank x≤rank y)) {r : Run A} (hit : r∈groups rank xs) :
    xs.filter (fun x => decide (rank x=rank r.first))=r.sites := by
  classical
  let rs := groups rank xs
  let key := fun z : Run A => rank z.first
  have nd : (rs.map key).Nodup := by
    exact List.pairwise_map.mpr ((ordered rank xs sorted).imp (fun h => ne_of_lt h))
  have same (v : Run A) (hv : v∈rs) : v.sites.filter (fun x => decide (rank x=key r))=if key v=key r then v.sites else [] := by
    by_cases eq : key v=key r
    · rw [ite_eq_left eq,List.filter_eq_self]
      exact fun x member => decide_eq_true ((level rank xs hv member).trans eq)
    · rw [ite_eq_right eq,List.filter_eq_nil_iff]
      exact fun x member => by simp only [decide_eq_true_eq];exact fun h => eq ((level rank xs hv member).symm.trans h)
  have one (vs : List (Run A)) (all : vs⊆rs) (unique : (vs.map key).Nodup) :
      (vs.flatMap Run.sites).filter (fun x => decide (rank x=key r))=if r∈vs then r.sites else [] := by
    classical
    induction vs with
    | nil => simp
    | cons x vs ih =>
      have dis := List.nodup_cons.mp unique
      have lr := ih (fun _ h => all (List.mem_cons_of_mem _ h)) dis.2
      have xr := all List.mem_cons_self
      rw [List.flatMap_cons,List.filter_append,same x xr,lr]
      have exact_ : key x=key r ↔ x=r := ⟨fun h => List.inj_on_of_nodup_map nd xr hit h,fun h => congrArg key h⟩
      by_cases eq : x=r
      · subst x
        have no : r∉vs := fun h => dis.1 (List.mem_map_of_mem h)
        simp [no]
      · simp [(not_congr exact_).mpr eq,Ne.symm eq]
  classical
  change xs.filter (fun x => decide (rank x=key r))=_
  rw [←expand rank xs]
  have hr : r∈rs := hit
  simpa only [ite_eq_left hr] using one rs (fun _ h => h) nd

end UndirectedSSSP.NativeBranchWidthRuns
