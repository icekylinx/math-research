import NativeProtectedWords

/-! Exact original incidences, nearest-mark labels, and dense body owners
for the geometry used by protected role words. -/

noncomputable section

namespace UndirectedSSSP.NativeGeometryWords

open scoped NNReal
open NativeSelectedPaths (graph)
open NativeShortestDependencies (radius)
open NativeGrouping (hardeningInput number)
open OriginalOutput (Incident)

variable {n m k : Nat} {s : Fin n} {es : OriginalMarks.Original n m}

theorem arc_of_incidence {x y : Fin n} {i : Fin m} {w : ℝ≥0}
    (edge : Incident (graph es) i x w y) : OriginalMarks.Arc es x w y := by
  obtain ⟨row,stored,eq,ends⟩ := edge
  have found : (HardeningPipeline.edges es).get i = row := Option.some.inj stored
  rw [← found,HardeningPipeline.edges_get] at eq ends
  exact ⟨i,eq,ends.imp id And.symm⟩

private theorem zero_walk (pos : ∀ i, 0<(es i).cost) {x y : Fin n} {w : ℝ≥0}
    (path : Hardening.Walk (OriginalMarks.Arc es) x y w) (zero : w=0) : x=y := by
  cases path with
  | nil => rfl
  | snoc _ step =>
    obtain ⟨i,eq,_⟩ := step
    exact False.elim ((ne_of_gt (pos i)) (eq.trans (add_eq_zero.mp zero).2))

variable (p : OriginalMarks.Prepared es s k) (pos : ∀ i, 0<(es i).cost)
  (hk : 0<k) (d : Nat) (hd : 0<d) (G A M : ℝ≥0)
  (H₀ : ℝ) (scale : ℝ≥0 → ℝ≥0)

set_option quotPrecheck false
set_option maxHeartbeats 500000
local notation "geom" => HardeningPipeline.geometry p pos hk d hd G A M scale
local notation "u" => (geom).stage.old.label
local notation "r" => (geom).stage.radii.label
local notation "input" => hardeningInput (HardeningPipeline.edges es) u k d hd G A M H₀
local notation "Q" => HardeningPipeline.marked u (OriginalMarks.selected p)

include H₀

private theorem keep_mark (v : Fin n) (selected : OriginalMarks.selected p v=true) :
    (geom).stage.hard.get v=true := by
  have flags := (HardeningPipeline.run_exact p pos hk d hd G A M H₀).1 v
  apply flags.mpr
  exact ⟨number u v,.refl,.inl ((HardeningPipeline.marked_at u _ v).mpr selected)⟩

theorem old_pos (v : Fin n) (soft : (geom).stage.hard.get v=false) : 0<u v := by
  obtain ⟨q,mark,path⟩ := ((geom).stage.old.exact v).1
  by_contra! no
  have same := zero_walk pos path (le_antisymm no zero_le)
  have hard := keep_mark p pos hk d hd G A M H₀ scale v (same.symm ▸ mark)
  rw [hard] at soft
  contradiction

theorem radius_le_old (v : Fin n) : r v ≤ u v := by
  obtain ⟨q,mark,path⟩ := ((geom).stage.old.exact v).1
  exact ((geom).stage.radii.exact v).2 q _ (keep_mark p pos hk d hd G A M H₀ scale q mark) path

theorem owner_of_soft (v : Fin n) (soft : (geom).stage.hard.get v=false) :
    ∃ j, (geom).owner.get v=some j := by
  classical
  let stage := (geom).stage
  let weights := HardeningPipeline.edges es
  let labels := NativeBodies.labels weights stage.marking.keep stage.hard stage.marking.tags
  let bodySlots := NativeBodies.sparse labels stage.hard stage.marking.tags
  let dense := NativeBodies.dense bodySlots
  have model := HardMarks.native_model weights u k d hd G A M H₀
  have live : number u v ∈ (input).live := by
    have nonzero := old_pos p pos hk d hd G A M H₀ scale v soft
    apply List.mem_filter.mpr
    refine ⟨(input).enumerates.mem_iff.mpr (List.mem_range.mpr (NativeGrouping.number_bound u v)), ?_⟩
    apply decide_eq_true
    refine ⟨by rwa [NativeGrouping.oldPrice_number],?_⟩
    intro large
    have mark : (input).hard Q (number u v) := ⟨number u v,.refl,.inr (.inl large)⟩
    have flags := (HardeningPipeline.run_exact p pos hk d hd G A M H₀).1 v
    have hard := flags.mpr mark
    change (geom).stage.hard.get v=true at hard
    rw [hard] at soft
    contradiction
  have tags : (stage.marking.tags.get v).isSome := (model.live v).mpr live
  have active : NativeBodies.active stage.hard stage.marking.tags v=true := by
    simpa [NativeBodies.active,soft,stage] using tags
  have slot := (NativeBodies.sparse_read labels stage.hard stage.marking.tags v (labels.get v)).mpr
    ⟨active,rfl⟩
  obtain ⟨j,owner,_⟩ := (dense.maps v (labels.get v)).mp slot
  exact ⟨j,owner⟩

theorem owners_exact (v : Fin n) :
    (geom).owner.get v=none ↔ (geom).stage.hard.get v=true := by
  constructor
  · intro none
    cases bit : (geom).stage.hard.get v with
    | true => rfl
    | false =>
      obtain ⟨j,found⟩ := owner_of_soft p pos hk d hd G A M H₀ scale v bit
      rw [none] at found
      contradiction
  · intro hard
    let stage := (geom).stage
    let labels := NativeBodies.labels (HardeningPipeline.edges es) stage.marking.keep stage.hard stage.marking.tags
    let bodySlots := NativeBodies.sparse labels stage.hard stage.marking.tags
    let dense := NativeBodies.dense bodySlots
    change dense.owner.get v=none
    cases found : dense.owner.get v with
    | none => rfl
    | some j =>
      have slot := (dense.maps v (dense.roots.get j)).mpr ⟨j,found,rfl⟩
      have live := (NativeBodies.sparse_read labels stage.hard stage.marking.tags _ _).mp slot
      have inactive : NativeBodies.active stage.hard stage.marking.tags v=false := by
        have h : stage.hard.get v=true := hard
        simp [NativeBodies.active,h]
      rw [inactive] at live
      exact False.elim (Bool.noConfusion live.1)

end UndirectedSSSP.NativeGeometryWords
