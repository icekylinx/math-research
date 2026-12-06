import NativeAssignedRegularBuild
import NativeAssignedRegularHooks

/-! Read the actual retained LCA words in a root-local stream of numbered
old leaves. The numerical pass selects a tick with a table read, including
for an endpoint with no assignment. Its output feeds the physical builder
directly. Semantic motions are used only in the correctness proofs. -/
noncomputable section
namespace UndirectedSSSP.NativeAssignedRegularWords
open NativeCappedForest (ClockTree)
open NativeRegularExtremes (Side)
open NativeSoftBodyEulerWords (Word name)
open NativeSoftBodyEulerQueries (Index build leaf)
open NativeAssignedRegularScan (State Valid)
open NativeAssignedRegularPlacement (chosen motion)
open NativePhysicalExtremes (Position)
open OrderedCuts (Location rank)
open AffordablePlacement (Container front oldSlot span)
open MarkTree (Site)

variable {d : Nat} {trees : Nat→ClockTree}
  (whereAt : Fin d→Location trees) (allowance : Fin d→ℝ) (direction : Fin d→Side)
  (s : State d) (valid : Valid whereAt allowance s.words) (positive : ∀i,0≤allowance i)

def tick (dir : Side) (old : Word) (saved : Option Word) : Nat :=
  match dir with
  | .fixed => old.enter+1
  | .front => (saved.getD old).enter
  | .rear => (saved.getD old).leave

private theorem prior {t : ClockTree} (x : Site t) : oldSlot x=front (Container.leaf x)+1 := by
  induction x with
  | vertex => rfl
  | left _ ih => simp only [oldSlot,Container.leaf,front,ih]
  | right _ ih => simp only [oldSlot,Container.leaf,front,ih];omega

private theorem choice (i : Fin d) :
    ((s.words.get i).getD (name 0 0 (Container.leaf (whereAt i).site)))=
      name 0 0 (chosen whereAt allowance s valid i) := by
  cases read : s.words.get i with
  | none =>
    unfold chosen
    split
    · rfl
    · rename_i w old
      rw [read] at old
      contradiction
  | some w => exact (NativeAssignedRegularPlacement.chosen_word whereAt allowance s valid i w read).symm

theorem tick_exact (i : Fin d) (idx : Index) (index : idx=build (trees (whereAt i).tree))
    (atRank : Nat) (address : atRank=rank (whereAt i).site) :
    tick (direction i) (leaf idx atRank) (s.words.get i)=
      (motion whereAt allowance direction s valid positive i).position.tick := by
  rw [index,address,NativeSoftBodyEulerQueries.leaf_exact]
  have same := choice whereAt allowance s valid i
  by_cases fr : direction i=.front
  · simp only [motion,fr,dite_true,tick]
    rw [same,(NativePhysicalExtremes.extreme_coords ..).2]
    simp [name]
  by_cases re : direction i=.rear
  · simp only [motion,re,reduceCtorEq,dite_false,dite_true,tick]
    rw [same,(NativePhysicalExtremes.extreme_coords ..).2]
    simp [name]
  have fixed : direction i=.fixed := by cases side : direction i <;> simp_all
  simp only [motion,fixed,reduceCtorEq,dite_false,tick]
  rw [(NativePhysicalExtremes.fixed_coords _).2,prior]
  simp [name]

/-- The runtime fields are the endpoint number and old physical rank.
The source location in the proof is erased. -/
structure Entry (root : Nat) where
  key : Fin d
  oldRank : Fin (rank.lpack (trees root))
  root_eq : (whereAt key).tree=root
  rank_eq : oldRank.val=rank (whereAt key).site

def position {root : Nat} (r : Entry whereAt root) : Position (trees root) :=
  r.root_eq ▸ (motion whereAt allowance direction s valid positive r.key).position

private theorem cast_tick {x y : Nat} (eq : x=y) (p : Position (trees x)) :
    (eq ▸ p : Position (trees y)).tick=p.tick := by cases eq;rfl

theorem read_exact {root : Nat} (r : Entry whereAt root) (idx : Index) (index : idx=build (trees root)) :
    tick (direction r.key) (leaf idx r.oldRank.val) (s.words.get r.key)=
      (position whereAt allowance direction s valid positive r).tick := by
  rw [position,cast_tick]
  exact tick_exact whereAt allowance direction s valid positive r.key idx
    (index.trans (congrArg (fun j => build (trees j)) r.root_eq.symm)) _ r.rank_eq

def row {root : Nat} (idx : Index) (index : idx=build (trees root)) (r : Entry whereAt root) :
    NativeAssignedRegularBuild.Input (trees root) :=
  let address := tick (direction r.key) (leaf idx r.oldRank.val) (s.words.get r.key)
  ⟨r.oldRank,⟨address,Nat.lt_succ_of_le ((read_exact whereAt allowance direction s valid positive r idx index).le.trans
    (position whereAt allowance direction s valid positive r).fits)⟩⟩

def compile {root : Nat} (idx : Index) (index : idx=build (trees root)) (rows : List (Entry whereAt root)) :=
  NativeAssignedRegularBuild.compile (trees root) (rows.map (row whereAt allowance direction s valid positive idx index))

theorem tree {root : Nat} (idx : Index) (index : idx=build (trees root)) (rows : List (Entry whereAt root)) :
    (compile whereAt allowance direction s valid positive idx index rows).tree=
      (NativeScopedPlacements.assemble (trees root) (rows.map (position whereAt allowance direction s valid positive))).tree := by
  apply NativeAssignedRegularBuild.compiled_tree
  simp only [List.map_map]
  exact List.map_congr_left fun r _ => read_exact whereAt allowance direction s valid positive r idx index

theorem work {root : Nat} (idx : Index) (index : idx=build (trees root)) (rows : List (Entry whereAt root)) :
    let out := compile whereAt allowance direction s valid positive idx index rows
    out.visits+out.reads+out.nodes≤10*rank.lpack (trees root)+4*rows.length := by
  let rs := rows.map (row whereAt allowance direction s valid positive idx index)
  have h := NativeAssignedRegularBuild.compiled_work (trees root) rs
    (rows.map (position whereAt allowance direction s valid positive)) (by
      simp only [rs,List.map_map]
      exact List.map_congr_left fun r _ => read_exact whereAt allowance direction s valid positive r idx index)
  simpa only [compile,rs,List.length_map] using h

end UndirectedSSSP.NativeAssignedRegularWords
