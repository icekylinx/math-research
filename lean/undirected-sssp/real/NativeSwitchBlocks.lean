import NativeAtomPockets

/-! An ordinary numerical wide edge never returns from the outward
phase to the inward phase. Thus a zero administrative turn crosses
distinct ordinary SCCs and cannot occur inside a nonzero-gate atom. -/

noncomputable section
set_option maxHeartbeats 1500000
set_option quotPrecheck false
namespace UndirectedSSSP.NativeSwitchBlocks
open scoped NNReal
open LocalCopies (Copy Phase Mesh Arc)
open NativeWideBlocks (position index decode)
open NativeWideRows (edges mesh macroRow)
open Bottleneck (Path)
open ExecutableFrontend (InputEdges SourceMask)
variable {v a : Nat} (net : OriginalSSSP.Edges v a) (layout : Mesh v) (mac : Fin a→Bool)
variable (keep : Arc v a→Bool)

theorem turn {e : Arc v a} (seen : e∈LocalCopies.switches layout) :
    e.tail.phase=.inward ∧ e.head.phase=.outward ∧ e.tail.site=e.head.site := by
  obtain ⟨x,_,held⟩ := List.mem_flatMap.mp seen
  obtain ⟨c,native,found⟩ := List.mem_filterMap.mp held
  split at found
  next yes =>
    obtain rfl := Option.some.inj found
    exact ⟨yes.1,rfl,(LocalCopies.copies_mem _ _).mp native⟩
  next => contradiction

theorem scatter {e : Arc v a} (i : Fin a) (x y : Fin v) (seen : e∈LocalCopies.scatter layout mac i x y)
    (normal : NativeWideBlocks.reset mac e=false) : e.head.phase=e.tail.phase := by
  obtain ⟨c,_,found⟩ := List.mem_filterMap.mp seen
  cases step : LocalCopies.advance layout (mac i) c y with
  | none => simp [step] at found
  | some d =>
    simp only [step,Option.map_some,Option.some.injEq] at found
    subst e
    change mac i=false at normal
    unfold LocalCopies.advance at step
    rw [normal] at step
    split at step
    next legal =>
      simp only [Bool.false_eq_true,↓reduceIte] at step
      split at step
      next condition =>
        obtain rfl := Option.some.inj step
        rfl
      next => contradiction
    next => contradiction

theorem onward {x y : Copy v} (step : NativeWideBlocks.Step net layout mac keep x y) (prior : x.phase=.outward) :
    y.phase=.outward := by
  obtain ⟨e,kept,rfl,rfl⟩ := step
  obtain ⟨listed,normal⟩ := List.mem_filter.mp kept
  have small : NativeWideBlocks.reset mac e=false := by
    cases eq : NativeWideBlocks.reset mac e with
    | false => rfl
    | true => simp [eq] at normal
  rcases List.mem_append.mp listed with physical|shift
  · obtain ⟨i,_,placed⟩ := List.mem_flatMap.mp physical
    rcases List.mem_append.mp placed with left|right
    · exact (scatter layout mac i _ _ left small).trans prior
    · exact (scatter layout mac i _ _ right small).trans prior
  · exact (turn layout shift).2.1

theorem locked {x y : Copy v} (path : Path (NativeWideBlocks.Step net layout mac keep) x y) (prior : x.phase=.outward) :
    y.phase=.outward := by
  induction path with
  | nil => exact prior
  | cons edge rest ih => exact ih (onward net layout mac keep edge prior)

theorem apart {e : Arc v a} (switch : e∈LocalCopies.switches layout) :
    position net layout mac keep e.tail≠position net layout mac keep e.head := by
  intro eq
  have back := ((NativeWideBlocks.exact_classes net layout mac keep _ _).mp eq).2
  have phases := turn layout switch
  have bad := (locked net layout mac keep back phases.2.1).symm.trans phases.1
  contradiction

variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s} (q : mask.Quotient) (limit : Nat)
local notation "p" => NativeShadowSeeds.input q limit

theorem component {r : NativeWideDefining.Vertex q} {t : NativeVariableCertificates.Node q}
    (read : (NativeVariableAtoms.state q (NativeShadowSeeds.seed q limit) (NativeShadowSeeds.back q limit)).trees.get r=some t)
    {x y} (first : x∈t.leaves) (last : y∈t.leaves) : (p).position x=(p).position y := by
  have path := (NativeVariableAtoms.materialized q (NativeShadowSeeds.seed q limit) (NativeShadowSeeds.back q limit) x y).mpr
    ⟨r,t,read,first,last⟩
  clear first last
  induction path with
  | nil => rfl
  | cons edge rest ih =>
    obtain ⟨row,_,same,ends⟩ := (ShadowCompiler.atom_iff p).mp edge
    exact (ends.elim (fun ⟨l,h⟩ => l ▸ h ▸ same.2.1) (fun ⟨l,h⟩ => l ▸ h ▸ same.2.1.symm)).trans ih

theorem outside {r : NativeWideDefining.Vertex q} {t : NativeVariableCertificates.Node q}
    (read : (NativeVariableAtoms.state q (NativeShadowSeeds.seed q limit) (NativeShadowSeeds.back q limit)).trees.get r=some t)
    {e : NativeWideDefining.Row q} (switch : e∈LocalCopies.switches (mesh q 4)) :
    ¬(index e.tail∈t.leaves ∧ index e.head∈t.leaves) := by
  rintro ⟨first,last⟩
  have same := component q limit read first last
  have phases := apart (edges q 4) (mesh q 4) (macroRow q) (fun _ => true) switch
  apply phases
  simpa only [NativeShadowSeeds.input,NativeShadowGeometry.input,NativeWideBlocks.position,
    NativeWideBlocks.decode_index,NativeShadowGeometry.blocks] using same

end UndirectedSSSP.NativeSwitchBlocks
