import NativeLocalMacroIndex

/-! The ordinary local graph with the compressed macro index installed.
It accepts every exact numbered shortest word from its own native
entrance, including singleton atoms and the empty word. The same frozen
stage supplies the ordinary threshold forests between exterior offers. -/
noncomputable section
namespace UndirectedSSSP.NativeStagedLocal

open scoped NNReal
open OriginalSSSP (Edges)
open TruncatedPrim (Connected)
open LocalArms (Uses)
open LocalCopies (Mesh Copy Arc native legal)
open LocalWords (Lift)
open NativeLocalArmBounds (forest)
open Bottleneck (Path)
variable {n m : Nat} (es : Edges n m) (conn : Connected (OriginalLocal.tagged es)) (s : Fin n)

structure Stage (n m : Nat) where
  mesh : Mesh n
  macros : Vector Bool m

def prepare : Stage n m :=
  let f := forest es conn s
  let mac := NativeLocalMacroIndex.mask es conn s
  let p := OriginalLocal.exponent (LocalArms.height es f)
  ⟨NativeGrid.mesh es (LocalAdmission.radii es f) mac.get p (Nat.succ_pos _),mac⟩

theorem mesh_eq : (prepare es conn s).mesh=NativeLocalEntrance.mesh es conn s := by
  unfold prepare NativeLocalEntrance.mesh
  simp only [NativeLocalMacroIndex.mask_exact]

private theorem same_site (g : Mesh n) (isMacro : Bool) (v : Fin n) :
    LocalCopies.advance g isMacro (native v .inward) v=some (native v .inward) := by
  cases isMacro with
  | true => exact LocalCopies.macro_native _ _ (LocalCopies.native_legal _ _ _)
  | false =>
    have step : LocalCopies.direction g .inward v v := .inr le_rfl
    have next : LocalCopies.nextMemory g (native v .inward) v=g.level v := by
      unfold LocalCopies.nextMemory
      split <;> simp [LocalCopies.merge,LocalCopies.memory,native]
    have fit : LocalCopies.fits g .inward v (g.level v) := ⟨le_rfl,by omega⟩
    change (if legal g (native v .inward) then if false=true then some (native v .inward) else
      if LocalCopies.direction g .inward v v ∧ LocalCopies.fits g .inward v (LocalCopies.nextMemory g (native v .inward) v)
      then some (LocalCopies.address g .inward v (LocalCopies.nextMemory g (native v .inward) v)) else none else none)=_
    rw [ite_eq_left (LocalCopies.native_legal _ _ _),ite_eq_right Bool.false_ne_true,next,ite_eq_left (And.intro step fit)]
    simp [LocalCopies.address,native]

private theorem all_loops (g : Mesh n) (mac : Fin m→Bool) (x : Fin n) (ls : List (Fin m))
    (inc : ∀ i∈ls,Uses es x i x) : Lift es g mac (native x .inward) (native x .inward) ls := by
  induction ls using List.reverseRecOn with
  | nil => exact .nil
  | append_singleton earlier i ih =>
    apply Lift.row (ih (fun j mem => inc j (List.mem_append_left _ mem)))
    apply LocalCopies.original_row (g:=g) (mac:=mac) (id:=i) (inc i (List.mem_append_right _ List.mem_cons_self))
    exact same_site g _ _

theorem entrance {N : Nat} (word : OriginalLocal.Word es N)
    (shortest : ∀q,PathBound.Weighted (LocalArms.physical es) (word.sites 0) (word.sites (Fin.last N)) q →
      OriginalLocal.cost word≤q) :
    let st := prepare es conn s
    ∃ c,c.site=word.sites (Fin.last N) ∧ legal st.mesh c ∧ Lift es st.mesh st.macros.get
      (native (word.sites 0) .inward) c (List.ofFn word.ids) := by
  by_cases large : 2≤n
  · change ∃ c,c.site=word.sites (Fin.last N) ∧ legal (prepare es conn s).mesh c ∧
      Lift es (prepare es conn s).mesh (NativeLocalMacroIndex.mask es conn s).get (native (word.sites 0) .inward) c _
    rw [mesh_eq,NativeLocalMacroIndex.mask_exact]
    exact NativeLocalEntrance.lifted es conn s large word shortest
  · have same (a b : Fin n) : a=b := Fin.ext (by have := a.isLt; have := b.isLt; omega)
    let st := prepare es conn s
    refine ⟨native (word.sites 0) .inward,same _ _,LocalCopies.native_legal _ _ _,all_loops es st.mesh st.macros.get _ _ ?_⟩
    intro j _
    exact ⟨es.get j,rfl,rfl,.inl ⟨same _ _,same _ _⟩⟩

def ordinary := NativeWideForest.graph es (prepare es conn s).mesh (prepare es conn s).macros.get

theorem block_cut (admit : ℝ≥0 → Bool) (down : ∀ {a b},a≤b → admit b=true → admit a=true) (x y : Copy n) :
    let st := prepare es conn s
    NativeWideBlocks.position es st.mesh st.macros.get (fun a => admit (NativeWideBlocks.price es a)) x =
      NativeWideBlocks.position es st.mesh st.macros.get (fun a => admit (NativeWideBlocks.price es a)) y ↔
      Path (fun a b => ∃ j∈NativeTwoPass.selected (ordinary es conn s),
        Uses (ordinary es conn s) a j b ∧ admit ((ordinary es conn s).get j).weight=true)
        (NativeWideBlocks.index x) (NativeWideBlocks.index y) := by
  let t := prepare es conn s
  have names : LocalPlacement.NamesNear es t.mesh t.macros.get := by
    change LocalPlacement.NamesNear es (prepare es conn s).mesh (NativeLocalMacroIndex.mask es conn s).get
    rw [mesh_eq,NativeLocalMacroIndex.mask_exact]
    exact NativeLocalEntrance.names es conn s
  have factor : 1<t.mesh.factor := by
    change 1<(prepare es conn s).mesh.factor
    rw [mesh_eq]
    exact NativeLocalEntrance.factor es conn s
  apply (NativeWideForest.classes es t.mesh t.macros.get names factor admit down x y).trans
  unfold ordinary
  rw [NativeTwoPass.same_handles]
  rfl

end UndirectedSSSP.NativeStagedLocal
