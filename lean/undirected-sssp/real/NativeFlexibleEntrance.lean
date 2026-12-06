import OriginalLocal

/-! The local shortest-word compiler uses the numerical arm radii, shell
width and names of near neighbors. A mesh may compute its shell data by a
single component traversal. The legal native lift keeps all input row IDs. -/
noncomputable section
namespace UndirectedSSSP.NativeFlexibleEntrance

open scoped NNReal
open OriginalSSSP (Edges)
open LocalArms LocalCopies LocalAdmission LocalWords
open OriginalLocal (Word vertex number number_all slice_cost cost)
open PathBound (Weighted)
variable {n m : Nat} {es : Edges n m} {f : Forest es} {g : Mesh n} {mac : Fin m → Bool}

theorem protected_lift (minimal : RootMinimal es f) (large : 2≤n)
    (names : LocalPlacement.NamesNear es g mac) (radius : g.radius=fun x => (radii es f x:ℝ))
    (mask : mac=macroRow es f) {C : ℝ} (cpos : 0≤C)
    (scale : 4*C*((n-1 : Nat):ℝ)≤(n:ℝ)^3) (wide : 8*C*(height es f:ℝ)≤g.factor)
    (v : Nat → Fin n) (id : Nat → Fin m) (N : Nat) (edges : ∀i<N, Uses es (v i) (id i) (v (i+1)))
    (opt : Protected es v id N C) : Emits es g mac v id 0 N := by
  apply emit_segments v id N edges
  intro s l bound radialIds
  let vs := fun i => v (s+i)
  let ids := fun i => id (s+i)
  have seg (i : Nat) (hi : i<l) : Uses es (vs i) (ids i) (vs (i+1)) ∧ mac (ids i)=false :=
    ⟨edges (s+i) (by omega),radialIds (s+i) (by omega) (by omega)⟩
  have np : MultiGrid.NoPeak (g.radius ∘ vs) g.factor l := by
    rw [radius]
    apply DistortedRadial.all_subwords (g := geometry es f large) vs (fun i => Price es (ids i))
    · intro i hi
      exact radial minimal large (seg i hi).1 (mask ▸ (seg i hi).2)
    · exact cpos
    · intro i len endLen a path
      have h := opt (s+i) len (by omega) a (by simpa only [vs,Nat.add_assoc] using path)
      change RadialPaths.total (fun j => (fun u => Price es (id u)) (s+j)) i len≤C*a
      rw [shifted_total (fun u => Price es (id u)) s i len]
      exact h
    · simpa only [geometry,List.length_finRange] using scale
    · exact wide
    · exact g.one
  obtain ⟨c,atEnd,live,path⟩ := radial_lift names vs ids l seg np
  exact ⟨c,by simpa [vs] using atEnd,live,by simpa [vs,ids,slice_shift] using path⟩

theorem shortest_lift (minimal : RootMinimal es f) (large : 2≤n)
    (names : LocalPlacement.NamesNear es g mac) (radius : g.radius=fun x => (radii es f x:ℝ))
    (mask : mac=macroRow es f) (wide : 8*(height es f:ℝ)≤g.factor)
    (v : Nat → Fin n) (id : Nat → Fin m) (N : Nat) (edges : ∀i<N,Uses es (v i) (id i) (v (i+1)))
    (opt : ∀a,Weighted (physical es) (v 0) (v N) a → RadialPaths.total (fun i => Price es (id i)) 0 N≤a) :
    Emits es g mac v id 0 N := by
  apply protected_lift minimal large names radius mask (C:=1) zero_le_one _ _ v id N edges
  · intro s l hl a walk
    simpa only [one_mul] using shortest_parts v id N edges opt s l hl a walk
  · have small : ((n-1:Nat):ℝ)≤(n:ℝ) := by exact_mod_cast Nat.sub_le n 1
    have ample := (geometry es f large).sizeBound
    simp only [geometry,List.length_finRange] at ample
    linarith
  · simpa only [mul_one] using wide

/-- The finite-to-indexed conversion is independent of the mesh and covers
zero-length input even when no numbered row exists. -/
theorem named {N : Nat} (w : Word es N)
    (optimal : ∀a,Weighted (physical es) (w.sites 0) (w.sites (Fin.last N)) a → cost w≤a)
    (compile : ∀ (v : Nat → Fin n) (id : Nat → Fin m), (∀i<N,Uses es (v i) (id i) (v (i+1))) →
      (∀a,Weighted (physical es) (v 0) (v N) a → RadialPaths.total (fun i => Price es (id i)) 0 N≤a) →
      Emits es g mac v id 0 N) :
    ∃c,c.site=w.sites (Fin.last N) ∧ legal g c ∧
      Lift es g mac (native (w.sites 0) .inward) c (List.ofFn w.ids) := by
  by_cases nz : N=0
  · subst N
    exact ⟨native (w.sites 0) .inward,rfl,native_legal _ _ _,by rw [List.ofFn_zero]; exact .nil⟩
  · have positive : 0<N := Nat.pos_of_ne_zero nz
    let ids := number w positive
    have endpoints0 : vertex w 0=w.sites 0 := by unfold vertex; congr 1
    have endpointsN : vertex w N=w.sites (Fin.last N) := by unfold vertex; congr 1; apply Fin.ext; simp
    have edges : ∀i<N, Uses es (vertex w i) (ids i) (vertex w (i+1)) := by
      intro i less
      simpa only [vertex,ids,number,dite_eq_left less,Nat.min_eq_left less.le,
        Nat.min_eq_left (show i+1≤N by omega),Fin.castSucc_mk,Fin.succ_mk] using w.incident ⟨i,less⟩
    have same := number_all w positive
    have price := slice_cost es ids 0 N
    change slice ids 0 N=List.ofFn w.ids at same
    rw [same] at price
    obtain ⟨c,site,live,path⟩ := compile (vertex w) ids edges (by
      intro a route
      rw [←price]
      exact optimal a (by simpa only [endpoints0,endpointsN] using route))
    exact ⟨c,by simpa only [Nat.zero_add,endpointsN] using site,live,by simpa only [endpoints0,same] using path⟩

/-- In a singleton graph every radial segment has constant radius, even
when zero-cost loops and consecutive macro rows occur in the word. -/
theorem singleton_lift (single : n≤1) (names : LocalPlacement.NamesNear es g mac)
    (v : Nat → Fin n) (id : Nat → Fin m) (N : Nat)
    (edges : ∀i<N,Uses es (v i) (id i) (v (i+1))) : Emits es g mac v id 0 N := by
  have same (x y : Fin n) : x=y := Fin.ext (by have := x.isLt; have := y.isLt; omega)
  apply emit_segments v id N edges
  intro s l bound rad
  let vs := fun i => v (s+i)
  let ids := fun i => id (s+i)
  have steps (i : Nat) (hi : i<l) : Uses es (vs i) (ids i) (vs (i+1)) ∧ mac (ids i)=false :=
    ⟨edges (s+i) (by omega),rad (s+i) (by omega) (by omega)⟩
  have np : MultiGrid.NoPeak (g.radius ∘ vs) g.factor l := by
    intro i j u _ _ _
    simp only [Function.comp_apply,same (vs i) (vs j),same (vs u) (vs j),max_self]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right g.one (g.nonnegative (vs j))
  obtain ⟨c,site,live,path⟩ := radial_lift names vs ids l steps np
  exact ⟨c,by simpa [vs] using site,live,by simpa [vs,ids,slice_shift] using path⟩

end UndirectedSSSP.NativeFlexibleEntrance
