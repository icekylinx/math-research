import LocalAdmission

/-! A root-to-leaf source word is compiled to the actual finite native
row list. Positive numbered rows keep their IDs, and administrative phase
changes contribute no IDs. Macros may occur at any ordinal or consecutively. -/
namespace UndirectedSSSP.LocalWords
open LocalArms LocalCopies LocalPlacement LocalAdmission
open OriginalSSSP (Edges)
open PathBound (Weighted)
open scoped NNReal
noncomputable section
variable {n m : Nat}

inductive Lift (es : Edges n m) (g : Mesh n) (mac : Fin m → Bool) (start : Copy n) :
    Copy n → List (Fin m) → Prop
  | nil : Lift es g mac start start []
  | row {x y id ids} : Lift es g mac start x ids → (⟨x,some id,y⟩ : Arc n m)∈rows es g mac →
      Lift es g mac start y (ids++[id])
  | turn {x y ids} : Lift es g mac start x ids → (⟨x,none,y⟩ : Arc n m)∈switches g →
      Lift es g mac start y ids

theorem Lift.append {es : Edges n m} {g : Mesh n} {mac : Fin m → Bool} {x y z a b}
    (p : Lift es g mac x y a) (q : Lift es g mac y z b) : Lift es g mac x z (a++b) := by
  induction q with
  | nil => simpa using p
  | row _ e ih => simpa only [List.append_assoc] using Lift.row ih e
  | turn _ e ih => exact .turn ih e

def slice (id : Nat → Fin m) (s : Nat) : Nat → List (Fin m)
  | 0 => []
  | i+1 => slice id s i++[id (s+i)]

theorem slice_join (id : Nat → Fin m) (s a b : Nat) :
    slice id s (a+b)=slice id s a++slice id (s+a) b := by
  induction b with
  | zero => simp [slice]
  | succ b ih =>
    change slice id s (a+b)++[id (s+(a+b))]=slice id s a++(slice id (s+a) b++[id (s+a+b)])
    rw [ih,List.append_assoc,Nat.add_assoc]

theorem slice_shift (id : Nat → Fin m) (s i l : Nat) :
    slice (fun j => id (s+j)) i l=slice id (s+i) l := by
  induction l with
  | zero => rfl
  | succ l ih => simp only [slice,ih,Nat.add_assoc]

def Emits (es : Edges n m) (g : Mesh n) (mac : Fin m → Bool) (v : Nat → Fin n) (id : Nat → Fin m)
    (s l : Nat) : Prop :=
  ∃ c, c.site=v (s+l) ∧ legal g c ∧ Lift es g mac (native (v s) .inward) c (slice id s l)

theorem radial_lift {es : Edges n m} {g : Mesh n} {mac : Fin m → Bool}
    (names : NamesNear es g mac) (v : Nat → Fin n) (id : Nat → Fin m) (N : Nat)
    (steps : ∀ i<N, Uses es (v i) (id i) (v (i+1)) ∧ mac (id i)=false)
    (np : MultiGrid.NoPeak (g.radius ∘ v) g.factor N) : Emits es g mac v id 0 N := by
  let p := MultiGrid.minimizer (g.radius ∘ v) N
  let ins := atSite g .inward v 0
  let outs := atSite g .outward v p
  have hp : p≤N := (MultiGrid.minimizer_spec _ _).1
  obtain ⟨i0,_,inside,turn,away,allowed⟩ := radial_placement names v id N steps np
  have down (j : Nat) (hj : j≤p) : Lift es g mac (native (v 0) .inward) (ins j) (slice id 0 j) := by
    induction j with
    | zero => rw [show ins 0=native (v 0) .inward from i0]; exact .nil
    | succ j ih =>
      exact .row (ih (by omega)) (by simpa only [Nat.zero_add] using inside j (by omega))
  have up (j : Nat) (hj : p+j≤N) : Lift es g mac (outs 0) (outs j) (slice id p j) := by
    induction j with
    | zero => exact .nil
    | succ j ih => exact .row (ih (by omega)) (away j (by omega))
  have all := (Lift.turn (down p le_rfl) turn).append (up (N-p) (by omega))
  refine ⟨outs (N-p),?_,allowed,?_⟩
  · change v (p+(N-p))=v (0+N)
    congr 1; omega
  · have split := slice_join id 0 p (N-p)
    rw [Nat.zero_add,show p+(N-p)=N by omega] at split
    rw [split]
    exact all

def Protected (es : Edges n m) (v : Nat → Fin n) (id : Nat → Fin m) (N : Nat) (C : ℝ) : Prop :=
  ∀ s l, s+l≤N → ∀ a, Weighted (physical es) (v s) (v (s+l)) a →
    RadialPaths.total (fun i => Price es (id i)) s l≤C*a

theorem shifted_total (w : Nat → ℝ) (s i l : Nat) :
    RadialPaths.total (fun j => w (s+j)) i l=RadialPaths.total w (s+i) l := by
  induction l with
  | zero => rfl
  | succ l ih => simp only [RadialPaths.total,ih,Nat.add_assoc]

theorem compiled_radial {es : Edges n m} {f : Forest es} (minimal : RootMinimal es f) (large : 2≤n)
    (p : Nat) (hp : 0<p) {C : ℝ} (cpos : 0≤C)
    (scale : 4*C*((n-1 : Nat):ℝ)≤(n:ℝ)^3) (wide : 8*C*(height es f:ℝ)≤(2:ℝ)^p)
    (v : Nat → Fin n) (id : Nat → Fin m) (N : Nat) (edges : ∀i<N, Uses es (v i) (id i) (v (i+1)))
    (opt : Protected es v id N C) (s l : Nat) (bound : s+l≤N)
    (onlyRadial : ∀i, s≤i → i<s+l → macroRow es f (id i)=false) :
    Emits es (NativeGrid.mesh es (radii es f) (macroRow es f) p hp) (macroRow es f) v id s l := by
  let g := NativeGrid.mesh es (radii es f) (macroRow es f) p hp
  let vs := fun i => v (s+i)
  let ids := fun i => id (s+i)
  have seg (i : Nat) (hi : i<l) : Uses es (vs i) (ids i) (vs (i+1)) ∧ macroRow es f (ids i)=false :=
    ⟨edges (s+i) (by omega),onlyRadial (s+i) (by omega) (by omega)⟩
  have np : MultiGrid.NoPeak (g.radius ∘ vs) g.factor l := by
    apply DistortedRadial.all_subwords (g := geometry es f large) vs (fun i => Price es (ids i))
    · intro i hi
      exact radial minimal large (seg i hi).1 (seg i hi).2
    · exact cpos
    · intro i len endLen a path
      have h := opt (s+i) len (by omega) a (by simpa only [vs,Nat.add_assoc] using path)
      change RadialPaths.total (fun j => (fun u => Price es (id u)) (s+j)) i len≤C*a
      rw [shifted_total (fun u => Price es (id u)) s i len]
      exact h
    · simpa only [geometry,List.length_finRange] using scale
    · exact wide
    · exact g.one
  obtain ⟨c,atEnd,live,path⟩ := radial_lift (NativeGrid.names _ _ _ _ hp) vs ids l seg np
  exact ⟨c,by simpa [vs] using atEnd,live,by simpa [vs,ids,slice_shift] using path⟩

private theorem last_macro (mac : Nat → Bool) (N : Nat) (h : ∃ i, i<N ∧ mac i=true) :
    ∃ j, j<N ∧ mac j=true ∧ ∀i, j<i → i<N → mac i=false := by
  obtain ⟨i,within,yes⟩ := h
  let j := Nat.findGreatest (fun i => mac i=true) (N-1)
  have lim : j≤N-1 := Nat.findGreatest_le _
  have att : mac j=true := Nat.findGreatest_spec (P := fun q => mac q=true) (by omega : i≤N-1) yes
  refine ⟨j,by omega,att,?_⟩
  intro k afterJ ending
  apply Bool.eq_false_iff.mpr
  exact Nat.findGreatest_is_greatest afterJ (by omega)

/-- Splice radial subword lifts at the actual macro rows, which reset their
heads to native inward. The row identifiers survive each splice. -/
theorem emit_segments {es : Edges n m} {g : Mesh n} {mac : Fin m → Bool}
    (v : Nat → Fin n) (id : Nat → Fin m) (N : Nat)
    (edges : ∀ i<N, Uses es (v i) (id i) (v (i+1)))
    (radial : ∀ s l, s+l≤N → (∀ i, s≤i → i<s+l → mac (id i)=false) →
      Emits es g mac v id s l) : Emits es g mac v id 0 N := by
  have solve (k : Nat) (hk : k≤N) : Emits es g mac v id 0 k := by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      by_cases someMacro : ∃i, i<k ∧ mac (id i)=true
      · obtain ⟨j,before,isMacro,after⟩ := last_macro (fun i => mac (id i)) k someMacro
        obtain ⟨z,site,allowed,old⟩ := ih j before (by omega)
        have realEdge : Uses es z.site (id j) (v (j+1)) := by simpa only [site,Nat.zero_add] using edges j (by omega)
        have link := original_row (mac := mac) realEdge
          (show advance g (mac (id j)) z (v (j+1))=some (native (v (j+1)) .inward) by
            rw [isMacro]; exact macro_native z _ allowed)
        let remain := k-(j+1)
        have split : j+1+remain=k := by dsimp [remain]; omega
        obtain ⟨d,ds,live,last⟩ := radial
          (j+1) remain (by omega) (fun i lo hi => after i (by omega) (by omega))
        refine ⟨d,by simpa only [split,Nat.zero_add] using ds,live,?_⟩
        have joined := (Lift.row old link).append last
        have shape := slice_join id 0 (j+1) remain
        rw [split,Nat.zero_add] at shape
        rw [shape]
        simpa only [slice,Nat.zero_add] using joined
      · apply radial 0 k (by omega)
        intro i _ hi
        apply Bool.eq_false_iff.mpr
        exact fun yes => someMacro ⟨i,by omega,yes⟩
  exact solve N le_rfl

/-- Any finite protected word, with an arbitrary mixture of macros and radial
steps, lifts from its native inward address using exactly its original IDs. -/
theorem protected_word {es : Edges n m} {f : Forest es} (minimal : RootMinimal es f) (large : 2≤n)
    (p : Nat) (hp : 0<p) {C : ℝ} (cpos : 0≤C)
    (scale : 4*C*((n-1 : Nat):ℝ)≤(n:ℝ)^3) (wide : 8*C*(height es f:ℝ)≤(2:ℝ)^p)
    (v : Nat → Fin n) (id : Nat → Fin m) (N : Nat) (edges : ∀i<N, Uses es (v i) (id i) (v (i+1)))
    (opt : Protected es v id N C) :
    Emits es (NativeGrid.mesh es (radii es f) (macroRow es f) p hp) (macroRow es f) v id 0 N := by
  exact emit_segments v id N edges
    (compiled_radial minimal large p hp cpos scale wide v id N edges opt)

/-- Ordinary input shortestness is a single scalar condition on the whole
numbered word; no separate subword oracle is required. -/
theorem shortest_word {es : Edges n m} {f : Forest es} (minimal : RootMinimal es f) (large : 2≤n)
    (p : Nat) (hp : 0<p) (wide : 8*(height es f:ℝ)≤(2:ℝ)^p)
    (v : Nat → Fin n) (id : Nat → Fin m) (N : Nat) (edges : ∀i<N, Uses es (v i) (id i) (v (i+1)))
    (opt : ∀a, Weighted (physical es) (v 0) (v N) a → RadialPaths.total (fun i => Price es (id i)) 0 N≤a) :
    Emits es (NativeGrid.mesh es (radii es f) (macroRow es f) p hp) (macroRow es f) v id 0 N := by
  apply protected_word minimal large p hp (C := 1) zero_le_one _ _ v id N edges
  · intro s l hl a walk
    simpa only [one_mul] using shortest_parts v id N edges opt s l hl a walk
  · have small : ((n-1:Nat):ℝ)≤(n:ℝ) := by exact_mod_cast Nat.sub_le n 1
    have ample := (geometry es f large).sizeBound
    simp only [geometry,List.length_finRange] at ample
    linarith
  · simpa only [mul_one] using wide

end
end UndirectedSSSP.LocalWords
