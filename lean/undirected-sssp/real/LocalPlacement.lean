import LocalCopies

/-! Direct placement of radial words in the materialized native-address
graph, including zero prices and interruptions between different origins. -/
namespace UndirectedSSSP.LocalPlacement
open LocalCopies
open OriginalSSSP (Edges)
open LocalArms (Uses)
variable {n m : Nat}

def chart (g : Mesh n) (v : Nat → Fin n) : MultiGrid.Grid (Fin n) (g.radius ∘ v) g.factor where
  owner := g.component ∘ v
  base := g.bottom
  level := g.level ∘ v
  basePositive := g.basePositive
  lower := fun i => g.lower (v i)
  upper := fun i => g.upper (v i)

noncomputable def stored (g : Mesh n) (p : Phase) (v : Nat → Fin n) (s : Nat) : Nat → Nat
  | 0 => g.level (v s)
  | i+1 => if near g (v (s+i)) (v (s+i+1)) then
      merge p (stored g p v s i) (g.level (v (s+i+1)))
    else g.level (v (s+i+1))

noncomputable def atSite (g : Mesh n) (p : Phase) (v : Nat → Fin n) (s i : Nat) : Copy n :=
  address g p (v (s+i)) (stored g p v s i)

theorem initial (g : Mesh n) (p : Phase) (v : Nat → Fin n) (s : Nat) :
    atSite g p v s 0=native (v s) p := by simp [atSite,stored,address,native]

theorem zero (g : Mesh n) (p : Phase) (v : Nat → Fin n) (s i : Nat)
    (hz : g.radius (v (s+i))=0) : stored g p v s i=g.level (v (s+i)) := by
  cases i with
  | zero => rfl
  | succ j =>
    have nn : ¬ near g (v (s+j)) (v (s+j+1)) := fun h => (ne_of_gt h.2.1) hz
    rw [stored,if_neg nn,Nat.add_assoc]

private theorem merge_cases (p : Phase) (a b : Nat) : merge p a b=a ∨ merge p a b=b := by
  cases p
  · exact min_choice a b
  · exact max_choice a b

/-- A nonnative memory is attained at an actual earlier positive vertex of
the current component. Histories from unrelated origins are discarded. -/
theorem witness (g : Mesh n) (p : Phase) (v : Nat → Fin n) (s i : Nat) (pos : 0<g.radius (v (s+i))) :
    ∃ j, s≤j ∧ j≤s+i ∧ 0<g.radius (v j) ∧ g.component (v j)=g.component (v (s+i)) ∧
      stored g p v s i=g.level (v j) := by
  induction i with
  | zero => exact ⟨s,le_rfl,le_rfl,pos,rfl,rfl⟩
  | succ i ih =>
    by_cases run : near g (v (s+i)) (v (s+i+1))
    · rcases merge_cases p (stored g p v s i) (g.level (v (s+i+1))) with old | new
      · obtain ⟨j,left,right,jpos,jcomp,att⟩ := ih run.1
        exact ⟨j,left,by omega,jpos,jcomp.trans run.2.2.1,by rw [stored,if_pos run,old,att]⟩
      · exact ⟨s+i+1,by omega,le_rfl,pos,rfl,by simp [stored,run,new]⟩
    · exact ⟨s+i+1,by omega,le_rfl,pos,rfl,by simp [stored,run]⟩

theorem inward_small (g : Mesh n) (v : Nat → Fin n) (s i : Nat) :
    stored g .inward v s i≤g.level (v (s+i)) := by
  cases i with
  | zero => exact le_rfl
  | succ i =>
    simp only [stored]
    split
    · exact min_le_right _ _
    · exact le_rfl

theorem outward_large (g : Mesh n) (v : Nat → Fin n) (s i : Nat) :
    g.level (v (s+i))≤stored g .outward v s i := by
  cases i with
  | zero => exact le_rfl
  | succ i =>
    simp only [stored]
    split
    · exact le_max_right _ _
    · exact le_rfl

theorem inward_fits (g : Mesh n) (v : Nat → Fin n) (s i : Nat)
    (shape : ∀ j, s≤j → j≤s+i → g.radius (v (s+i))≤g.factor*g.radius (v j)) :
    fits g .inward (v (s+i)) (stored g .inward v s i) := by
  refine ⟨inward_small g v s i,?_⟩
  by_cases h : g.radius (v (s+i))=0
  · rw [zero _ _ _ _ _ h]; omega
  · obtain ⟨j,lo,hi,jpos,jc,att⟩ := witness g .inward v s i
      (lt_of_le_of_ne (g.nonnegative _) (Ne.symm h))
    rw [att]
    by_contra! gap
    exact (not_lt_of_ge (shape j lo hi)) (MultiGrid.grid_gap (chart g v) g.one
      jpos (lt_of_le_of_ne (g.nonnegative _) (Ne.symm h)) jc (by exact gap))

theorem outward_fits (g : Mesh n) (v : Nat → Fin n) (s i : Nat)
    (shape : ∀ j, s≤j → j≤s+i → g.radius (v j)≤g.factor*g.radius (v (s+i))) :
    fits g .outward (v (s+i)) (stored g .outward v s i) := by
  refine ⟨outward_large g v s i,?_⟩
  by_cases h : g.radius (v (s+i))=0
  · rw [zero _ _ _ _ _ h]; omega
  · obtain ⟨j,lo,hi,jpos,jc,att⟩ := witness g .outward v s i
      (lt_of_le_of_ne (g.nonnegative _) (Ne.symm h))
    rw [att]
    by_contra! gap
    exact (not_lt_of_ge (shape j lo hi)) (MultiGrid.grid_gap (chart g v) g.one
      (lt_of_le_of_ne (g.nonnegative _) (Ne.symm h)) jpos jc.symm (by exact gap))

/-- Input-level consequence of the union of the actual near radial rows. -/
def NamesNear (es : Edges n m) (g : Mesh n) (mac : Fin m → Bool) : Prop :=
  ∀ {x y id}, Uses es x id y → mac id=false → 0<g.radius x → 0<g.radius y →
    g.radius x≤g.factor^2*g.radius y → g.radius y≤g.factor^2*g.radius x → g.component x=g.component y

private theorem squares (g : Mesh n) (x : Fin n) :
    g.radius x≤g.factor^2*g.radius x ∧ g.factor*g.radius x≤g.factor^2*g.radius x := by
  have hk : g.factor≤g.factor^2 := by
    simpa only [pow_one] using (pow_le_pow_right₀ g.one (by decide : 1≤2))
  exact ⟨by simpa using mul_le_mul_of_nonneg_right (g.one.trans hk) (g.nonnegative x),
    mul_le_mul_of_nonneg_right hk (g.nonnegative x)⟩

theorem inward_direction {g : Mesh n} {es : Edges n m} {mac : Fin m → Bool}
    (names : NamesNear es g mac) {x y id} (e : Uses es x id y) (rad : mac id=false)
    (bound : g.radius y≤g.factor*g.radius x) : direction g .inward x y := by
  by_cases decreas : g.radius y≤g.radius x
  · exact .inr decreas
  · have less := lt_of_not_ge decreas
    have yp := (g.nonnegative x).trans_lt less
    have xp : 0<g.radius x := by
      by_contra! z
      have : g.radius x=0 := le_antisymm z (g.nonnegative _)
      rw [this,mul_zero] at bound
      exact (not_lt_of_ge bound) yp
    have a := less.le.trans (squares g y).1
    have b := bound.trans (squares g x).2
    exact .inl ⟨xp,yp,names e rad xp yp a b,a,b⟩

theorem outward_direction {g : Mesh n} {es : Edges n m} {mac : Fin m → Bool}
    (names : NamesNear es g mac) {x y id} (e : Uses es x id y) (rad : mac id=false)
    (bound : g.radius x≤g.factor*g.radius y) : direction g .outward x y := by
  by_cases increas : g.radius x≤g.radius y
  · exact .inr increas
  · have less := lt_of_not_ge increas
    have xp := (g.nonnegative y).trans_lt less
    have yp : 0<g.radius y := by
      by_contra! z
      have : g.radius y=0 := le_antisymm z (g.nonnegative _)
      rw [this,mul_zero] at bound
      exact (not_lt_of_ge bound) xp
    have a := bound.trans (squares g y).2
    have b := less.le.trans (squares g x).1
    exact .inl ⟨xp,yp,names e rad xp yp a b,a,b⟩

theorem emit {es : Edges n m} {g : Mesh n} {mac : Fin m → Bool} (v : Nat → Fin n)
    (p : Phase) (s i : Nat) {id} (e : Uses es (v (s+i)) id (v (s+i+1))) (rad : mac id=false)
    (old : fits g p (v (s+i)) (stored g p v s i))
    (new : fits g p (v (s+i+1)) (stored g p v s (i+1)))
    (way : direction g p (v (s+i)) (v (s+i+1))) :
    ⟨atSite g p v s i,some id,atSite g p v s (i+1)⟩∈rows es g mac := by
  let c := atSite g p v s i
  have live : LocalCopies.legal g c := address_legal g old (zero g p v s i)
  have mem : memory g c=stored g p v s i := address_exact g old
  have eq : nextMemory g c (v (s+i+1))=stored g p v s (i+1) := by
    simp only [nextMemory,stored,mem]
    rfl
  apply original_row (c := c) e
  rw [rad,advance,if_pos live]
  simp only [Bool.false_eq_true,if_false]
  change (if direction g p (v (s+i)) (v (s+i+1)) ∧ fits g p (v (s+i+1)) (nextMemory g c (v (s+i+1)))
    then some (address g p (v (s+i+1)) (nextMemory g c (v (s+i+1)))) else none) = _
  rw [eq,if_pos ⟨way,new⟩]
  rfl

/-- Native entry, a single legal zero phase change at the selected minimum,
and the original numbered rows in sequence on both sides. -/
theorem radial_placement {es : Edges n m} {g : Mesh n} {mac : Fin m → Bool}
    (names : NamesNear es g mac) (v : Nat → Fin n) (id : Nat → Fin m) (N : Nat)
    (steps : ∀ i<N, Uses es (v i) (id i) (v (i+1)) ∧ mac (id i)=false)
    (np : MultiGrid.NoPeak (g.radius ∘ v) g.factor N) :
    let pivot := MultiGrid.minimizer (g.radius ∘ v) N
    let inward := atSite g .inward v 0
    let outward := atSite g .outward v pivot
    inward 0=native (v 0) .inward ∧ outward 0=native (v pivot) .outward ∧
    (∀ i<pivot, (⟨inward i,some (id i),inward (i+1)⟩ : Arc n m)∈rows es g mac) ∧
    (⟨inward pivot,none,outward 0⟩ : Arc n m)∈switches g ∧
    (∀ j, pivot+j<N → (⟨outward j,some (id (pivot+j)),outward (j+1)⟩ : Arc n m)∈rows es g mac) ∧
    legal g (outward (N-pivot)) := by
  let p := MultiGrid.minimizer (g.radius ∘ v) N
  have inside : p≤N := (MultiGrid.minimizer_spec _ _).1
  have halves := MultiGrid.halves np
  have down (i : Nat) (hi : i≤p) : fits g .inward (v (0+i)) (stored g .inward v 0 i) := by
    apply inward_fits
    intro j _ jr
    exact halves.1 j (0+i) jr (by simpa using hi)
  have up (i : Nat) (hi : p+i≤N) : fits g .outward (v (p+i)) (stored g .outward v p i) := by
    apply outward_fits
    intro j hj jr
    exact halves.2 j (p+i) hj jr hi
  refine ⟨initial _ _ _ _,initial _ _ _ _,?_,?_,?_,?_⟩
  · intro i hi
    obtain ⟨e,rad⟩ := steps i (hi.trans_le inside)
    apply emit (s := 0) (i := i) v .inward (by simpa using e) rad (down i (by omega)) (down (i+1) (by omega))
    apply inward_direction names (by simpa using e) rad
    simpa using halves.1 i (i+1) (by omega) (by omega)
  · change (⟨atSite g .inward v 0 p,none,atSite g .outward v p 0⟩ : Arc n m)∈switches g
    rw [initial]
    have site : (atSite g .inward v 0 p).site=v p := by simp [atSite,address]
    simpa only [site] using switch_mem (m := m) (atSite g .inward v 0 p) rfl
      (address_legal g (down p le_rfl) (zero _ _ _ _ _))
  · intro j endJ
    obtain ⟨e,rad⟩ := steps (p+j) endJ
    apply emit v .outward p j e rad (up j (by omega)) (up (j+1) (by omega))
    exact outward_direction names e rad (halves.2 (p+j) (p+j+1) (by omega) (by omega) (by omega))
  · exact address_legal g (up (N-p) (by omega)) (zero _ _ _ _ _)

end UndirectedSSSP.LocalPlacement
