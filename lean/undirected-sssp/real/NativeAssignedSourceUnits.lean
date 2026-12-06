import NativePreplacementClocks

/-! The root unit used when a residual route is certified by an entire
combined component is the unit issued by its native scale program. -/
noncomputable section
namespace UndirectedSSSP.NativeAssignedSourceUnits
open scoped NNReal
open NativeMergeHierarchy (Tree Link)
open NativeScaleRoots (Level Metric prepare assign select compute)
open NativeGraftPositiveScale (Input Edge view)
open NativePreplacementClocks (weight Host hosts ratio)
variable {n : Nat} (C : Nat) (cp : 0<C)

def unit (t : Input n) : ℝ :=
  match NativeScaleMass.native C cp (view t) with
  | .leaf _ => 0
  | .join _ e _ => e.height.now.tape.unit

private theorem mass_nonneg (t : Input n) : 0≤weight t :=
  List.sum_nonneg (fun _ h => by obtain ⟨e,_,rfl⟩ := List.mem_map.mp h;exact e.id.coe_nonneg)

theorem funds_nonneg (t : Input n) (ordered : t.Ordered) (free : ∀e∈t.links,e.height≤0→(e.id:ℝ)=0) :
    0≤NativeScaleClocks.allowance none (NativeScaleMass.native C cp (view t)) := by
  apply le_trans _ (NativePreplacementClocks.budget C cp t ordered free)
  apply List.sum_nonneg
  intro x hx
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hx
  exact div_nonneg (mass_nonneg _) (NativePreplacementClocks.positive C cp t ordered k hk).le

theorem normalized (t : Input n) (ordered : t.Ordered) (free : ∀e∈t.links,e.height≤0→(e.id:ℝ)=0) :
    0≤unit C cp t ∧ weight t≤unit C cp t*NativeScaleClocks.allowance none (NativeScaleMass.native C cp (view t)) := by
  cases t with
  | leaf x => simp [unit,NativeScaleMass.native,view,prepare,assign,weight,Tree.links]
  | join l e r =>
    let t := l.join e r
    have funded := NativePreplacementClocks.budget C cp t ordered free
    by_cases pos : 0<e.height
    · let shape : Metric := ⟨e.height,pos,e.id⟩
      let L := prepare C cp (view l)
      let R := prepare C cp (view r)
      let v := select (compute C cp shape L R) none
      let z : Link n (Edge n) Level := ⟨e.tail,e.head,e,v⟩
      have computed : NativeScaleMass.native C cp (view t)=
          .join (assign (some v.now) L) z (assign (some v.now) R) := by
        unfold t NativeScaleMass.native
        rw [view,dite_eq_left pos]
        rfl
      let h : Host t := ⟨.root,v⟩
      have entered : h∈hosts C cp t := by
        unfold hosts
        rw [computed]
        exact List.mem_cons_self
      have same : unit C cp t=v.now.tape.unit := by rw [unit,computed]
      have positive := NativePreplacementClocks.positive C cp t ordered h entered
      have affordable : ratio h≤NativeScaleClocks.allowance none (NativeScaleMass.native C cp (view t)) := by
        apply le_trans _ funded
        apply List.single_le_sum _ _ (List.mem_map_of_mem (f:=ratio) entered)
        intro x hx
        obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hx
        exact div_nonneg (mass_nonneg _) (NativePreplacementClocks.positive C cp t ordered k hk).le
      change 0≤unit C cp t ∧ weight t≤unit C cp t*_
      rw [same]
      refine ⟨positive.le,?_⟩
      rw [mul_comm]
      exact (div_le_iff₀ positive).mp affordable
    · have zero : weight t≤0 := by
        have bound := NativePreplacementClocks.mass_bound t ordered free
        simpa [t,view,pos,NativeScaleRoots.physicalMass,Tree.links] using bound
      have empty : unit C cp t=0 := by simp [unit,t,view,pos,NativeScaleMass.native,prepare,assign]
      change 0≤unit C cp t ∧ weight t≤unit C cp t*_
      rw [empty,zero_mul]
      exact ⟨le_rfl,zero⟩

end UndirectedSSSP.NativeAssignedSourceUnits
