import NativeGrid

/-! Original numbered radial tests, route optimality under substitution, and
their composition with the native-address scatter. -/
namespace UndirectedSSSP.LocalAdmission
open LocalArms LocalCopies LocalPlacement
open OriginalSSSP (Edges)
open PathBound (Weighted)
open Bottleneck (Below Path)
open scoped NNReal
noncomputable section
variable {n m : Nat}

def priced (es : Edges n m) (a : ℝ) :=
  ((List.finRange m).filter (fun id => decide (Price es id<a))).map (NativeGrid.record es)

theorem strict_edge {es : Edges n m} {a : ℝ} {x y : Fin n} {w : ℝ≥0}
    (e : Kruskal.edges (priced es a) x w y) : physical es x w y ∧ (w:ℝ)<a := by
  obtain ⟨row,mem,weight,ends⟩ := e
  obtain ⟨id,inside,rfl⟩ := List.mem_map.mp mem
  have bound := of_decide_eq_true (List.mem_filter.mp inside).2
  change w=(es.get id).weight at weight
  subst w
  refine ⟨⟨id,⟨es.get id,rfl,rfl,?_⟩,rfl⟩,bound⟩
  rcases ends with ⟨hx,hy⟩ | ⟨hx,hy⟩
  · exact .inl ⟨hx.symm,hy.symm⟩
  · exact .inr ⟨hy.symm,hx.symm⟩

theorem threshold {es : Edges n m} (a : ℝ) (x y : Fin n) :
    NearGraph.components (priced es a) x=NearGraph.components (priced es a) y ↔
    Path (fun u v => ∃ w, physical es u w v ∧ w<a) x y := by
  rw [NearGraph.same_component]
  constructor
  · apply Path.mono
    rintro u v ⟨w,e⟩
    exact ⟨w,(strict_edge e).1,(strict_edge e).2⟩
  · apply Path.mono
    rintro u v ⟨w,⟨id,hinc,rfl⟩,cheap⟩
    obtain ⟨e,look,_,dir⟩ := hinc
    have eq : es.get id=e := Option.some.inj look
    subst e
    refine ⟨(es.get id).weight,NativeGrid.record es id,List.mem_map.mpr
      ⟨id,List.mem_filter.mpr ⟨FiniteMetric.member_range _,decide_eq_true cheap⟩,rfl⟩,rfl,?_⟩
    rcases dir with ⟨hu,hv⟩ | ⟨hu,hv⟩
    · exact .inl ⟨hu.symm,hv.symm⟩
    · exact .inr ⟨hv.symm,hu.symm⟩

/-- A reference realization of the strict pivot bottleneck test. Equality
w=n³σ selects a macro. The sparse tree query may replace this component
test by the threshold equivalence of a certified MST. -/
def macroRow (es : Edges n m) (f : Forest es) (id : Fin m) : Bool :=
  let c := NearGraph.components (priced es (Price es id/(n:ℝ)^3))
  decide (c (data es f (es.get id).left).owner ≠ c (data es f (es.get id).right).owner)

theorem macro_exact {es : Edges n m} (f : Forest es) {x y id} (inc : Uses es x id y) :
    macroRow es f id=false ↔
      Path (fun u v => ∃ w, physical es u w v ∧ w<Price es id/(n:ℝ)^3)
        (data es f x).owner (data es f y).owner := by
  obtain ⟨e,lookup,_,ends⟩ := inc
  have eq : es.get id=e := Option.some.inj lookup
  subst e
  rw [←threshold]
  rcases ends with ⟨hx,hy⟩ | ⟨hx,hy⟩
  · simp only [macroRow,hx,hy,decide_eq_false_iff_not,not_not]
  · simp only [macroRow,hx,hy,decide_eq_false_iff_not,not_not]
    exact eq_comm

theorem arm_below {es : Edges n m} {f : Forest es} {x : Fin n} {d : Datum n} (p : Arm f x d) :
    Path (Below (physical es) d.radius) x d.owner := by
  induction p with
  | stop => exact .nil _
  | @step x y id d parent _ ih =>
    have old := ih.mono (fun ⟨w,e,h⟩ => (⟨w,e,h.trans (le_max_right (Price es id) d.radius)⟩ :
      Below (physical es) (max (Price es id) d.radius) _ _))
    exact .cons ⟨Price es id,⟨id,f.incidence parent,rfl⟩,le_max_left _ _⟩ old

/-- A property of the selected rooted forest, expressed solely using roots
of its parent table and paths of original numbered edges. -/
def RootMinimal (es : Edges n m) (f : Forest es) : Prop :=
  ∀ x q a, f.parent.get q=none → 0≤a → Path (Below (physical es) a) x q → (data es f x).radius≤a

theorem edge_level {es : Edges n m} {f : Forest es} (minimal : RootMinimal es f)
    {x y id} (e : Uses es x id y) :
    (data es f x).radius≤max (Price es id) (data es f y).radius := by
  let d := data es f y
  let t := max (Price es id) d.radius
  have pt := computed f y
  have path := (arm_below pt).mono (fun ⟨w,h,p⟩ => (⟨w,h,p.trans (le_max_right (Price es id) d.radius)⟩ :
    Below (physical es) t _ _))
  exact minimal x d.owner t (arm_properties pt).1
    ((arm_properties pt).2.1.trans (le_max_right _ _)) (.cons ⟨_,⟨id,e,rfl⟩,le_max_left _ _⟩ path)

theorem radial {es : Edges n m} {f : Forest es} (minimal : RootMinimal es f) (large : 2≤n)
    {x y id} (e : Uses es x id y) (low : macroRow es f id=false) :
    RadialPaths.Radial (geometry es f large) x (Price es id) y := by
  have xbound := edge_level minimal e
  have ybound := edge_level minimal e.reverse
  refine ⟨⟨id,e,rfl⟩,(es.get id).weight.property,?_,?_⟩
  · change (data es f y).radius=(data es f x).radius ∨ (data es f y).radius≤Price es id
    by_cases yes : (data es f y).radius≤Price es id
    · exact .inr yes
    · left
      apply le_antisymm
      · exact (le_max_iff.mp ybound).resolve_left yes
      · rw [max_eq_right (le_of_not_ge yes)] at xbound
        exact xbound
  · exact ((macro_exact f e).mp low).mono (fun ⟨w,inc,h⟩ => ⟨w,inc,h.le⟩)

def radii (es : Edges n m) (f : Forest es) (x : Fin n) : ℝ≥0 :=
  ⟨(data es f x).radius,(arm_properties (computed f x)).2.1⟩

theorem add_total (w : Nat → ℝ) (s i j : Nat) :
    RadialPaths.total w s (i+j)=RadialPaths.total w s i+RadialPaths.total w (s+i) j := by
  induction j with
  | zero => simp [RadialPaths.total]
  | succ j ih =>
    change RadialPaths.total w s (i+j)+w (s+(i+j)) =
      RadialPaths.total w s i+(RadialPaths.total w (s+i) j+w (s+i+j))
    rw [ih,Nat.add_assoc,add_assoc]

theorem segment_walk {es : Edges n m} (v : Nat → Fin n) (id : Nat → Fin m) (N : Nat)
    (steps : ∀i<N, Uses es (v i) (id i) (v (i+1))) (s l : Nat) (inRange : s+l≤N) :
    Weighted (physical es) (v s) (v (s+l)) (RadialPaths.total (fun i => Price es (id i)) s l) := by
  induction l with
  | zero => exact .nil _
  | succ l ih =>
    have one := Weighted.cons (show physical es (v (s+l)) (Price es (id (s+l))) (v (s+l+1)) from
      ⟨_,steps _ (by omega),rfl⟩) (Weighted.nil _)
    simpa only [add_zero, Nat.add_assoc, RadialPaths.total] using
      DistortedRadial.append (ih (by omega)) one

/-- For an ordinary shortest numbered path, all local subword obligations
follow from optimality of the single whole path by literal substitution. -/
theorem shortest_parts {es : Edges n m} (v : Nat → Fin n) (id : Nat → Fin m) (N : Nat)
    (steps : ∀i<N, Uses es (v i) (id i) (v (i+1)))
    (optimal : ∀a, Weighted (physical es) (v 0) (v N) a →
      RadialPaths.total (fun i => Price es (id i)) 0 N≤a) (s l : Nat) (endL : s+l≤N)
    (a : ℝ) (p : Weighted (physical es) (v s) (v (s+l)) a) :
    RadialPaths.total (fun i => Price es (id i)) s l≤a := by
  let w := fun i => Price es (id i)
  let rem := N-(s+l)
  have full : s+l+rem=N := by dsimp [rem]; omega
  have front := segment_walk v id N steps 0 s (by omega)
  have suffix := segment_walk v id N steps (s+l) rem (by omega)
  rw [full] at suffix
  have substituted := DistortedRadial.append (DistortedRadial.append (by simpa using front) p) suffix
  have h := optimal _ substituted
  change RadialPaths.total w 0 N≤RadialPaths.total w 0 s+a+RadialPaths.total w (s+l) rem at h
  have us := add_total w 0 (s+l) rem
  have inner := add_total w 0 s l
  simp only [Nat.zero_add,full] at us inner
  change RadialPaths.total w s l≤a
  linarith only [us,inner,h]

end
end UndirectedSSSP.LocalAdmission
