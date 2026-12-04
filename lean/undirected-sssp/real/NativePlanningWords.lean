import NativePositivePlanning
import NativePlanningDetours

/-! Transport selected positive words to the packed atom graph. Each
numbered occurrence reads the inverse of the original row packing.
Every subword retains its full cost and arbitrary-endpoint distortion. -/
noncomputable section
namespace UndirectedSSSP.NativePlanningWords
open scoped NNReal
open ExecutableFrontend (SourceMask inputGraph)
open NativePositivePlanning (Size site Id edges)
open OriginalSSSP (Edges)
open LocalArms (Uses Price physical)
open LocalWords (Protected)
open PathBound (Weighted)
variable {n m : Nat} {es : Edges n m} {s : Fin n} (mask : SourceMask es s)

theorem weighted {u v : Fin n} {d : ℝ≥0} (walk : OriginalOutput.OriginalWalk (inputGraph es) u v d) :
    Weighted (physical es) u v (d:ℝ) := by
  induction walk with
  | nil => exact .nil _
  | @snoc x y a b i _ e _ ih =>
    obtain ⟨r,read,price,way⟩ := e
    obtain rfl := Option.some.inj read
    have arc : physical es x (b:ℝ) y := ⟨i,⟨_,rfl,rfl,way⟩,congrArg ((↑) : ℝ≥0 → ℝ) price⟩
    have one : Weighted (physical es) x y (b:ℝ) := by simpa only [add_zero] using Weighted.cons arc (.nil _)
    exact_mod_cast DictionaryFailures.append_walk ih one

variable (v : Nat → Fin n) (id : Nat → Fin m) (N : Nat) {C : ℝ}

/-- All sites of a positive-length word are in the selected component
as soon as its actual first entrance is active. -/
theorem active (start : mask.active (v 0)) (rows : ∀i<N,Uses es (v i) (id i) (v (i+1))) :
    ∀ i≤N,mask.active (v i) := by
  intro i
  induction i with
  | zero => exact fun _ => start
  | succ i ih => exact fun h => NativePositivePlanning.active_edge mask (rows i (by omega)) (ih (by omega))

theorem lookup (live : ∀ i≤N,mask.active (v i)) (used : ∀i<N,Uses es (v i) (id i) (v (i+1)))
    (positive : ∀i<N,0<(es.get (id i)).weight) (protectedWord : Protected es v id N C) {i : Nat} (hi : i<N) :
    ∃ j : Id mask,(NativePositivePlanning.inverse mask).get (id i)=some j ∧ mask.pack.originalId j=id i ∧
      Uses (edges mask) (site mask (v i)) j (site mask (v (i+1))) ∧ ((edges mask).get j).weight=(es.get (id i)).weight := by
  have pre := live i (by omega)
  have post := live (i+1) (by omega)
  have different : site mask (v i)≠site mask (v (i+1)) := by
    intro eq
    have path := weighted (NativePositivePlanning.fiber mask pre post eq)
    have no := protectedWord i 1 (by omega) 0 path
    simp only [RadialPaths.total,Nat.add_zero,zero_add,mul_zero] at no
    exact (not_le_of_gt (show (0:ℝ)<Price es (id i) by exact_mod_cast positive i hi)) no
  obtain ⟨_,read,_,way⟩ := used i hi
  obtain rfl := Option.some.inj read
  have left : mask.active (es.get (id i)).left := by
    rcases way with ⟨a,_⟩|⟨a,_⟩
    · exact a ▸ pre
    · exact a ▸ post
  have apart : site mask (es.get (id i)).left≠site mask (es.get (id i)).right := by
    rcases way with ⟨a,b⟩|⟨a,b⟩ <;> rw [a,b]
    · exact different
    · exact Ne.symm different
  obtain ⟨j,key,old,save⟩ := NativePositivePlanning.kept mask (id i) left apart
  refine ⟨j,key,old,⟨_,rfl,rfl,?_⟩,congrArg OriginalOutput.Edge.weight save⟩
  rw [save]
  rcases way with ⟨a,b⟩|⟨a,b⟩
  · exact .inl ⟨congrArg (site mask) a,congrArg (site mask) b⟩
  · exact .inr ⟨congrArg (site mask) a,congrArg (site mask) b⟩

/-- Extend the finite word by repeating its first packed ID. Only the
positions strictly below its original length are used by the compiler. -/
def reread (nonnil : 0<N) (present : ∀i<N,((NativePositivePlanning.inverse mask).get (id i)).isSome) :
    Nat → Id mask :=
  let table := NativePositivePlanning.inverse mask
  let first := (table.get (id 0)).get (present 0 nonnil)
  fun i => if hi : i<N then (table.get (id i)).get (present i hi) else first

theorem reread_at (nonnil : 0<N) (present : ∀i<N,((NativePositivePlanning.inverse mask).get (id i)).isSome)
    {i : Nat} (hi : i<N) {j : Id mask} (atPos : (NativePositivePlanning.inverse mask).get (id i)=some j) :
    reread mask id N nonnil present i=j := by
  simp only [reread,dite_eq_left hi]
  exact Option.get_of_mem (present i hi) atPos

theorem projected (start : mask.active (v 0)) (nonnil : 0<N) (rows : ∀i<N,Uses es (v i) (id i) (v (i+1)))
    (positive : ∀i<N,0<(es.get (id i)).weight) (protectedWord : Protected es v id N C) :
    ∃present : ∀i<N,((NativePositivePlanning.inverse mask).get (id i)).isSome,
      let key := reread mask id N nonnil present
      (∀i<N,mask.pack.originalId (key i)=id i ∧ Uses (edges mask) (site mask (v i)) (key i) (site mask (v (i+1)))) ∧
      Protected (edges mask) (site mask ∘ v) key N C := by
  have live := active mask v id N start rows
  have found := fun i h => lookup mask v id N live rows positive protectedWord (i:=i) h
  have present (i : Nat) (h : i<N) : ((NativePositivePlanning.inverse mask).get (id i)).isSome := by
    obtain ⟨_,atI,_⟩ := found i h
    simp [atI]
  let key := reread mask id N nonnil present
  have read (i : Nat) (hi : i<N) : mask.pack.originalId (key i)=id i ∧
      Uses (edges mask) (site mask (v i)) (key i) (site mask (v (i+1))) ∧ Price (edges mask) (key i)=Price es (id i) := by
    obtain ⟨j,atJ,old,used,price⟩ := found i hi
    rw [show key i=j from reread_at mask id N nonnil present hi atJ]
    exact ⟨old,used,congrArg ((↑) : ℝ≥0 → ℝ) price⟩
  have total (l k : Nat) (within : l+k≤N) : RadialPaths.total (fun i => Price (edges mask) (key i)) l k=RadialPaths.total (fun i => Price es (id i)) l k := by
    induction k with
    | zero => rfl
    | succ k ih => rw [RadialPaths.total,RadialPaths.total,ih (by omega), (read (l+k) (by omega)).2.2]
  refine ⟨present,fun i h => ⟨(read i h).1,(read i h).2.1⟩,?_⟩
  intro l k within c walk
  obtain ⟨d,cost,real⟩ := NativePositivePlanning.lift mask walk (live l (by omega)) (live (l+k) within) rfl rfl
  change RadialPaths.total (fun i => Price (edges mask) (key i)) l k≤C*c
  rw [total l k within,←cost]
  exact protectedWord l k within _ (weighted real)

end UndirectedSSSP.NativePlanningWords
