import NativeAssignedWeightedSlots

/-! Aggregate normalized widths of residual visits by their actual root
address. Repeated visits to one component accumulate in the same cell. -/
noncomputable section
namespace UndirectedSSSP.NativeAssignedSourceLoad
variable {n : Nat}

private def addresses (xs : List (Fin n × ℝ)) :
    List (NativeAssignedWeightedSlots.Slot (fun _ : Fin n => 1) × ℝ) :=
  xs.map (fun p => (⟨p.1,0⟩,p.2))

def load (xs : List (Fin n × ℝ)) (i : Fin n) :=
  NativeAssignedWeightedSlots.load (fun _ : Fin n => 1) (addresses xs) ⟨i,0⟩

def maximum (xs : List (Fin n × ℝ)) := ((List.finRange n).map (load xs)).foldr max 0

theorem positive (xs : List (Fin n × ℝ)) : 0≤maximum xs := by
  unfold maximum
  generalize ((List.finRange n).map (load xs))=ls
  induction ls with
  | nil => exact le_rfl
  | cons x xs ih => exact ih.trans (le_max_right ..)

theorem covers (xs : List (Fin n × ℝ)) (i : Fin n) : load xs i≤maximum xs := by
  have occurs := List.mem_map_of_mem (f:=load xs) (List.mem_finRange i)
  unfold maximum
  generalize ((List.finRange n).map (load xs))=ls at *
  induction ls with
  | nil => contradiction
  | cons x xs ih =>
    rcases List.mem_cons.mp occurs with eq|later
    · exact eq ▸ le_max_left ..
    · exact (ih later).trans (le_max_right ..)

theorem bounded (xs : List (Fin n × ℝ)) (bill : Fin n→ℝ) (nonneg : ∀i,0≤bill i) :
    (xs.map (fun p => p.2*bill p.1)).sum≤maximum xs*(∑i,bill i) := by
  let cost := fun s : NativeAssignedWeightedSlots.Slot (fun _ : Fin n => 1) => bill s.1
  have exact_ := NativeAssignedWeightedSlots.exact_cost (fun _ : Fin n => 1) cost (addresses xs)
  have eq : (xs.map (fun p => p.2*bill p.1)).sum=∑i : Fin n,load xs i*bill i := by
    have zero : (default : Fin 1)=0 := Subsingleton.elim ..
    simpa only [addresses,List.map_map,Function.comp_def,cost,Fintype.sum_unique,zero,load] using exact_
  rw [eq,Finset.mul_sum]
  exact Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (covers xs i) (nonneg i))

end UndirectedSSSP.NativeAssignedSourceLoad
