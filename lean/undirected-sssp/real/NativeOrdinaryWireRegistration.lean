import NativeOrdinaryWriters
import NativePrices

/-! Every scalar row emitted by the clipped copy program returns to its installed numeric address. -/
noncomputable section
namespace UndirectedSSSP.NativeOrdinaryWireRegistration
open scoped NNReal
open OriginalOutput (Graph)
variable {V I : Type} {k m w : Nat} (G : Graph V ℝ≥0 I) (site : Fin k→V)
  (wires : Vector (NativeSubatomBusinessRows.Wire (Fin k) m) w) (owner : Fin k→Nat)
  (root : Nat) (fallback : Fin k)

theorem registered : NativePrices.Registered (NativeOrdinaryWriters.ports owner root fallback)
    (NativeOrdinaryWriters.writers G site wires owner) := by
  intro b listed row member y target _
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp listed
  rcases List.mem_cons.mp member with rfl|more
  · cases target
  rcases List.mem_cons.mp more with rfl|never
  · obtain rfl := Option.some.inj target
    rw [NativeOrdinaryWriters.destination]
    rfl
  · cases never

theorem injective : Function.Injective
    (fun a => ((NativeOrdinaryWriters.ports owner root fallback).template a).address) :=
  fun _ _ same => Fin.ext same

end UndirectedSSSP.NativeOrdinaryWireRegistration
