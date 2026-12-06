import NativeGraftEmitter
import NativeBaseEntryFunding

/-! The actual target chosen for every exterior entry is on its native
radius band. Its charged ticket therefore has zero memory debt, with the
full genuine passive envelope available at its physical callback. -/
noncomputable section
set_option maxHeartbeats 1800000
set_option quotPrecheck false
namespace UndirectedSSSP.NativeGraftNativeEntry
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (geometry)
open NativeMemoryJobs (Handle capacity)
open NativeGraftPassivePrices (delta epsilon positive)
open NativeGraftLowClocks (Chosen actual)
open NativeBodyMemory (native fromGeometry radius bodyOrder)
open NativeMemoryCopies (read bottom)
open NativeRoles (Address)
open NativeCopiedBoundary (label)
open MemoryBands (Band)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s}
  (q : mask.Quotient) (limit : NativeGraftWords.ServiceForest)
local notation "N" => q.addresses.size
local notation "P" => NativeRadialCompiler.parameters N
local notation "G" => geometry q P
local notation "T" => NativeRoles.table G
local notation "M" => fromGeometry G
local notation "D" => NativeGraftWords.forest q limit delta positive
local notation "K" => capacity q D

theorem native_bottom (v : Fin N) (j : Fin (G).bodyCount) (owned : (G).owner.get v=some j) :
    ∃b,native M v=some b ∧ 0<b.bottom ∧ b.bottom≤radius G v ∧ radius G v<2*b.bottom := by
  obtain ⟨c,atV,_,rad,mem⟩ := NativeBodyMemory.geometry_owned G v owned
  obtain ⟨e,present,assign⟩ := List.mem_map.mp mem
  have eq := congrArg Prod.fst assign
  change e=c.1 at eq
  have live (a) (ha : a∈bodyOrder G j) : 0<a.2 := by
    unfold bodyOrder NativeBodyMemory.ordered at ha
    rw [SSSP.OrderedGrouping.Costs.sort_correct] at ha
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ((List.mergeSort_perm ..).mem_iff.mp ha)
    exact NativeMemoryRegistration.soft q P x j ((BodyAssembly.bodySites_mem _ _ _).mp hx)
  have within := (MemoryBands.build_bounds _ live (NativeBodyMemory.bodyOrder_sorted G j)).1 e present
  rw [eq] at within
  rw [←rad]
  exact ⟨c.1.band,by simp [native,atV],within.1,within.2.1,by simpa [MemoryBands.twice,two_mul] using within.2.2⟩

theorem entry_price {pick : Address N→Fin K} (chosen : Chosen q limit pick)
    (v : Fin N) (j : Fin (G).bodyCount) (owned : (G).owner.get v=some j) (d : ℝ≥0) :
    NativeCopiedRows.adjust T (bottom M) (actual q limit pick ⟨v,.entry⟩) d=
      (d:ℝ)-radius G v+((T).get v).envelope.a.eval/4 := by
  let t := actual q limit pick ⟨v,.entry⟩
  obtain ⟨b,band,_,lower,_⟩ := native_bottom q v j owned
  have selected := NativeGraftEmitter.native_read q limit chosen (⟨v,.entry⟩ : Address N)
  have base : bottom M t=b.bottom := by
    change ((read M t).join.map Band.bottom).getD 0=_
    rw [show read M t=some (native M v) from selected,band];rfl
  have rad : (((T).get v).radius:ℝ)=radius G v := by rw [NativeRoles.table_read];rfl
  change PhysicalPrices.passive d ((T).get v).radius ((T).get v).envelope.a.eval (bottom M t)=_
  rw [rad,base,PhysicalPrices.passive,PhysicalPrices.native_debt lower,sub_zero]

end UndirectedSSSP.NativeGraftNativeEntry
