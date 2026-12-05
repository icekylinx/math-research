import NativeAssignedGraftActiveCharge

/-! The real backward band transition determines whether an active
observer shares the target container or pays its concrete movement price. -/
noncomputable section
set_option maxHeartbeats 3600000
set_option quotPrecheck false
set_option Elab.async false
namespace UndirectedSSSP.NativeAssignedGraftActiveLeg
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (geometry)
open NativeGraftPassivePrices (delta epsilon positive)
open NativeCopiedReadyRows (Scope proxy)
open NativeBodyMemory (radius native)
open NativeMemoryJobs (Handle capacity roster scope)
open NativeMemoryCopies (old read)
open NativeMemoryOperating (currentRow)
open NativeMemoryRegistration (raw micro)
open NativeOldRegistration (base test)
open MemoryBands (Band advance)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s}
  (q : mask.Quotient) (limit : Nat)
local notation "N" => q.addresses.size
local notation "D" => NativeAssignedGraftChoice.forest q limit
local notation "cfg" => NativeAssignedGraftChoice.configuration q limit
local notation "inside" => NativeAssignedMountedRows.mounted_root (NativeMemoryGraft.prices q delta) (NativeGraftedClocks.run q limit delta) positive
local notation "guard" => NativeAssignedCalibratedJobs.guard_ok N
local notation "P" => NativeRadialCompiler.parameters N
local notation "G" => geometry q P
local notation "T" => NativeRoles.table G
local notation "M" => NativeBodyMemory.fromGeometry G
local notation "E" => HardeningPipeline.edges q.numerical
local notation "L" => NativeAssignedGraftChoice.layout q limit
local notation "clock" => (cfg).family.clock
local notation "kept" => NativeCopiedRows.register (NativeRoles.operations E T (P).guard) (L).placement (L).permits

open NativeAssignedGraftActiveCharge (fee)
open NativeActivePayments (Charge)

theorem classify (r : currentRow q D) (stored : r∈kept) (a : Handle q D)
    (fromReceipt : r.tail.role.role=.receipt) (toSentinel : r.head.role.role=.sentinel)
    (slots : old r.launchSlot=old r.fromSlot) (listed : a∈roster q P D) (launcher : proxy r∈roster q P D)
    (here : Scope T (L).placement a r) (j : Fin (G).bodyCount) (oa : (G).owner.get a.site=some j)
    (ox : (G).owner.get r.tail.site=some j) (oy : (G).owner.get r.head.site=some j)
    (past next : Band ℝ) (own : native M r.tail.site=some next) (endBand : read M r.head=some (some past))
    (bottom : Fin N→ℝ) (head : bottom r.head.site=past.bottom)
    (source : bottom r.tail.site=(advance past next (decide (4*max (radius G r.tail.site:ℝ) (radius G r.head.site)<((E).get r.op.id).weight))).bottom)
    (launchBand : read M (proxy r)=some (some (advance past next (decide (4*max (radius G r.tail.site:ℝ) (radius G r.head.site)<((E).get r.op.id).weight))))) :
    ((clock a).tree=(clock r.head).tree ∧ (cfg).family.scope a=(cfg).family.scope r.head) ∨
      ∃cost : ℝ,0≤cost ∧ test cost (clock a) (clock r.head)=true ∧
        Charge G bottom r.tail.site r.head.site ((E).get r.op.id).weight cost := by
  let x := (radius G r.tail.site:ℝ)
  let y := (radius G r.head.site:ℝ)
  let w := (((E).get r.op.id).weight:ℝ)
  have xp : 0≤x := NNReal.coe_nonneg _
  have nn : 0≤fee w x y :=
    (show 0≤2*x/65536 by positivity).trans ((le_max_left ..).trans (le_max_right ..))
  have work := NativeAssignedGraftActiveCharge.working q limit r stored a fromReceipt slots launcher here j ox oy
  obtain ⟨b,actual,_,lower,_⟩ := NativeGraftNativeEntry.native_bottom q r.tail.site j ox
  have eq : b=next := Option.some.inj (actual.symm.trans own)
  subst b
  change bottom r.tail.site=(advance past next (decide (4*max x y<w))).bottom at source
  change read M (proxy r)=some (some (advance past next (decide (4*max x y<w)))) at launchBand
  by_cases long : 4*max x y<w
  · simp only [decide_eq_true long,advance,Bool.true_or,↓reduceIte] at source
    exact .inr ⟨fee w x y,nn,work,.longReset (source ▸ lower) long le_rfl⟩
  · have short := le_of_not_gt long
    simp only [decide_eq_false long] at source launchBand
    by_cases unbroken : next.index<past.index → next.index+1≥past.index ∧ past.segment=next.segment
    · have branch := NativeAssignedMountedActiveShort.actual q P D delta 0 (inside) delta.coe_nonneg (guard) epsilon
        (by norm_num [delta,epsilon]) r a stored
        fromReceipt toSentinel slots j oa ox oy listed launcher here past next own endBand launchBand short unbroken
      rcases branch with share|free
      · exact .inl share
      · have same : bottom r.tail.site=bottom r.head.site ∨ bottom r.tail.site≤x := by
          rcases MemoryBands.advance_shape past next false with native|⟨old,_,_⟩
          · exact .inr (by rw [source,native];exact lower)
          · exact .inl (by rw [source,old,head])
        exact .inr ⟨0,le_rfl,free,.regular same (.inl le_rfl)⟩
    · have down : next.index<past.index := by by_contra ne;exact unbroken (fun lt => False.elim (ne lt))
      have reset : next.index+1<past.index ∨ next.segment≠past.segment := by
        by_cases jump : next.index+1<past.index
        · exact .inl jump
        · exact .inr (fun eq => unbroken (fun _ => ⟨le_of_not_gt jump,eq.symm⟩))
      have possible := NativeMemoryShort.receipt q P D _ _ endBand
      have resetBand := NativeMemoryOrder.short_downward G (NativeMemoryRegistration.soft q P) oy ox possible own down reset
      have window := NativeMemoryOrder.available_window G (NativeMemoryRegistration.soft q P) _ possible
      have paid := NativeAssignedGraftActiveCharge.short_fee short resetBand.2 window.2.2 window.1.le
      refine .inr ⟨fee w x y,nn,work,.shortReset ?_ ?_ ?_⟩
      · rw [source,resetBand.1];exact lower
      · rw [head]; exact resetBand.2
      · rw [head]; exact paid

end UndirectedSSSP.NativeAssignedGraftActiveLeg
