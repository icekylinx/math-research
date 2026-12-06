import NativeMemoryPriceBounds
import NativeAssignedMountedShort
import NativeAssignedMountedRear

/-! Each registered passive same-body move with the actual advancing memory
passes the difference of its exact copied adjusted prices on the physical forest.
The proof treats all three transitions on the chosen memory bands. -/
noncomputable section
set_option maxHeartbeats 2600000
set_option quotPrecheck false
namespace UndirectedSSSP.NativeAssignedMountedPassivePrice
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (Parameters geometry)
open NativeMemoryJobs (Forest Handle roster clock capacity)
open NativeMemoryRegistration (raw micro)
open NativeMemoryOperating (currentRow)
open NativeMemoryCopies (read bottom)
open NativeMemoryTargets (direction)
open NativeMemoryPriceBounds (envelope)
open NativeOldRegistration (test)
open NativeBodyMemory (native radius)
open MemoryBands (Band advance)
open OrderedCuts (Hierarchy)
open PhysicalPrices (passive)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s}
  (q : mask.Quotient) (p : Parameters) (D : Forest q.addresses.size)
local notation "G" => geometry q p
local notation "T" => NativeRoles.table G
local notation "M" => NativeBodyMemory.fromGeometry G
local notation "E" => HardeningPipeline.edges q.numerical
local notation "ops" => NativeRoles.operations E T p.guard

private theorem modes (role : NativeRoles.Role) (v : role.real=false) : direction role=some false ∧ role≠.late := by
  cases role <;> simp_all [NativeRoles.Role.real,direction]

variable (δ : ℝ) (seed : Fin (capacity q D)) (inRoot : D.fallback.tree<D.count) (dp : 0≤δ) (guard : 1≤p.guard) (η : ℝ)
local notation "assigned" => NativeAssignedPromotedJobs.program q p D δ seed inRoot dp guard η (micro q) (NativeMemoryRegistration.micro_positive q)
local notation "priorClock" => NativeAssignedPromotedJobs.start q p D δ seed inRoot dp guard
local notation "afterClock" => NativeAssignedPromotedJobs.clock q p D δ seed inRoot dp guard η (micro q)
local notation "scope_" => NativeAssignedMountedScopes.scope q p D δ seed inRoot dp guard η
theorem actual (dc : δ≤1/786432) (ec : η≤1/65536) (gap : 12*δ≤η) (r : currentRow q D)
    (stored : r∈NativeCopiedRows.register ops (assigned).placement (assigned).permits)
    (j : Fin (geometry q p).bodyCount) (ox : (G).owner.get r.tail.site=some j) (oy : (G).owner.get r.head.site=some j)
    (vx : r.tail.role.role.real=false) (vy : r.head.role.role.real=false)
    (past new : Band ℝ) (old : read M r.tail=some (some past)) (fresh : native M r.head.site=some new)
    (used : read M r.head=some (some (advance past new (NativeBodyMemory.longEdge G r.op)))) (d : ℝ≥0) :
    let gain := NativeCopiedRows.adjust T (bottom M) r.head (d+((E).get r.op.id).weight)-
      NativeCopiedRows.adjust T (bottom M) r.tail d
    0≤gain ∧ test gain
      (afterClock r.tail) (afterClock r.head)=true := by
  let w := (((E).get r.op.id).weight : ℝ)
  let x := radius G r.tail.site
  let y := radius G r.head.site
  let a := envelope q p r.tail.site
  let b := envelope q p r.head.site
  let long := NativeBodyMemory.longEdge G r.op
  let final := advance past new long
  let gain := passive ((d:ℝ)+w) y b final.bottom-passive d x a past.bottom
  rw [NativeMemoryPriceBounds.cached q p r.head _ vy _ used,NativeMemoryPriceBounds.cached q p r.tail _ vx _ old,
    NNReal.coe_add]
  change 0≤gain ∧ test gain _ _=true
  have ep : 0≤η := by linarith
  have wp : 0≤w := NNReal.coe_nonneg _
  have xn : 0≤x := NNReal.coe_nonneg _
  have yn : 0≤y := NNReal.coe_nonneg _
  have avail := NativeMemoryShort.receipt q p D r.tail past old
  obtain ⟨xc,hc,rad,inside,_,_,_⟩ := NativeMemoryOrder.endpoints G (NativeMemoryRegistration.soft q p) ox oy avail
  have ident : new=xc.1.band := by simpa [native,hc] using fresh.symm
  have nativeFit : new.bottom≤y := by rw [ident]; exact inside.2.1.trans_eq rad
  have natOrOld : final.bottom=past.bottom ∨ final.bottom≤y := by
    rcases MemoryBands.advance_shape past new long with h|⟨h,_,_⟩
    · exact .inr ((congrArg Band.bottom h).le.trans nativeFit)
    · exact .inl (congrArg Band.bottom h)
  have env := NativeMemoryPriceBounds.envelope_pair q p r.tail.site r.head.site j ox oy
  obtain ⟨lip,back⟩ := NativeMemoryPriceBounds.directed q p r.op
  have reg : 13*(w+x-y)/16≤gain ∧ (y≤x → w≤gain) :=
    NativeMemoryPriceBounds.regular env lip back natOrOld
  have nn : 0≤gain := by
    have h : y≤x+w := lip
    linarith only [reg.1,h]
  refine ⟨nn,?_⟩
  let cap := max (δ*(w+x+y)) (max (2*η*x) (2*η*y))
  have capNN : 0≤cap := (mul_nonneg dp ((add_nonneg (add_nonneg wp xn) yn))).trans (le_max_left ..)
  have testCap : test cap (afterClock r.tail) (afterClock r.head)=true := by
    have h := NativeAssignedMountedMotion.edge q p D δ seed inRoot dp guard η ep r stored
    rwa [NativeMemoryShort.work q p D r δ j ox oy] at h
  have capBound := NativeMemoryPriceBounds.base_cap xn yn wp dc ec
  by_cases large : 4*max x y<w
  · exact NativeMemoryShort.monotone capNN (capBound.trans ((NativeMemoryPriceBounds.long_cap xn yn large).trans reg.1)) _ _ testCap
  have short : w≤4*max x y := le_of_not_gt large
  have bit : long=false := decide_eq_false large
  by_cases noDrop : new.index<past.index → new.index+1≥past.index ∧ past.segment=new.segment
  · have selected : read M r.head=some (some (advance past new false)) := by
      change read M r.head=some (some (advance past new long)) at used
      rwa [bit] at used
    have scope := NativeAssignedMountedShort.pass q p D δ seed inRoot dp guard η gap r stored
      false (modes _ vx).1 (modes _ vy).1 (modes _ vx).2 (modes _ vy).2 j ox oy short past new fresh old selected noDrop
    rcases scope with ⟨root,group⟩ | prior
    · obtain ⟨id,onA,onB,_,_⟩ := (NativeCopiedRows.register_exact ..).mp stored
      have roles := NativeRoles.operations_roles T p.guard (List.fst_mem_of_mem_zipIdx id)
      have xm := (NativeMemoryJobs.roster_exact q p D r.tail).mpr ⟨roles.1,onA⟩
      have ym := (NativeMemoryJobs.roster_exact q p D r.head).mpr ⟨roles.2.1,onB⟩
      by_cases rise : x<y
      · exact NativeMemoryShort.monotone le_rfl nn _ _ (NativeAssignedMountedRear.increasing q p D δ seed inRoot dp guard η r.tail r.head
          xm ym j ox oy (modes _ vx).1 (modes _ vy).1 root group vx vy rise)
      · have h := NativeAssignedMountedRear.bounded q p D δ seed inRoot dp guard η r.tail r.head xm ym j j
          (by simpa only [NativeRoles.table_read] using ox) (by simpa only [NativeRoles.table_read] using oy)
          (modes _ vx).1 (modes _ vy).1 root group vx
        rw [vy] at h
        apply NativeMemoryShort.monotone (NativeMemoryRegistration.micro_positive q).le _ _ _ h
        have small : micro q<w/16 := NativeMemoryRegistration.micro_below q r.op.id
        linarith only [small,wp,reg.2 (le_of_not_gt rise)]
    · exact NativeMemoryShort.monotone le_rfl nn _ _ prior
  · push Not at noDrop
    obtain ⟨down,skips⟩ := noDrop
    have dropped := NativeMemoryOrder.short_downward G (NativeMemoryRegistration.soft q p) ox oy avail fresh down
      (by by_cases h : new.index+1<past.index; exact .inl h; exact .inr (Ne.symm (skips (by omega))))
    have ended : final=new := by change advance past new long=new; rw [bit]; exact dropped.1
    have key : past.bottom/16≤gain := PhysicalPrices.passive_reset env lip back
      ((congrArg Band.bottom ended).le.trans nativeFit) dropped.2
    have wnd := NativeMemoryOrder.available_window G (NativeMemoryRegistration.soft q p) r.tail.site avail
    exact NativeMemoryShort.monotone capNN (capBound.trans ((NativeMemoryPriceBounds.short_cap wnd.1 wnd.2.2 dropped.2 short).trans key)) _ _ testCap

end UndirectedSSSP.NativeAssignedMountedPassivePrice
