import NativeActivePropagation
import PhysicalPrices

/-! Numerical slack for the original tight exterior rows. The same
calculation pays the native entry, whether its raw writer is hard or
belongs to another body. -/

noncomputable section

namespace UndirectedSSSP.NativeExteriorPrices

open PhysicalPrices (passive)

section Arithmetic

variable {d a b w beta grant γ key gap : ℝ}

theorem hard_sum (deadline : key≤d) (cost : gap≤w-b) :
    key+gap≤d+w-b := by linarith

theorem early_sum (budget : 0≤beta)
    (deadline : key≤d+a-8*beta) (cost : gap≤w-a-b+beta) :
    key+gap≤d+w-b := by linarith

theorem low_sum (deadline : key≤d+a/32) (cost : gap≤w-a-b+a/2) (radius : 0≤a) :
    key+gap≤d+w-b := by linarith

theorem strong (radiusSum : 4*(a+b)≤w) (radius : 0≤b) (length : 0≤w)
    (deadline : key≤d+2*a) (cost : gap≤w/4) : key+gap≤d+w-b := by linarith

theorem early_descent (near : a≤b+w) (budget : 64*b≤beta)
    (nonnegative : 0≤beta) (deadline : key≤d+a-8*beta) (cost : gap≤beta) :
    key+gap≤d+w-b := by linarith

theorem low_descent (near : a≤b+w) (separated : 4*b≤a) (radius : 0≤a)
    (deadline : key≤d+a/32) (cost : gap≤a/4) : key+gap≤d+w-b := by linarith

theorem ascent (near : b≤a+w) (grantLarge : 64*a≤grant) (nonnegative : 0≤grant)
    (deadline : key≤d+2*a) (cost : gap≤grant/16) :
    key+gap≤d+w-b+grant/8 := by linarith

/-- The timing table first pays the full L/R delay and then the possible
late movement of the actual soft tail. These sufficient inequalities
leave budget slack independently of the edge magnitude. -/
theorem strict_entry (owned : 0<grant) (envelope : grant≤γ) (native : b≤a)
    (deadline : key+gap≤d-a+grant/8) : key+gap<passive d a γ b :=
  PhysicalPrices.external_entry owned envelope native deadline

theorem strict_entry_zero (owned : 0<grant) (envelope : grant≤γ) (native : b≤a)
    (deadline : key+gap≤d-a) : key+gap<passive d a γ b :=
  strict_entry owned envelope native (deadline.trans (by linarith))

end Arithmetic

open scoped NNReal
open NativeSelectedPaths (Context graph entry initial)
open NativeExteriorWriters (Writer Eligible input cache)
open NativeRoles (Address)
open OriginalOutput (Incident IsDistance)

variable {n m k : Nat} {s : Fin n} {es : OriginalMarks.Original n m}
variable {p : OriginalMarks.Prepared es s k} {g : HardeningPipeline.Geometry es p}

/-- A paid numeric deadline is converted to the actual adjusted
native I key in the sender's physical job. -/
theorem same_root_entry (C : Context g) {x y : Fin n} {d : ℝ≥0} (writer : Writer C x d)
    (price : ℝ≥0) (home : C.placed.root ⟨x,writer.clock⟩ = C.placed.root (entry y))
    (different : let loc := writer.seen.rootRun.job.location
      writer.seen.sample.reading.address ≠ loc.address (loc.ports.ticket (entry y)))
    (bottom : Address n → ℝ)
    (ports : writer.seen.rootRun.job.location.ports =
      NativeRoles.ports g C.placed writer.seen.rootRun.job.id bottom)
    (native : bottom (entry y)≤((cache g).get y).radius)
    (positive : 0<((cache g).get y).budget)
    (room : (((cache g).get y).budget : ℝ)≤((cache g).get y).envelope.a.eval)
    (margin : let loc := writer.seen.rootRun.job.location
      writer.seen.sample.reading.event.key +
        ProxyCalendar.ObservedForest.barrier writer.seen.sample.reading.address (loc.address (loc.ports.ticket (entry y))) ≤
          (price : ℝ)-((cache g).get y).radius+(((cache g).get y).budget : ℝ)/8) :
    NativeEntryRelease.EntryPlacement C writer.seen y price := by
  refine .sameRoot home different ?_
  have slot : writer.seen.rootRun.job.location.ports.adjust (entry y) price =
      passive (price : ℝ) ((cache g).get y).radius ((cache g).get y).envelope.a.eval (bottom (entry y)) := by
    rw [ports]
    rfl
  dsimp only
  rw [slot]
  exact (strict_entry (show (0:ℝ)<((cache g).get y).budget from positive) room native margin).le

end UndirectedSSSP.NativeExteriorPrices
