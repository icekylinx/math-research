import NativeScopedPlacements
import NativeBodyExtremes

/-! Distinct logical roles and their two memory lanes at one old base
have individual physical IDs. The sixteen-slot patch affects only
comparisons within that one base. Original distinct-base barriers and
the precomputed body/root container choices keep their original units. -/

noncomputable section
set_option maxHeartbeats 1500000
namespace UndirectedSSSP.NativeLaneAnchors
open NativeCappedForest (ClockTree)
open NativeFiberRefinement (packet port port_rank)
open NativePhysicalExtremes (Position)
open NativeScopedPlacements (anchor)
open MarkTree (Site)
open OrderedCuts (rank Hierarchy Below)
open CompleteNativeGrid (PositiveWidths)
open AffordablePlacement (Container joiningUnit span)
open ProxyCalendar.ObservedForest (barrier)

def tree (ν : ℝ) : ClockTree → ClockTree
  | .vertex _ => packet ν 4
  | .join l w r => .join (tree (min ν w) l) w (tree (min ν w) r)

def point (ν : ℝ) : {t : ClockTree} → Site t → Fin 16 → Site (tree ν t)
  | _, .vertex _, k => port ν 4 k
  | .join _ w _, .left x, k => .left (point (min ν w) x k)
  | .join _ w _, .right x, k => .right (point (min ν w) x k)

def code {n c : Nat} (a : NativeCopiedRows.Copy n (2*c)) : Fin 16 :=
  ⟨2*a.role.role.slot.val+(NativeMemoryCopies.lane a.slot).val,by
    have := a.role.role.slot.isLt
    have := (NativeMemoryCopies.lane a.slot).isLt
    omega⟩

theorem leaves (ν : ℝ) (t : ClockTree) : rank.lpack (tree ν t)=16*rank.lpack t := by
  induction t generalizing ν with
  | vertex m => rfl
  | join l w r il ir =>
    change rank.lpack (tree (min ν w) l)+rank.lpack (tree (min ν w) r) = 16*(rank.lpack l+rank.lpack r)
    rw [il,ir,Nat.mul_add]

theorem rank_point {t : ClockTree} (ν : ℝ) (x : Site t) (k : Fin 16) : rank (point ν x k)=16*rank x+k.val := by
  induction x generalizing ν with
  | vertex m =>
    calc
      rank (point ν (.vertex m) k) = k.val := port_rank ν 4 k
      _ = 16*rank (.vertex (W := ℝ) m)+k.val := by simp [rank]
  | left x ih => exact ih _
  | @right l r w x ih =>
    change rank.lpack (tree (min ν w) l)+rank (point (min ν w) x k)=16*(rank.lpack l+rank x)+k.val
    rw [leaves,ih,Nat.mul_add,Nat.add_assoc]

theorem inverse {t : ClockTree} (ν : ℝ) (x y : Site t) (i j : Fin 16) (same : point ν x i=point ν y j) :
    x=y ∧ i=j := by
  have equal := congrArg rank same
  rw [rank_point,rank_point] at equal
  have a := i.isLt
  have b := j.isLt
  exact ⟨NativeFiberJobs.rank_injective _ (by omega),Fin.ext (by omega)⟩

private theorem packet_cap {w ν : ℝ} (safe : ν≤w) (d : Nat) : Below w (packet ν d) := by
  induction d with
  | zero => trivial
  | succ d ih => exact ⟨safe,ih,ih⟩

private theorem bounded (t : ClockTree) {ν top : ℝ} (cap : ν≤top) (past : Below top t) : Below top (tree ν t) := by
  induction t generalizing ν with
  | vertex => exact packet_cap cap 4
  | join l w r il ir => exact ⟨past.1,il ((min_le_left ..).trans cap) past.2.1,ir ((min_le_left ..).trans cap) past.2.2⟩

theorem ordered (t : ClockTree) (ν : ℝ) (shape : Hierarchy t) : Hierarchy (tree ν t) := by
  induction t generalizing ν with
  | vertex => exact NativeFiberRefinement.ordered ν 4
  | join l w r il ir => exact ⟨bounded l (min_le_right ..) shape.1,bounded r (min_le_right ..) shape.2.1,
      il _ shape.2.2.1,ir _ shape.2.2.2⟩

theorem positive (t : ClockTree) {ν : ℝ} (good : 0<ν) (widths : PositiveWidths t) : PositiveWidths (tree ν t) := by
  induction t generalizing ν with
  | vertex => exact NativeFiberRefinement.positive good 4
  | join l w r il ir => exact ⟨widths.1,il (lt_min good widths.1) widths.2.1,ir (lt_min good widths.1) widths.2.2⟩

theorem different_test {t : ClockTree} (ν fee : ℝ) (x y : Site t) (distinct : x≠y) (i j : Fin 16) :
    NativeOldRegistration.localTest fee (point ν x i) (point ν y j)=NativeOldRegistration.localTest fee x y := by
  induction t generalizing ν with
  | vertex => cases x; cases y; contradiction
  | join l w r il ir =>
    cases x with
    | left x =>
      cases y with
      | left y => exact il _ x y (fun h => distinct (congrArg Site.left h))
      | right y => rfl
    | right x =>
      cases y with
      | left y => rfl
      | right y => exact ir _ x y (fun h => distinct (congrArg Site.right h))

/-- Apply a placement chosen on the unsplit body tree. In particular a
shared old J base retains its shared ancestor; only its physical bank
and first/last-group rank use the new lane. -/
def lift (ν : ℝ) : {t : ClockTree} → Position t → Fin 16 → Position (tree ν t)
  | _, .original _, k => NativePhysicalExtremes.fixed (port ν 4 k)
  | _, .first x, k => .first (point ν x k)
  | _, .last x, k => .last (point ν x k)
  | .join _ w _, .left p, k => .left (lift (min ν w) p k)
  | .join _ w _, .right p, k => .right (lift (min ν w) p k)

theorem lift_anchor {t : ClockTree} (ν : ℝ) (p : Position t) (k : Fin 16) :
    anchor (lift ν p k)=point ν (anchor p) k := by
  induction p generalizing ν with
  | original => exact NativeScopedPlacements.old_anchor _
  | first | last => rfl
  | left p ih => exact congrArg Site.left (ih _)
  | right p ih => exact congrArg Site.right (ih _)

theorem inherited {t : ClockTree} (ν : ℝ) (p q : Position t) (i j : Fin 16) (distinct : anchor p≠anchor q) :
    joiningUnit (lift ν p i).container (lift ν q j).container=joiningUnit p.container q.container := by
  induction t generalizing ν with
  | vertex m =>
    have unique (z : Site (.vertex (D := ℝ) m)) : z=.vertex m := by cases z; rfl
    exact False.elim (distinct ((unique _).trans (unique _).symm))
  | join l w r il ir =>
    cases p <;> cases q <;> first
      | rfl
      | exact il _ _ _ (fun same => distinct (congrArg Site.left same))
      | exact ir _ _ _ (fun same => distinct (congrArg Site.right same))

private theorem old_middle (ν : ℝ) (m : Bool) (i : Fin 16) :
    0<(lift ν (.original m) i).tick ∧ (lift ν (.original m) i).tick<span (tree ν (.vertex m)) := by
  have coord := (NativePhysicalExtremes.fixed_coords (port ν 4 i)).2
  change 0<(NativePhysicalExtremes.fixed (port ν 4 i)).tick ∧ (NativePhysicalExtremes.fixed (port ν 4 i)).tick < span (packet ν 4)
  rw [coord]
  exact AffordablePlacement.old_between (c := Container.here) (x := port ν 4 i) trivial

theorem prior {t : ClockTree} (ν : ℝ) (p q : Position t) (i j : Fin 16) (before : p.tick<q.tick) :
    (lift ν p i).tick<(lift ν q j).tick := by
  induction t generalizing ν with
  | vertex m =>
    cases p with
    | original _ =>
      cases q with
      | original _ => exact False.elim ((lt_irrefl 1) before)
      | first _ => exact False.elim (Nat.not_lt_zero _ before)
      | last _ => exact (old_middle ν m i).2
    | first x =>
      cases q with
      | original _ => exact (old_middle ν m j).1
      | first _ => exact False.elim ((lt_irrefl 0) before)
      | last _ => exact AffordablePlacement.span_pos _
    | last x => exact False.elim ((not_lt_of_ge q.fits) before)
  | join l w r il ir =>
    cases p with
    | first x =>
      cases q with
      | first _ => exact False.elim ((lt_irrefl 0) before)
      | last _ => exact AffordablePlacement.span_pos _
      | left q => change 0<_+1; omega
      | right q => change 0<_+_+2; omega
    | last x => exact False.elim ((not_lt_of_ge q.fits) before)
    | left p =>
      cases q with
      | first _ => exact False.elim (Nat.not_lt_zero _ before)
      | last _ =>
        have fits := (lift (min ν w) p i).fits
        change _+1<span (tree (min ν w) l)+span (tree (min ν w) r)+3
        omega
      | left q => exact Nat.succ_lt_succ (il _ p q (Nat.lt_of_succ_lt_succ before))
      | right q =>
        have fits := (lift (min ν w) p i).fits
        change _+1<_+span (tree (min ν w) l)+2
        omega
    | right p =>
      cases q with
      | first _ => exact False.elim (Nat.not_lt_zero _ before)
      | last _ =>
        have fits := (lift (min ν w) p i).fits
        change _+span (tree (min ν w) l)+2<span (tree (min ν w) l)+span (tree (min ν w) r)+3
        omega
      | left q =>
        have low := q.fits
        simp only [Position.tick] at before
        omega
      | right q =>
        have h : p.tick<q.tick := by simp only [Position.tick] at before; omega
        have next := ir (min ν w) p q h
        change _+span (tree (min ν w) l)+2<_+span (tree (min ν w) l)+2
        omega

end UndirectedSSSP.NativeLaneAnchors
