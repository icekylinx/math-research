import NativeLaneAnchors
import NativeRoundRegistration

/-! The original role, old copy and memory lane can each be recovered
from an occupied physical bank. The two names of a J base and the two
terminal clones retain their own distinct IDs, including at a leaf
that originally supplied several semantic roles. -/

noncomputable section
set_option maxHeartbeats 1300000
namespace UndirectedSSSP.NativeLaneIdentity
open NativeCappedForest (ClockTree)
open NativeCopiedRows (Copy)
open NativeRoles (Role Address Table)
open NativeMarkedFiberJobs (Anchors slots live location size marks)
open NativeMemoryCopies (drop old lane pack_parts)
open NativeRegularFiberExecution (moved clock config)
open NativeLaneAnchors (code)
open NativeOldFibers (fiber leaves)
open OrderedCuts (original Location)
open MarkTree (Site)
variable {n b c count : Nat} {trees : Nat → ClockTree}

private theorem role_slot : Function.Injective Role.slot := by
  intro a b h
  cases a <;> cases b <;> first | rfl | exact False.elim ((by decide : ¬ _=_) h)

theorem decode (a b : Copy n (2*c)) (same : code a=code b) :
    a.role.role=b.role.role ∧ lane a.slot=lane b.slot := by
  have eq := congrArg Fin.val same
  change 2*a.role.role.slot.val+(lane a.slot).val=2*b.role.role.slot.val+(lane b.slot).val at eq
  have leftLane := (lane a.slot).isLt
  have rightLane := (lane b.slot).isLt
  exact ⟨role_slot (Fin.ext (by omega)),Fin.ext (by omega)⟩

theorem old_keys (data : Table n b) (ε : ℝ) (A : Anchors n trees) (x y : Location trees)
    (same : original (moved data ε A x)=original (moved data ε A y)) : original x=original y := by
  obtain ⟨i,x⟩ := x
  obtain ⟨j,y⟩ := y
  obtain ⟨roots,ports⟩ := Prod.mk.inj same
  change i=j at roots
  subst j
  have atSite := NativeFiberJobs.rank_injective _ ports
  have old := NativeExtremeGroups.position_unique (trees i) (config data ε A i) (leaves (trees i))
    (NativeOldFibers.leaves_mem x) (NativeOldFibers.leaves_mem y) atSite
  rw [old]

private theorem base_site (a : Address n) : (NativeOldRegistration.base a).site=a.site := rfl

theorem one_site (A : Anchors n trees) (count : Nat) (fallback : Location trees)
    (x y : Copy n (slots count A)) (onX : live count A x=true) (onY : live count A y=true)
    (same : original (location count A fallback x)=original (location count A fallback y)) : x.site=y.site := by
  have tagX := (NativeMarkedFiberJobs.actual_mark A count fallback x onX).2
  have tagY := (NativeMarkedFiberJobs.actual_mark A count fallback y onY).2
  rw [NativeMarkedFiberJobs.key_inj trees same] at tagX
  have sameBase := Option.some.inj (tagX.symm.trans tagY)
  exact (base_site x.role).symm.trans ((congrArg Address.site sameBase).trans (base_site y.role))

private theorem one_slot (A : Anchors n trees) (count : Nat) (fallback : Location trees)
    (a : Address n) (i j : Fin (slots count A)) (onI : live count A ⟨a,i⟩=true) (onJ : live count A ⟨a,j⟩=true)
    (same : original (location count A fallback ⟨a,i⟩)=original (location count A fallback ⟨a,j⟩)) : i=j := by
  have hi : i.val<size count A a := of_decide_eq_true onI
  have hj : j.val<size count A a := of_decide_eq_true onJ
  rw [NativeMarkedFiberJobs.live_read A count fallback _ onI,NativeMarkedFiberJobs.live_read A count fallback _ onJ] at same
  let xs := fiber count (marks A) (NativeOldRegistration.base a)
  have separated (x y : Nat) (prior : x<y) (hx : x<xs.size) (hy : y<xs.size) :
      original xs[x]≠original xs[y] :=
    (NativeMarkedFiberJobs.leaf_keys A count (NativeOldRegistration.base a)).rel_getElem_of_lt
      (by simpa using hx) (by simpa using hy) prior
  apply Fin.ext
  rcases lt_trichotomy i.val j.val with earlier | middle | later
  · exact False.elim (separated _ _ earlier hi hj same)
  · exact middle
  · exact False.elim (separated _ _ later hj hi same.symm)

theorem unique (data : Table n b) (ε : ℝ) (A : Anchors n trees) (count : Nat) (fallback : Location trees)
    (a b : Copy n (2*slots count A)) (onA : live count A (drop a)=true) (onB : live count A (drop b)=true)
    (same : original (clock data ε A count fallback (drop a))=
      original (clock data ε A count fallback (drop b))) (bank : code a=code b) : a=b := by
  have orig := old_keys data ε A _ _ same
  have vertex := one_site A count fallback (drop a) (drop b) onA onB orig
  obtain ⟨role,laneId⟩ := decode a b bank
  obtain ⟨⟨v,r⟩,i⟩ := a
  obtain ⟨⟨u,s⟩,j⟩ := b
  change v=u at vertex
  change r=s at role
  subst u s
  have equal := one_slot A count fallback ⟨v,r⟩ (old i) (old j) onA onB orig
  have together : i=j := (pack_parts i).symm.trans ((congrArg₂ NativeMemoryCopies.pack equal laneId).trans (pack_parts j))
  rw [together]

theorem original_distinct {N M : Nat} {s : Fin N} {es : ExecutableFrontend.InputEdges N M NNReal}
    {mask : ExecutableFrontend.SourceMask es s} (q : mask.Quotient) (p : NativeGroupedSolve.Parameters)
    {trees : Nat → ClockTree} (A : Anchors q.addresses.size trees) (count : Nat) (fallback : Location trees) (ε : ℝ)
    (row : NativeCopiedRows.Registered (HardeningPipeline.edges q.numerical) (slots count A))
    (onA : live count A row.tail=true) (onB : live count A row.head=true) :
    let data := NativeRoles.table (NativeGroupedSolve.geometry q p)
    original (clock data ε A count fallback row.tail)≠original (clock data ε A count fallback row.head) := by
  intro data same
  have eq := one_site A count fallback row.tail row.head onA onB (old_keys data ε A _ _ same)
  have distinct := NativeRoundRegistration.quotient_nonloop q row.op.id
  obtain ⟨edge,read,_,incidence⟩ := row.op.original
  have edgeId := Option.some.inj read
  rw [edgeId] at distinct
  change row.op.tail.site=row.op.head.site at eq
  rcases incidence with ⟨l,r⟩ | ⟨l,r⟩
  · exact distinct (l.trans (eq.trans r.symm))
  · exact distinct (l.trans (eq.symm.trans r.symm))

end UndirectedSSSP.NativeLaneIdentity
