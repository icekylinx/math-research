import NativeRegularFiberExecution
import NativeLaneIdentity

/-! The regular first placement accepts any complete physical leaf
order. Timing and address decoding use the retained old anchors; the
chosen order controls only the real front and rear group traversals. -/

noncomputable section
set_option maxHeartbeats 1800000
namespace UndirectedSSSP.NativeRegularOrderedFrames
open scoped NNReal
open NativeCappedForest (ClockTree)
open NativeRegularExtremes (Frame Side side)
open NativeExtremeGroups (build position)
open NativeMarkedFiberJobs (Anchors slots live location table)
open NativeOldRegistration (base test)
open NativeRegularFiberExecution (plan config)
open NativeRoles (Table Address)
open NativeCopiedRows (Copy)
open OrderedCuts (Location original)
open MarkTree (Site)

structure Order (trees : Nat→ClockTree) where
  rows : (i : Nat)→List (Site (trees i))
  complete : ∀i,(rows i).Perm (NativeOldFibers.leaves (trees i))

variable {trees : Nat→ClockTree} {n b count : Nat} (order : Order trees)

theorem Order.present (i : Nat) (u : Site (trees i)) : u∈order.rows i :=
  (order.complete i).mem_iff.mpr (NativeOldFibers.leaves_mem u)

def frames (data : Table n b) (ε : ℝ) (A : Anchors n trees) (i : Nat) :=
  build (trees i) (config data ε A i) (order.rows i)

abbrev after (data : Table n b) (ε : ℝ) (A : Anchors n trees) := NativeExtremeAnchors.trees' (frames order data ε A)

def moved (data : Table n b) (ε : ℝ) (A : Anchors n trees) (x : Location trees) : Location (after order data ε A) :=
  ⟨x.tree,position (config data ε A x.tree) (order.rows x.tree) x.site⟩

theorem old_keys (data : Table n b) (ε : ℝ) (A : Anchors n trees) (x y : Location trees)
    (same : original (moved order data ε A x)=original (moved order data ε A y)) : original x=original y := by
  obtain ⟨i,x⟩ := x
  obtain ⟨j,y⟩ := y
  obtain ⟨roots,ports⟩ := Prod.mk.inj same
  change i=j at roots
  subst j
  have found := NativeExtremeGroups.position_unique (trees i) (config data ε A i) (order.rows i)
    (order.present i x) (order.present i y) (NativeFiberJobs.rank_injective _ ports)
  rw [found]

variable (data : Table n b) (ε : ℝ) (A : Anchors n trees) (count : Nat) (fallback : Location trees)

abbrev clock (a : Copy n (slots count A)) := moved order data ε A (location count A fallback a)

theorem named (a : Copy n (slots count A)) (active : live count A a=true) :
    let loc := location count A fallback a
    config data ε A loc.tree loc.site=plan data ε a.role := by
  intro loc
  have tag := (NativeMarkedFiberJobs.actual_mark A count fallback a active).2
  change (A loc.tree loc.site).map base=some (base a.role) at tag
  have same (a : Address n) : plan data ε (base a)=plan data ε a := by
    obtain ⟨v,r⟩ := a
    cases r <;> rfl
  cases read : A loc.tree loc.site with
  | none => simp [read] at tag
  | some x =>
    have eq : base x=base a.role := by simpa only [read,Option.map_some,Option.some.injEq] using tag
    simpa [config,read] using (same x).symm.trans ((congrArg (plan data ε) eq).trans (same a.role))

def moveAs (f : ∀i,Frame (trees i)) (dir : Side) (amount : ℝ) (x : Location trees) :
    Location (NativeExtremeAnchors.trees' f) := ⟨x.tree,(f x.tree).place dir amount x.site⟩

theorem place (a : Copy n (slots count A)) (active : live count A a=true) :
    clock order data ε A count fallback a=
      moveAs (frames order data ε A) (side a.role.role) (ε*((data.get a.site).radius:ℝ))
        (location count A fallback a) := by
  let x := location count A fallback a
  have assigned := named data ε A count fallback a active
  change config data ε A x.tree x.site=plan data ε a.role at assigned
  change (⟨x.tree,(frames order data ε A x.tree).place (config data ε A x.tree x.site).side
    (config data ε A x.tree x.site).allowance x.site⟩ : Location (after order data ε A))=_
  rw [assigned]
  rfl

theorem transfer (f : ∀i,Frame (trees i)) (old work : ℝ) (tail head : Side) (a b : ℝ)
    (x y : Location trees) (accepted : test old x y=true)
    (paid : ∀i,∀u v : Site (trees i),OrderedCuts.permits old u v →
      OrderedCuts.permits work ((f i).place tail a u) ((f i).place head b v)) :
    test work (moveAs f tail a x) (moveAs f head b y)=true := by
  obtain ⟨i,x⟩ := x
  obtain ⟨j,y⟩ := y
  by_cases same : i=j
  · subst j
    have local_ : NativeOldRegistration.localTest old x y=true := by simpa [test] using accepted
    have result := (NativeOldRegistration.localTest_exact ..).mpr
      (paid i x y ((NativeOldRegistration.localTest_exact ..).mp local_))
    simpa [moveAs,test] using result
  · have before : i<j := by simpa [test,same] using accepted
    simp [moveAs,test,same,before]

theorem unique (a c : Copy n (2*slots count A))
    (left : live count A (NativeMemoryCopies.drop a)=true) (right : live count A (NativeMemoryCopies.drop c)=true)
    (same : original (clock order data ε A count fallback (NativeMemoryCopies.drop a))=
      original (clock order data ε A count fallback (NativeMemoryCopies.drop c)))
    (bank : NativeLaneAnchors.code a=NativeLaneAnchors.code c) : a=c := by
  have keys := old_keys order data ε A _ _ same
  have locations := NativeMarkedFiberJobs.key_inj trees keys
  apply NativeLaneIdentity.unique data ε A count fallback a c left right _ bank
  exact congrArg (fun x => original (NativeRegularFiberExecution.moved data ε A x)) locations

theorem original_distinct {N M : Nat} {s : Fin N} {es : ExecutableFrontend.InputEdges N M NNReal}
    {mask : ExecutableFrontend.SourceMask es s} (q : mask.Quotient) (p : NativeGroupedSolve.Parameters)
    {trees : Nat → ClockTree} (order : Order trees) (A : Anchors q.addresses.size trees) (count : Nat) (fallback : Location trees) (ε : ℝ)
    (row : NativeCopiedRows.Registered (HardeningPipeline.edges q.numerical) (slots count A))
    (onA : live count A row.tail=true) (onB : live count A row.head=true) :
    let data := NativeRoles.table (NativeGroupedSolve.geometry q p)
    original (clock order data ε A count fallback row.tail)≠original (clock order data ε A count fallback row.head) := by
  intro data same
  have eq := NativeLaneIdentity.one_site A count fallback row.tail row.head onA onB (old_keys order data ε A _ _ same)
  have distinct := NativeRoundRegistration.quotient_nonloop q row.op.id
  obtain ⟨edge,read,_,incidence⟩ := row.op.original
  have edgeId := Option.some.inj read
  rw [edgeId] at distinct
  change row.op.tail.site=row.op.head.site at eq
  rcases incidence with ⟨l,r⟩ | ⟨l,r⟩
  · exact distinct (l.trans (eq.trans r.symm))
  · exact distinct (l.trans (eq.symm.trans r.symm))

end UndirectedSSSP.NativeRegularOrderedFrames
