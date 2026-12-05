import NativeOrdinaryCalendarCells
import NativeOrdinaryFreshCell

/-! A tight exterior edge has its source's actual due ticket strictly before the destination's actual ticket in the emitted stream. -/
noncomputable section
namespace UndirectedSSSP.NativeOrdinaryOrderedTickets
open scoped NNReal
open NativeSmallBranchInput (Input)
open NativeOrdinaryDistributedAgenda (entry registered offsets)
open NativeBranchPieceCalendars (rows sites)
open NativeBranchDispatch (distance)
local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock
set_option quotPrecheck false
set_option maxHeartbeats 1100000
variable {n m h : Nat} (P : Input n m h)
local notation "G" => NativeBranchCalendarGeometry.ofInput P
local notation "A" => Fin (NativeBranchAgenda.rows G).length
local notation "I" => Fin (rows P).length
local notation "rank_" => (NativeBranchSchedule.schedule G).2.owner.get
local notation "stream" => NativeOrdinaryTicketDispatch.stream P
local notation "queue" => NativeOrdinaryAgendaTickets.queue P
local notation "win" => (NativeBranchWindows.windows G).get
local notation "frame" => fun k : I => NativeOrdinaryExteriorHistory.frame P (entry P k) (registered P k)
local notation "j" => fun (a : A) (k : I) => a.val-(offsets P).get k

theorem descending : (stream).Pairwise (fun x y => rank_ y.1≤rank_ x.1) := by
  let expand := fun a : A => ((queue).get a).map (fun k => (a,k))
  have read (a : A) (q : A×Nat) (mem : q∈expand a) : q.1=a := by
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp mem
    rfl
  have only_ (a : A) (ks : List Nat) : (ks.map (fun t => (a,t))).Pairwise (fun x y => rank_ y.1≤rank_ x.1) := by
    induction ks with
    | nil => exact List.Pairwise.nil
    | cons t ks ih =>
      apply List.pairwise_cons.mpr
      refine ⟨?_,ih⟩
      intro y hy
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hy
      exact le_rfl
  have all (xs : List A) (ordered : xs.Pairwise (fun x y => rank_ y≤rank_ x)) :
      (xs.flatMap expand).Pairwise (fun x y => rank_ y.1≤rank_ x.1) := by
    induction xs with
    | nil => exact List.Pairwise.nil
    | cons a xs ih =>
      obtain ⟨first,rest⟩ := List.pairwise_cons.mp ordered
      apply List.pairwise_append.mpr
      refine ⟨?_,ih rest,?_⟩
      · exact only_ a _
      · intro x hx y hy
        obtain ⟨p,hp,found⟩ := List.mem_flatMap.mp hy
        rw [read _ _ hx,read _ _ found]
        exact first p hp
  exact all _ (NativeBranchEvaluation.descending P)

private theorem split {T D : Type} [LinearOrder D] (rank : T→D) (xs ys : List T) (x y : T) (xs' ys' : List T)
    (same : xs++x::xs'=ys++y::ys') (sorted : (xs++x::xs').Pairwise (fun a b => rank b≤rank a))
    (prior : rank y<rank x) : ∃mid,ys=xs++x::mid := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil =>
      have eq : x=y := (List.cons.inj same).1
      exact False.elim (lt_irrefl _ (eq ▸ prior))
    | cons z zs =>
      have eq : x=z := (List.cons.inj same).1
      exact ⟨zs,by simp [eq]⟩
  | cons a as ih =>
    cases ys with
    | nil =>
      have eq : a=y := (List.cons.inj same).1
      have blocked := (List.pairwise_cons.mp sorted).1 x (List.mem_append_right as List.mem_cons_self)
      rw [eq] at blocked
      exact False.elim (prior.not_ge blocked)
    | cons b bs =>
      obtain ⟨eq,remain⟩ := List.cons.inj same
      obtain ⟨mid,where_⟩ := ih bs remain (List.pairwise_cons.mp sorted).2
      exact ⟨mid,by rw [←eq,where_];rfl⟩

theorem before (xs ys : List (A×Nat)) (a b : A) (i k : I) (xs' ys' : List (A×Nat))
    (first : xs++(a,i.val)::xs'=stream) (last : ys++(b,k.val)::ys'=stream) (ranked : rank_ b<rank_ a) :
    ∃mid,ys=xs++(a,i.val)::mid :=
  split (fun z : A×Nat => rank_ z.1) xs ys _ _ xs' ys' (first.trans last.symm) (first.symm ▸ descending P) ranked

theorem tight (xs ys : List (A×Nat)) (a b : A) (i k : I) (xs' ys' : List (A×Nat))
    (first : xs++(a,i.val)::xs'=stream) (last : ys++(b,k.val)::ys'=stream)
    (x y : Fin n) (id : Fin m) (edge : LocalArms.Uses P.edges x id y)
    (inX : x∈sites P (entry P i)) (inY : y∈sites P (entry P k))
    (early : (frame i (j a i)).slice.Contains (distance P x:ℝ))
    (late : (frame k (j b k)).slice.Contains (distance P y:ℝ))
    (paid : (win x).low+(win y).low≤32*(P.edges.get id).weight)
    (route : distance P x+(P.edges.get id).weight≤distance P y) :
    ∃mid,ys=xs++(a,i.val)::mid := by
  have sender := NativeOrdinaryCalendarCells.cell P i xs xs' a first x inX early
  have receiver := NativeOrdinaryCalendarCells.cell P k ys ys' b last y inY late
  obtain ⟨_,positive⟩ := NativeBranchPieceCalendars.matched P (registered P k) inY
  have upper := (NativeSmallBranchMetrics.brackets P (NativeBranchDispatch.exact P y)).2
  exact before P xs ys a b i k xs' ys' first last (NativeBranchServiceOrder.cell_prior G edge sender receiver upper route paid positive)

/-- The actual deferred-row flag supplies the scheduling margin even when
both ends of a heavy dart belong to the same light-edge component. -/
theorem deferred (xs ys : List (A×Nat)) (a b : A) (i k : I) (xs' ys' : List (A×Nat))
    (first : xs++(a,i.val)::xs'=stream) (last : ys++(b,k.val)::ys'=stream)
    (x y : Fin n) (id : Fin m) (edge : LocalArms.Uses P.edges x id y)
    (exterior : (NativeBranchDispatch.flags P).get id=false)
    (inX : x∈sites P (entry P i)) (inY : y∈sites P (entry P k))
    (early : (frame i (j a i)).slice.Contains (distance P x:ℝ))
    (late : (frame k (j b k)).slice.Contains (distance P y:ℝ))
    (route : distance P x+(P.edges.get id).weight≤distance P y) :
    ∃mid,ys=xs++(a,i.val)::mid := by
  have heavy : max (win x).low (win y).low≤16*(P.edges.get id).weight := by
    apply le_of_not_gt
    intro lt
    have on := (NativeBranchDispatch.internal P edge).mpr lt
    rw [exterior] at on
    contradiction
  apply tight P xs ys a b i k xs' ys' first last x y id edge inX inY early late _ route
  calc (win x).low+(win y).low ≤ 16*(P.edges.get id).weight+16*(P.edges.get id).weight :=
        add_le_add ((le_max_left _ _).trans heavy) ((le_max_right _ _).trans heavy)
       _ = _ := by ring

end UndirectedSSSP.NativeOrdinaryOrderedTickets
