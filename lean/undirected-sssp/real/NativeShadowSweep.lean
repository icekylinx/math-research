import NativeShadowGeometry
import BusinessIndex

/-! Stable direct-address adjacency for both outer gate sweeps. Each
planning occurrence is inspected once per index construction and deposited
once. The sweeps consume only their stored directed outgoing incidences. -/
noncomputable section
namespace UndirectedSSSP.NativeShadowSweep
open scoped BigOperators
open ShadowCompiler (Input Row)
variable {n b : Nat} {C D : Type*} [LinearOrder D] (p : Input n b C D)

def key (rev : Bool) (e : Row (Fin n) D) : Option (Fin b) :=
  if !e.reset && decide (ShadowCompiler.src p rev e<ShadowCompiler.dest p rev e)
    then some (ShadowCompiler.src p rev e) else none

def adjacency (rev : Bool) : Vector (List (Fin b)) b :=
  (BusinessIndex.bucketed (key p rev) p.rows).map (fun es => es.map (ShadowCompiler.dest p rev))

omit [LinearOrder D] in
theorem adjacency_at (rev : Bool) (x : Fin b) : (adjacency p rev).get x=ShadowCompiler.rows p rev x := by
  rw [show (adjacency p rev).get x=((BusinessIndex.bucketed (key p rev) p.rows).get x).map (ShadowCompiler.dest p rev)
    from Vector.getElem_map _ x.isLt,BusinessIndex.bucketed_at]
  unfold ShadowCompiler.rows
  congr 1
  apply List.filter_congr
  intro e _
  apply Bool.eq_iff_iff.mpr
  simp only [key,decide_eq_true_eq,Bool.and_eq_true,Bool.not_eq_true']
  split <;> simp_all
  all_goals aesop

def values (rev : Bool) : Vector D b :=
  let rows := adjacency p rev
  let seed := if rev then p.back else p.front
  GateSweep.forward rows.get (ShadowCompiler.deposit p rev seed p.rows)

theorem values_exact (rev : Bool) : values p rev=ShadowCompiler.values p rev := by
  have same : (adjacency p rev).get=ShadowCompiler.rows p rev := funext (adjacency_at p rev)
  exact congrArg (fun rows => GateSweep.forward rows (ShadowCompiler.deposit p rev (if rev then p.back else p.front) p.rows)) same

private theorem bucket_count {A : Type*} (key : A → Option (Fin b)) (items : List A) :
    ∑ x : Fin b, ((BusinessIndex.bucketed key items).get x).length ≤ items.length := by
  simp_rw [BusinessIndex.bucketed_at]
  induction items with
  | nil => simp
  | cons e es ih =>
    have each (x : Fin b) : ((e::es).filter (fun a => decide (key a=some x))).length =
        (if key e=some x then 1 else 0)+(es.filter (fun a => decide (key a=some x))).length := by
      by_cases hit : key e=some x <;> simp [hit,Nat.add_comm]
    simp only [each,Finset.sum_add_distrib,List.length_cons]
    cases eq : key e with
    | none => simpa [eq] using ih.trans (Nat.le_succ _)
    | some j => simpa [eq,Option.some.injEq,Nat.add_comm] using Nat.add_le_add_left ih 1

def comparisons (rev : Bool) : Nat :=
  (p.rows.filter (fun e => e.reset)).length+
    GateSweep.comparisons (adjacency p rev).get (List.finRange b)

omit [LinearOrder D] in
theorem scatter_bound (rev : Bool) :
    GateSweep.comparisons (adjacency p rev).get (List.finRange b)≤p.rows.length := by
  rw [GateSweep.exact_comparisons,←List.sum_toFinset _ (List.nodup_finRange b),List.toFinset_finRange]
  have eq (x : Fin b) : ((adjacency p rev).get x).length=((BusinessIndex.bucketed (key p rev) p.rows).get x).length := by
    rw [show (adjacency p rev).get x=_ from Vector.getElem_map _ x.isLt,List.length_map]
    rfl
  simp_rw [eq]
  exact bucket_count _ _

omit [LinearOrder D] in
theorem real_comparisons : comparisons p false+comparisons p true≤4*p.rows.length := by
  have r := List.length_filter_le (fun e : Row (Fin n) D => e.reset) p.rows
  have f := scatter_bound p false
  have b := scatter_bound p true
  unfold comparisons
  omega

/-- Materialize the constant-time position lookup before row bucketing. -/
def freeze : Input n b C D :=
  let positions := Vector.ofFn p.position
  { p with position := positions.get }

omit [LinearOrder D] in
theorem freeze_exact : freeze p=p := by
  have same : (Vector.ofFn p.position).get=p.position := funext (fun x => Vector.getElem_ofFn x.isLt)
  dsimp only [freeze]
  rw [same]

def execute : Vector D b × Vector D b :=
  let cached := freeze p
  (values cached false,values cached true)

theorem execute_exact : execute p=(ShadowCompiler.values p false,ShadowCompiler.values p true) := by
  rw [execute,freeze_exact,values_exact,values_exact]

/-- Row inspections for the two bucket builds and two seed deposits.
The two ordered traversals read exactly the listed stored incidences. -/
def rowVisits : Nat := n+4*p.rows.length+2*b+
    GateSweep.comparisons (adjacency p false).get (List.finRange b)+
    GateSweep.comparisons (adjacency p true).get (List.finRange b)

omit [LinearOrder D] in
theorem row_visits : rowVisits p≤6*p.rows.length+2*b+n := by
  have f := scatter_bound p false
  have r := scatter_bound p true
  unfold rowVisits
  omega

end UndirectedSSSP.NativeShadowSweep
