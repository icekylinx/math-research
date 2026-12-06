import NativeDiscoveryLocalRoutes
import NativeGapRelease
import NativeFinishTimeline

/-! Register the executed finish timestamps as actual consecutive-child
clock prices. The clock reads two dense scalar entries. Its original
route has exactly that difference, and the entire registered bill
telescopes into the elapsed time of the numerical DFS. -/
noncomputable section
namespace UndirectedSSSP.NativeDiscoveryPackets
open scoped NNReal BigOperators
open NativeDiscoveryRoutes (Mark At Saved)
open NativeClockGaps (Leg Anchors)
open NativeGapRelease (Children)
variable {d k : Nat} {A V J : Type*} {G : OriginalOutput.Graph V ℝ≥0 J} {pts : Anchors A V}

def data (xs : List (Mark d A)) (fits : xs.length=k+1) := NativeFinishTimeline.array xs fits

theorem pair (xs : List (Mark d A)) (fits : xs.length=k+1) (i : Fin k) :
    ((data xs fits).get i.castSucc,(data xs fits).get i.succ)∈xs.zip xs.tail := by
  have bound : i.val<(xs.zip xs.tail).length := by simp [fits]
  have mem := List.getElem_mem (l:=xs.zip xs.tail) bound
  simpa only [data,NativeFinishTimeline.array_get,List.getElem_zip,List.getElem_tail,Fin.val_castSucc,Fin.val_succ] using mem

def packet (xs : List (Mark d A)) (fits : xs.length=k+1) (reserve : Fin d→ℝ≥0)
    (next : ∀x y,(x,y)∈xs.zip xs.tail → ∃e : Leg G pts x.2.1 y.2.1,e.cost=(x.2.2:ℝ)-(y.2.2:ℝ)) : Children G pts k := by
  let records := data xs fits
  let who := records.map (fun x => x.2.1)
  let amounts := records.map (fun x => (reserve x.1:ℝ))
  have names (i : Fin (k+1)) : who.get i=(records.get i).2.1 := Vector.getElem_map _ _
  have values (i : Fin (k+1)) : amounts.get i=(reserve (records.get i).1:ℝ) := Vector.getElem_map _ _
  refine ⟨who,amounts,fun i => (values i).symm ▸ (reserve (records.get i).1).coe_nonneg,fun i => ?_⟩
  exact NativeFinishTimeline.transport (Classical.choose (next _ _ (pair xs fits i))) (names _).symm (names _).symm

theorem quote (xs : List (Mark d A)) (fits : xs.length=k+1) (reserve : Fin d→ℝ≥0)
    (next : ∀x y,(x,y)∈xs.zip xs.tail → ∃e : Leg G pts x.2.1 y.2.1,e.cost=(x.2.2:ℝ)-(y.2.2:ℝ)) (i : Fin k) :
    ((packet xs fits reserve next).between i).cost=((data xs fits).get i.castSucc).2.2-(((data xs fits).get i.succ).2.2:ℝ) := by
  exact (NativeFinishTimeline.transport_cost ..).trans (Classical.choose_spec (next _ _ (pair xs fits i)))

theorem telescope (f : Fin (k+1)→ℝ) : (∑i : Fin k,(f i.castSucc-f i.succ))=f 0-f (Fin.last k) := by
  have convert {n : Nat} (g : Fin n→ℝ) : (∑i,g i)=(List.ofFn g).sum := by
    rw [List.ofFn_eq_map,←List.sum_toFinset _ (List.nodup_finRange _),List.toFinset_finRange]
  rw [convert]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.ofFn_succ,List.sum_cons]
    have tail := ih (fun i => f i.succ)
    change f 0-f (0:Fin (k+1)).succ+(List.ofFn (fun i : Fin k => f i.castSucc.succ-f i.succ.succ)).sum=_
    rw [tail]
    change _=f 0-f (Fin.last k).succ
    ring

theorem budget (xs : List (Mark d A)) (fits : xs.length=k+1) (reserve : Fin d→ℝ≥0)
    (next : ∀x y,(x,y)∈xs.zip xs.tail → ∃e : Leg G pts x.2.1 y.2.1,e.cost=(x.2.2:ℝ)-(y.2.2:ℝ))
    (limit : ℝ≥0) (last : ((data xs fits).get 0).2.2≤limit) :
    (∑i : Fin k,((packet xs fits reserve next).between i).cost)≤(limit:ℝ) := by
  simp only [quote]
  let f (i : Fin (k+1)) := (((data xs fits).get i).2.2:ℝ)
  change (∑i : Fin k,(f i.castSucc-f i.succ))≤_
  rw [telescope]
  exact (sub_le_self _ ((data xs fits).get (Fin.last k)).2.2.coe_nonneg).trans (by exact_mod_cast last)

theorem latest {base site : A} {s : NativePricedDiscovery.State d A} (fits : s.marks.length=k+1)
    (located : At (G:=G) (pts:=pts) base s site) : ((data s.marks fits).get 0).2.2≤s.clock := by
  obtain ⟨leg,time⟩ := located.2
  have stamp : ((data s.marks fits).get 0).2.2=(NativeDiscoveryRoutes.last base s.marks).2 := by
    generalize xs : s.marks=marks at fits ⊢
    cases marks with
    | nil => simp at fits
    | cons a as => rfl
  rw [stamp]
  have ok := add_nonneg leg.horizontal.coe_nonneg leg.vertical.coe_nonneg
  change (s.clock:ℝ)=((NativeDiscoveryRoutes.last base s.marks).2:ℝ)+leg.cost at time
  exact NNReal.coe_le_coe.mp (by rw [time];exact le_add_of_nonneg_right ok)

end UndirectedSSSP.NativeDiscoveryPackets
