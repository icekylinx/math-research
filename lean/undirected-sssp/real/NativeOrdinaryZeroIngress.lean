import NativeOrdinaryWorldBanks
import NativeOrdinaryCallbackRuntime

/-! Zero-radius vertices have no positive packet. Publish their original
numbered outgoing rows to positive heads before the first SCC event, using
their exact retained-tree labels and the same physical receiving banks. -/
noncomputable section
namespace UndirectedSSSP.NativeOrdinaryZeroIngress
open scoped NNReal
open NativeSmallBranchInput (Input)
open NativeOrdinaryMailbox (Deposit)
variable {n m h : Nat} (P : Input n m h)
local notation "len" => NativeSmallBranchMetrics.length P
local notation "rad" => NativeSmallBranchMetrics.radius P
local notation "G" => OriginalSSSP.Graph P.edges

theorem path (x : Fin n) : OriginalOutput.OriginalWalk G P.source x (len x) := by
  obtain ⟨loc,src,_,_,trace,_⟩ := NativeSmallBranchMetrics.traced P x
  have got := trace.walk
  rw [src,loc] at got
  exact got

theorem zero (x : Fin n) (silent : rad x=0) : len x=0 := by
  have le := (NativeSmallBranchMetrics.span P x).2
  rw [silent,mul_zero] at le
  exact le_antisymm le zero_le

def fromSite : Fin n→List (Deposit P) :=
  let table := NativeSmallBranchMetrics.table P
  let adj := OriginalRows.build P.edges
  fun x =>
    let entry := table.get x
    if entry.radius=0 then (adj.get x).attach.filterMap (fun z =>
      if 0<(table.get z.val.1).radius then
        some ⟨z.val.1,entry.length+(P.edges.get z.val.2).weight,some z.val.2,
          .snoc (path P x) ((OriginalRows.incidence P.edges x _ _).mp z.property) trivial⟩
      else none)
    else []

def deposits := (List.finRange n).flatMap (fromSite P)

theorem emitted (x y : Fin n) (i : Fin m) (silent : rad x=0) (live : 0<rad y)
    (edge : LocalArms.Uses P.edges x i y) :
    ∃d∈deposits P,d.head=y ∧ d.price=(P.edges.get i).weight ∧ d.via=some i := by
  let row : {z // z∈(OriginalRows.build P.edges).get x} := ⟨(y,i),(OriginalRows.incidence P.edges x y i).mpr edge⟩
  let d : Deposit P := ⟨y,len x+(P.edges.get i).weight,some i,.snoc (path P x) edge trivial⟩
  refine ⟨d,List.mem_flatMap.mpr ⟨x,List.mem_finRange _,?_⟩,rfl,?_,rfl⟩
  · dsimp only [fromSite]
    rw [ite_eq_left (show ((NativeSmallBranchMetrics.table P).get x).radius=0 from silent)]
    apply List.mem_filterMap.mpr
    exact ⟨row,List.mem_attach _ _,ite_eq_left live⟩
  · change len x+_=_
    rw [zero P x silent,zero_add]

theorem volume : (deposits P).length≤2*m := by
  have each (x : Fin n) : (fromSite P x).length≤((OriginalRows.build P.edges).get x).length := by
    dsimp only [fromSite];split
    · exact (List.length_filterMap_le _ _).trans_eq List.length_attach
    · simp
  have bound (xs : List (Fin n)) : (xs.flatMap (fromSite P)).length≤(xs.map (fun x => ((OriginalRows.build P.edges).get x).length)).sum := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      simp only [List.flatMap_cons,List.length_append,List.map_cons,List.sum_cons]
      exact Nat.add_le_add (each x) ih
  have result := bound (List.finRange n)
  rw [←List.sum_toFinset _ (List.nodup_finRange n),List.toFinset_finRange] at result
  exact result.trans_eq (OriginalRows.row_mass P.edges)

def initial :=
  let ds := deposits P
  let mail := NativeOrdinaryMailbox.scatter P ds (NativeOrdinaryMailbox.start P)
  let push := NativeOrdinaryWorldBanks.offer P
  let banks := ds.foldl (fun b z => push z b) (NativeOrdinaryWorldBanks.initial P)
  ((⟨mail,NativeOrdinaryMailbox.scattered P ds _ (NativeOrdinaryMailbox.started P)⟩ : NativeOrdinaryCallbackRuntime.Mail P),banks)

end UndirectedSSSP.NativeOrdinaryZeroIngress
