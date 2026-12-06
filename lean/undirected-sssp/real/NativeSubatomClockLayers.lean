import NativeSubatomClockCircuit
import NativeSubatomClockReceipts
import NativeSubatomSparseOrder

/-! Each normalized sparse finite row lies in one raw root and
provides a connector to every occurrence sharing its destination
address. An entire return path lifts to cheaper planning steps and
strict-subtree transitions in that same root. The external row
instead advances the topological key of the complete roots. -/
noncomputable section
namespace UndirectedSSSP.NativeSubatomClockLayers
open scoped NNReal
open OriginalSSSP (Edges)
open TruncatedPrim (Connected)
open NativeMergeHierarchy (Tree Acyclic)
open NativeCheapSiblingOrder (CheapRow indexed)
open NativeSCCDFS (Edge)
open NativeLocalGatePass (Price)
open NativeSubatomPhysicalForest (Slot Branch)
open NativeSubatomMergeEdges (real)
open NativeSubatomClockReceipts (Receipt receipt)
open NativeProjectedOrder (group)
open Bottleneck (Path)
variable {n m : Nat} (es : Edges n m) (conn : Connected (OriginalLocal.tagged es)) (s : Fin n) (j C : Nat) (pos : 0<C)
set_option quotPrecheck false
local notation "F" => NativeSubatomPhysicalForest.forest es conn s j
local notation "U" => NativeSubatomClockRouting.unit es conn s j C pos
local notation "E" => NativeSubatomClockRouting.rows es conn s j C pos
local notation "G" => NativeSubatomClockRouting.graph es conn s j C pos
local notation "B" => (NativeSubatomEventOrder.schedule es conn s j).length
local notation "sz" => (NativeCatalogBoundaries.catalog E).slots+1
local notation "T" => Branch es conn s j
local notation "S" => Slot es conn s j
local notation "R" => CheapRow (4*n) sz Price
local notation "at_" => NativeSubatomSparseInput.place es conn s j
local notation "owner" => (NativeGroupProjection.owners E).get
local notation "addr" => NativeGroupProjection.place E ([] : List (NativeBucketQueries.Ask _ B Unit))
local notation "near" => NativeSubatomThresholdCycles.Near es conn s j
local notation "step" => NativeSubatomClockCircuit.Step es conn s j
local notation "layer" => group owner G

theorem read (k : Fin (B+1)) (e : R) (mem : e∈layer k) : Receipt es conn s j C pos e k := by
  obtain ⟨seen,same⟩ := List.mem_filter.mp mem
  exact (of_decide_eq_true same) ▸ receipt es conn s j C pos e seen

theorem finite (i : S) (e : R) (mem : e∈layer i.castSucc) :
    ∃t∈F,step t (U i) e.old.tail e.old.head ∧ ¬near t (U i) e.old.tail e.old.head ∧
      ∀w,addr i.castSucc (at_ w)=some e.head → step t (U i) e.old.head w := by
  have saved := read es conn s j C pos i.castSucc e mem
  have hit : NativeIntegerRouting.locate E (at_ e.old.tail) (at_ e.old.head)=some i.val := by
    rcases saved.lca with ⟨a,found,same⟩|⟨_,no⟩
    · have eq : i=a := Fin.ext (congrArg (fun k : Fin (B+1) => k.val) same)
      exact eq.symm ▸ found
    · exact (Nat.ne_of_lt i.isLt (congrArg Fin.val no)).elim
  obtain ⟨t,inside,z,d,k⟩ := NativeSubatomClockMeetings.landing es conn s j C pos e.old.tail e.old.head saved.apart i hit
  have ends := NativeSubatomMeetingCuts.ends d
  have one := NativeSubatomClockMeetings.raw es conn s j C pos t inside (real e.old.tail) ends.1
  have two := NativeSubatomClockMeetings.raw es conn s j C pos t inside (real e.old.head) ends.2
  have split := NativeSubatomClockMeetings.separated es conn s j C pos t inside e.old.tail e.old.head d
  rw [k] at split
  refine ⟨t,inside,⟨?_,one,two⟩,split,?_⟩
  · obtain ⟨a,listed,left,right,price⟩ := saved.original
    have low := saved.cheap
    rw [NativeSubatomClockRouting.finite,←price] at low
    exact .inr ⟨a,listed,WithTop.coe_lt_coe.mp low,left,right⟩
  · intro w seated
    have same := (NativeGroupProjection.classes E _ _ _ _ _ _ saved.stop seated).mp rfl
    rw [←k] at same
    have yes := NativeSubatomClockMeetings.coherent es conn s j C pos t inside e.old.head e.old.tail w (NativeSubatomSparseBoundary.reverse d) same
    rw [k] at yes
    exact ⟨.inl yes.2,two,yes.1⟩

theorem interior (i : S) : Acyclic (indexed (layer i.castSucc) false) := by
  have edge {x y} (a : Edge (indexed (layer i.castSucc) false) x y) : ∃e∈layer i.castSucc,e.tail=x ∧ e.head=y :=
    (NativeCheapSiblingOrder.indexed_exact _ false x y).mp a
  intro x y first back
  obtain ⟨e,listed,rfl,rfl⟩ := edge first
  obtain ⟨t,mem,hop,separate,launch⟩ := finite es conn s j C pos i e listed
  have clean := (NativeSubatomPhysicalForest.partition es conn s j).nodup_iff.mpr (List.nodup_finRange _)
  have lift {a b} (p : Path (Edge (indexed (layer i.castSucc) false)) a b) (u v : Fin (4*n))
      (carry : ∀w,addr i.castSucc (at_ w)=some a → step t (U i) u w)
      (end_ : addr i.castSucc (at_ v)=some b) : Path (step t (U i)) u v := by
    induction p generalizing u with
    | nil => exact .cons (carry v end_) (.nil _)
    | cons arc _ ih =>
      obtain ⟨q,seen,rfl,rfl⟩ := edge arc
      have bridge := carry q.old.tail (read es conn s j C pos _ q seen).start
      obtain ⟨r,inR,next,_,more⟩ := finite es conn s j C pos i q seen
      obtain rfl := NativeCutComponents.unique _ clean t r mem inR _ bridge.2.2 next.2.1
      exact .cons bridge (.cons next (ih q.old.head more end_))
  exact separate (NativeSubatomClockCircuit.circuit es conn s j t mem (U i) _ _ hop (lift back _ _ launch (read es conn s j C pos _ e listed).start))

local notation "all" => NativeSubatomSparseRoot.all
local notation "key" => NativeSubatomCutOrder.key es conn s j all

theorem outer (e : R) (mem : e∈layer (Fin.last B)) : key e.old.tail<key e.old.head ∧
    ∀w,addr (Fin.last B) (at_ w)=some e.head → key e.old.head=key w := by
  have saved := read es conn s j C pos _ e mem
  have no : NativeIntegerRouting.locate E (at_ e.old.tail) (at_ e.old.head)=none := by
    rcases saved.lca with ⟨a,_,same⟩|⟨none_,_⟩
    · exact (Nat.ne_of_lt a.isLt (congrArg Fin.val same.symm)).elim
    · exact none_
  obtain ⟨r,inR,from_,to_,_⟩ := saved.original
  have forward := NativeSubatomCutOrder.row es conn s j all NativeSubatomSparseRoot.down NativeSubatomSparseRoot.finite r inR (decide_eq_true (WithTop.coe_lt_top _))
  rw [from_,to_] at forward
  refine ⟨lt_of_le_of_ne forward.1 (fun eq => NativeIntegerRouting.outside E (·<B) (fun a b => a.trans_lt b) _ _ saved.apart no
    ((NativeSubatomClockReceipts.external es conn s j C pos _ _).mpr (forward.2 eq))),?_⟩
  intro w seated
  have same := (NativeGroupProjection.classes E _ _ _ _ _ _ saved.stop seated).mp rfl
  exact NativeSubatomCutClasses.identified es conn s j all NativeSubatomSparseRoot.down NativeSubatomSparseRoot.finite ((NativeSubatomClockReceipts.external es conn s j C pos _ _).mp same)

theorem acyclic : Acyclic (indexed G false) := by
  apply NativeProjectedOrder.together owner G
  · intro e seen
    have result := receipt es conn s j C pos e seen
    exact result.dest.symm
  · intro k
    by_cases fit : k.val<B
    · let i : S := ⟨k.val,fit⟩
      have eq : k=i.castSucc := Fin.ext rfl
      exact eq ▸ interior es conn s j C pos i
    · have eq : k=Fin.last B := Fin.ext (by have v := k.isLt;change k.val=B;omega)
      rw [eq]
      apply NativeSubatomSparseOrder.dag _ (fun e => key e.old.tail) (fun e => key e.old.head) (fun e seen => (outer es conn s j C pos e seen).1)
      intro a seen b inB same
      apply (outer es conn s j C pos a seen).2
      rw [same]
      exact (read es conn s j C pos _ b inB).start

end UndirectedSSSP.NativeSubatomClockLayers
