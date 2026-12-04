import NativeSubatomRoundedInner
import NativeSubatomOutsideBuckets

/-! Replay the independent tiny forests in exact order, then the private
component grids, then the zero and shared global buckets. The three
stages carry the very same original event records. Bucket filling
scans a retained row a constant number of times and performs only
integer addressing after the previously measured price lookups. -/
noncomputable section
namespace UndirectedSSSP.NativeSubatomEventOrder
open scoped NNReal BigOperators
open OriginalSSSP (Edges)
open TruncatedPrim (Connected)
open NativeSubatomGateRows (E)
open NativeSubatomBlockRadii (Block)
open NativeSubatomMergeEdges (Event)
open NativeSubatomTreeRows (Ord)
open NativeSubatomRoundedInner (Code)
variable {n m : Nat} (es : Edges n m) (conn : Connected (OriginalLocal.tagged es)) (s : Fin n) (j : Nat)
set_option quotPrecheck false
local notation "T" => Ord es conn s j
local notation "B" => Block es conn s j
local notation "G" => NativeSubatomTinyParts.graph es conn s j
local notation "prices" => NativeSubatomRoundedInner.run es conn s j
local notation "g" => NativeSubatomBandGrid.grid es conn s j
local notation "priv" => NativeSubatomLocalGrid.grids es conn s j
local notation "K" => (NativeSubatomInternalForest.selected es conn s j).length
abbrev Record := Event es conn s j × ℝ≥0

def scatter {A : Type*} (count : Nat) (slot : A→Option (Fin count)) (xs : List A) : List A :=
  let buckets := BusinessIndex.bucketed slot xs
  (List.finRange count).flatMap buckets.get

theorem deposited {A : Type*} (k : Nat) (slot : A→Option (Fin k)) (xs : List A) (a : A) :
    a∈scatter k slot xs ↔ a∈xs ∧ ∃i,slot a=some i := by
  simp only [scatter,List.mem_flatMap,List.mem_finRange,true_and,BusinessIndex.bucketed_at,List.mem_filter,decide_eq_true_eq]
  aesop

theorem volume {A : Type*} (k : Nat) (slot : A→Option (Fin k)) (xs : List A) : (scatter k slot xs).length≤xs.length := by
  rw [scatter,List.length_flatMap,←List.sum_toFinset _ (List.nodup_finRange k),List.toFinset_finRange]
  exact NativeGroupedSlots.bucket_mass _ _

def bucket (k a : Nat) : Fin (k+1) := ⟨min a k,Nat.lt_succ_of_le (min_le_right ..)⟩

def internal :=
  let src := NativeSubatomTinyParts.original es conn s j
  let net := NativeSubatomGateRows.edges es conn s j
  let choice := prices
  let big := g
  let locals := priv
  Vector.ofFn fun k : T =>
    let i := src.get k
    let e := net.get i
    let r : Event es conn s j := ⟨NativeSubatomMergeEdges.real e.left,NativeSubatomMergeEdges.real e.right,.inside i,e.weight⟩
    let h := match (choice.get k).1 with
      | .zero => 0
      | .exact => e.weight
      | .localBand c a => (locals.get c).value a
      | .globalBand a => big.value a
    (r,h)

theorem inside (k : T) : ((internal es conn s j).get k).1=NativeSubatomMergeEdges.inner es conn s j ((NativeSubatomTinyParts.original es conn s j).get k) ∧
    ((internal es conn s j).get k).2=NativeSubatomRoundedInner.value es conn s j ((G).get k).weight ((prices).get k).1 := by
  rw [internal,show (Vector.ofFn _).get k=_ from Vector.getElem_ofFn k.isLt,show (G).get k=_ from Vector.getElem_map _ k.isLt]
  exact ⟨rfl,by cases (prices).get k |>.1 <;> rfl⟩

def tiny :=
  let exactRows := NativeSubatomTinySort.run es conn s j
  let records := internal es conn s j
  ((List.finRange exactRows.size).flatMap fun c => (exactRows.get c).1).map records.get

def privateKey (code : Code A) : Option A :=
  match code with | .localBand a _ => some a | _ => none

def privateIndex (size : Nat) (code : Code A) : Option (Fin (size+1)) :=
  match code with | .localBand _ k => some (bucket size k) | _ => none

def sharedKey (code : Code A) : Option Nat :=
  match code with | .zero => some 0 | .globalBand k => some (k+1) | _ => none

def owners :=
  let codes := prices
  BusinessIndex.bucketed (fun k : T => privateKey (codes.get k).1) (List.finRange K)

def middle :=
  let codes := prices
  let locals := priv
  let records := internal es conn s j
  let groups := owners es conn s j
  (List.finRange groups.size).flatMap fun c =>
    let width := (locals.get c).values.size
    let entries := scatter (width+1) (fun i => privateIndex width (codes.get i).1) (groups.get c)
    entries.map records.get

def insider :=
  let codes := prices
  let records := internal es conn s j
  (List.finRange K).filterMap fun i => (sharedKey (codes.get i).1).map (records.get i,·)

def outsider :=
  let big := g
  (NativeSubatomOutsideBuckets.inventory es conn s j).map (fun pair =>
    let val := if pair.2=0 then 0 else big.value (pair.2-1)
    ((pair.1,val),pair.2))

def global :=
  let size := (g).values.size
  (scatter (size+1) (fun a => some (bucket size a.2)) (insider es conn s j++outsider es conn s j)).map Prod.fst

def schedule := tiny es conn s j ++ middle es conn s j ++ global es conn s j

end UndirectedSSSP.NativeSubatomEventOrder
