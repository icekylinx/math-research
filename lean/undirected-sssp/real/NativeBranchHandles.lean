import NativeBranchAgenda
import NativeRaggedOffsets


/-! Direct integer handles into the raw rooted-quotient event array.
One scan records the occupied rank offsets of each comparison component,
one records the component offsets, and one records the clock offsets.
The two barriers of every original fine site are then direct loads. -/
noncomputable section
namespace UndirectedSSSP.NativeBranchHandles

open scoped NNReal BigOperators
variable {nv ne branchBound : Nat} (G : NativeBranchCalendarGeometry.Geometry nv ne branchBound)
set_option quotPrecheck false
local notation "Q" => nv
local notation "parts" => NativeBranchComponents.comparison G
local notation "Block" => NativeBranchTables.Block G
local notation "win" => (NativeBranchWindows.windows G).get
local notation "rad" => NativeBranchCalendarGeometry.radius G
local notation "comp" => NativeBranchComponents.comparisonAt G
local notation "base" => NativeBranchTables.base G
local notation "ri" => NativeBranchRanks.rIndex G
local notation "li" => NativeBranchRanks.lIndex G
local notation "width" => NativeBranchBoxes.space G
local notation "boxes" => NativeBranchBoxes.keys G
local notation "lookup" => NativeBranchBoxes.lookup G
local notation "box" => NativeBranchBoxes.pick G
local notation "times" => NativeBranchBoxes.clocks G
local notation "count" => NativeBranchPayments.count G
local notation "agenda" => NativeBranchAgenda.rows G
open NativeRaggedOffsets (atRow starts)

def occupied {c : Nat} (d : Vector (Array (Option (Fin Q))) c) (a : Fin c) (w : Nat) :=
  (List.range w).map (fun i => if ((d.get a)[i]?).join.isSome then [(a,i)] else [])

def layers := let d := NativeBranchBoxes.directory G
  Vector.ofFn (fun c : Block => occupied d c (width c))
local notation "slots" => layers G

private theorem layer (a : Block) : (slots).get a= (List.range (width a)).map (fun i =>
    if (lookup (a,i)).isSome then [(a,i)] else []) := Vector.getElem_ofFn a.isLt

private theorem singles {A B : Type*} (ls : List A) (keep : A → Bool) (label : A → B) :
    (ls.map (fun a => if keep a then [label a] else [])).flatten=(ls.filter keep).map label := by
  induction ls with
  | nil => rfl
  | cons a as ih => cases h : keep a <;> simp [h,ih]

def components := (List.finRange (parts).1).map (fun c => ((slots).get c).flatten)
local notation "grouped" => components G

theorem groups_flat : (grouped).flatten=boxes := by
  rw [components,←List.flatMap_def]
  apply List.flatMap_congr
  intro c _
  rw [layer,singles]
  rfl

def slabs := (times).map (fun e => e.2.zipIdx.map (fun ⟨t,j⟩ => NativeBranchAgenda.stamp Q e.1.1 e.1.2 j t))
local notation "clockRows" => slabs G

structure Index (c : Nat) where
  localRank : Vector (Array Nat) c
  block : Array Nat
  clock : Array Nat

def index : Index (parts).1 :=
  let d := slots
  let cs := (List.finRange (parts).1).map (fun c => (d.get c).flatten)
  ⟨d.map starts,starts cs,starts clockRows⟩
local notation "idx" => index G

def keyAt {c : Nat} (a : Index c) (b : Fin c) (rank : Nat) :=
  (a.block[b.val]?).getD 0+((a.localRank.get b)[rank]?).getD 0

def rawHandle {c : Nat} (a : Index c) (b : Fin c) (rank j : Nat) :=
  c+(a.clock[keyAt a b rank]?).getD 0+j

theorem key_read {c : Block} {i : Nat} (named : (c,i)∈boxes) :
    (boxes)[keyAt idx c i]?=some (c,i) := by
  obtain ⟨bound,has⟩ := (NativeBranchBoxes.active G _ _).mp named
  have part : (grouped)[c.val]?=some ((slots).get c).flatten := by
    change ((List.finRange (parts).1).map _)[c.val]?=_
    simp
  have loc : ((slots).get c)[i]?=some [(c,i)] := by
    rw [layer,List.getElem?_map,List.getElem?_eq_getElem (by simpa using bound : i<(List.range (width c)).length)]
    simp [has]
  have inner := NativeRaggedOffsets.read ((slots).get c) (i:=i) (j:=0) loc (by rfl : [(c,i)][0]?=some (c,i))
  simp only [Nat.add_zero] at inner
  have both := NativeRaggedOffsets.read (grouped) part inner
  rw [groups_flat] at both
  have get : ((idx).localRank.get c)=starts ((slots).get c) := Vector.getElem_map _ c.isLt
  unfold keyAt
  rw [get]
  exact both

theorem raw_read {b : Block × Nat} (named : b∈boxes) {j : Nat} (fits : j<count (box b)) :
    (agenda)[rawHandle idx b.1 b.2 j]?=some (NativeBranchAgenda.stamp Q b.1 b.2 j (j*(win (box b)).low)) := by
  let k := keyAt idx b.1 b.2
  have found : (boxes)[k]?=some b := key_read G named
  let e := (b,NativeBranchBoxes.ticks (win (box b)).low (count (box b)) 0)
  have clockAt : (times)[k]?=some e := by
    change (List.map _ (boxes))[k]?=_
    rw [List.getElem?_map,found]; rfl
  let sheet := e.2.zipIdx.map (fun ⟨t,j⟩ => NativeBranchAgenda.stamp Q b.1 b.2 j t)
  have slabAt : (clockRows)[k]?=some sheet := by
    change (List.map _ (times))[k]?=_
    rw [List.getElem?_map,clockAt]; rfl
  have numbered : e.2[j]?=some (j*(win (box b)).low) := by
    change (NativeBranchBoxes.ticks _ _ _)[j]?=_
    rw [List.getElem?_eq_getElem (by rwa [NativeBranchBoxes.ticks_length]),NativeBranchBoxes.tick_at _ _ _ _ fits,zero_add]
  have inRow : sheet[j]?=some (NativeBranchAgenda.stamp Q b.1 b.2 j (j*(win (box b)).low)) := by
    simp only [sheet,List.getElem?_map,List.getElem?_zipIdx,numbered,Option.map_some,Nat.zero_add]
  have packed := NativeRaggedOffsets.read (clockRows) slabAt inRow
  change (((List.finRange (parts).1).map NativeBranchAgenda.zero)++(times).flatMap _)[_]?=_
  rw [List.getElem?_append_right (by simp only [List.length_map,List.length_finRange,rawHandle]; omega)]
  simpa only [rawHandle,Nat.add_assoc,Nat.add_sub_cancel_left,List.length_map,List.length_finRange,
    slabs,List.flatMap_def,atRow,index,k] using packed

end UndirectedSSSP.NativeBranchHandles
