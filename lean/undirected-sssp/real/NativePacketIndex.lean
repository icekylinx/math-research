import NativePassivePackets
import NativeIntegerBuckets
import NativeGroupedSlots

/-! Place all first/last groups of one physical root with a shared
integer ordering pass. Virtual priority is the per-body radius ordinal;
actual priority is the old node's certificate preorder ordinal. The
final bucket preserves these orders, and each occupied old bank gets a
local slot by one shared scatter. -/

namespace UndirectedSSSP.NativePacketIndex
open NativeIntegerBuckets (order)
open NativeCappedForest (ClockTree)
open NativeRegularExtremes (Group)
open NativeFiberRefinement (packet port port_rank depth depth_size)
open MarkTree (Site)
open OrderedCuts (rank Below)
variable {n d k : Nat}

structure Entry (n d k : Nat) where
  anchor : Fin n
  node : Fin d
  front : Bool
  actual : Bool
  priority : Fin k
  deriving DecidableEq

def bucket (node : Fin d) (front actual : Bool) : Fin (4*d) :=
  ⟨4*node.val+2*front.toNat+actual.toNat,by
    cases front <;> cases actual <;> have := node.isLt <;> simp <;> omega⟩

def Entry.group (e : Entry n d k) := bucket e.node e.front e.actual

theorem bucket_injective (a b : Fin d) (f g v w : Bool) (h : bucket a f v=bucket b g w) :
    a=b ∧ f=g ∧ v=w := by
  have e := congrArg Fin.val h
  cases f <;> cases g <;> cases v <;> cases w <;> simp [bucket] at e ⊢ <;> omega

def groups (xs : List (Entry n d k)) : Vector (List (Fin n)) (4*d) :=
  (BusinessIndex.bucketed (fun e : Entry n d k => some e.group) (order Entry.priority xs)).map (List.map Entry.anchor)

abbrev offsets (xs : List (Entry n d k)) := NativeGroupedSlots.slots (groups xs)

private theorem at_group (xs : List (Entry n d k)) (i : Fin (4*d)) :
    (groups xs).get i=((order Entry.priority xs).filter (fun a => decide (a.group=i))).map Entry.anchor := by
  have atIndex : (groups xs).get i = _ := Vector.getElem_map ..
  rw [atIndex]
  change ((BusinessIndex.bucketed (fun e : Entry n d k => some e.group) (order Entry.priority xs)).get i).map Entry.anchor=_
  rw [BusinessIndex.bucketed_at]
  simp

theorem member (xs : List (Entry n d k)) (i : Fin (4*d)) (u : Fin n) :
    u∈(groups xs).get i ↔ ∃ e∈xs,e.group=i ∧ e.anchor=u := by
  rw [at_group,List.mem_map]
  simp only [List.mem_filter,decide_eq_true_eq,(NativeIntegerBuckets.perm Entry.priority xs).mem_iff, and_assoc]

private theorem same_row (xs : List (Entry n d k)) (unique : (xs.map Entry.anchor).Nodup)
    {a b : Entry n d k} (ha : a∈xs) (hb : b∈xs) (same : a.anchor=b.anchor) : a=b := by
  obtain ⟨i,hi,pi⟩ := List.mem_iff_getElem.mp ha
  obtain ⟨j,hj,pj⟩ := List.mem_iff_getElem.mp hb
  let u : Fin (xs.map Entry.anchor).length := ⟨i,by simpa using hi⟩
  let v : Fin (xs.map Entry.anchor).length := ⟨j,by simpa using hj⟩
  have eq : (xs.map Entry.anchor).get u=(xs.map Entry.anchor).get v := by
    simp [u,v,pi,pj,same]
  have indices : i=j := congrArg Fin.val (unique.get_inj_iff.mp eq)
  exact pi.symm.trans ((getElem_congr_idx indices).trans pj)

private theorem distinct (xs : List (Entry n d k)) (unique : (xs.map Entry.anchor).Nodup) (i : Fin (4*d)) :
    ((groups xs).get i).Nodup := by
  rw [at_group]
  have sorted := (NativeIntegerBuckets.perm Entry.priority xs).map Entry.anchor
  have clean := sorted.nodup_iff.mpr unique
  exact ((List.filter_sublist ..).map Entry.anchor).nodup clean

private theorem disjoint (xs : List (Entry n d k)) (unique : (xs.map Entry.anchor).Nodup)
    (i j : Fin (4*d)) (u : Fin n) (atI : u∈(groups xs).get i) (atJ : u∈(groups xs).get j) : i=j := by
  obtain ⟨a,ha,aGroup,aKey⟩ := (member ..).mp atI
  obtain ⟨b,hb,bGroup,bKey⟩ := (member ..).mp atJ
  have eq := same_row xs unique ha hb (aKey.trans bKey.symm)
  exact aGroup.symm.trans ((congrArg Entry.group eq).trans bGroup)

theorem offset (xs : List (Entry n d k)) (unique : (xs.map Entry.anchor).Nodup) (i : Fin (4*d))
    (j : Fin ((groups xs).get i).length) : (offsets xs).get (((groups xs).get i).get j)=j.val :=
  NativeGroupedSlots.read _ (distinct xs unique) (disjoint xs unique) i j

/-- Counting the independent bounded priority and group passes needs
only the two input key ranges and four visits per requested endpoint. -/
theorem passes (xs : List (Entry n d k)) :
    NativeIntegerBuckets.cells Entry.priority xs+
      NativeIntegerBuckets.cells Entry.group (order Entry.priority xs)=4*d+k+4*xs.length :=
  NativeIntegerBuckets.pair_cells Entry.group Entry.priority xs

theorem ordered_slots (xs : List (Entry n d k)) (unique : (xs.map Entry.anchor).Nodup)
    {a b : Entry n d k} (ha : a∈xs) (hb : b∈xs) (same : a.group=b.group) (prior : a.priority<b.priority) :
    (offsets xs).get a.anchor < (offsets xs).get b.anchor := by
  let part := (order Entry.priority xs).filter (fun a => decide (a.group=b.group))
  have listedA : a∈part := List.mem_filter.mpr ⟨(NativeIntegerBuckets.perm ..).mem_iff.mpr ha,by simp [same]⟩
  have listedB : b∈part := List.mem_filter.mpr ⟨(NativeIntegerBuckets.perm ..).mem_iff.mpr hb,by simp⟩
  obtain ⟨i,hi,atA⟩ := List.mem_iff_getElem.mp listedA
  obtain ⟨j,hj,atB⟩ := List.mem_iff_getElem.mp listedB
  have sorted : part.Pairwise (fun x y => x.priority≤y.priority) := (NativeIntegerBuckets.sorted Entry.priority xs).filter _
  have first : i<j := by
    rcases lt_trichotomy i j with valid | eq | bad
    · exact valid
    · have identical := atA.symm.trans ((getElem_congr_idx eq).trans atB)
      exact (prior.ne (congrArg Entry.priority identical)).elim
    · have impossible := sorted.rel_getElem_of_lt hj hi bad
      rw [atA,atB] at impossible
      exact (prior.not_ge impossible).elim
  have rows : (groups xs).get b.group = part.map Entry.anchor := at_group xs _
  let u : Fin ((groups xs).get b.group).length := ⟨i,by simpa [rows] using hi⟩
  let v : Fin ((groups xs).get b.group).length := ⟨j,by simpa [rows] using hj⟩
  have ua : ((groups xs).get b.group).get u=a.anchor := by simp [u,rows,atA]
  have vb : ((groups xs).get b.group).get v=b.anchor := by simp [v,rows,atB]
  rw [←ua,←vb,offset xs unique,offset xs unique]
  exact first

end UndirectedSSSP.NativePacketIndex
