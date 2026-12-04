import NativeBranchPayments
import Mathlib.Data.List.MinMax


/-! Bucket the positive fine sites by comparison component and integer
width rank, retaining a real maximum-horizon witness at each occupied
slot. No comparison sorting is used. Materialize every tick to the
padded endpoint by successive additions in the common scale 32. -/
noncomputable section
namespace UndirectedSSSP.NativeBranchBoxes

open scoped NNReal BigOperators
variable {nv ne branchBound : Nat} (G : NativeBranchCalendarGeometry.Geometry nv ne branchBound)
set_option quotPrecheck false
local notation "Q" => nv
local notation "src" => G.source
local notation "E" => G.edges
local notation "flags" => NativeBranchComponents.flags G
local notation "rad" => NativeBranchCalendarGeometry.radius G
local notation "comp" => NativeBranchComponents.comparisonAt G
local notation "parts" => NativeBranchComponents.comparison G
local notation "Block" => NativeBranchTables.Block G
local notation "win" => (NativeBranchWindows.windows G).get
local notation "ri" => NativeBranchRanks.rIndex G
local notation "li" => NativeBranchRanks.lIndex G
local notation "groups" => NativeBareComponents.groups (E) flags
local notation "levels" => NativeBranchRankScan.levels G
local notation "data" => G.data
local notation "sizeAt" => NativeBranchPayments.count G

def space (c : Block) := 5*((groups).get c).length+1
local notation "width" => space G

def address (c : Block) (x : Fin Q) : Option (Fin (width c)) :=
  if ((data).get x).radius=0 then none else
    some ⟨min ((levels).get x) (5*((groups).get c).length),Nat.lt_succ_of_le (min_le_right _ _)⟩

def members (c : Block) :=
  let g := groups
  let r := data
  let ls := levels
  let max := 5*(g.get c).length
  BusinessIndex.bucketed (fun x : Fin Q => if (r.get x).radius=0 then none else
    some (⟨min (ls.get x) max,Nat.lt_succ_of_le (min_le_right _ _)⟩ : Fin (width c))) (g.get c)

theorem grouped (c : Block) (j : Fin (width c)) (x : Fin Q) :
    x∈(members G c).get j ↔ comp x=c ∧ 0<rad x ∧ ri x=j.val := by
  change x∈(BusinessIndex.bucketed (address G c) ((groups).get c)).get j ↔ _
  have member : x∈(groups).get c ↔ comp x=c := NativeBareComponents.group_at (E) flags c x
  rw [BusinessIndex.bucketed_at,List.mem_filter,member,decide_eq_true_eq]
  change comp x=c ∧ address G c x=some j ↔ _
  refine and_congr_right (fun atC => ?_)
  by_cases zero : rad x=0
  · rw [address,ite_eq_left (show ((data).get x).radius=0 from zero),zero]
    simp
  · have positiveX : 0<rad x := lt_of_le_of_ne zero_le (Ne.symm zero)
    have count := NativeBranchRanks.indices G x positiveX
    rw [NativeBranchRanks.table_size,atC] at count
    have fit := (NativeBranchRanks.length_places G x positiveX).1.trans ((Nat.le_succ _).trans count)
    rw [address,ite_eq_right (show ((data).get x).radius≠0 from zero),Option.some.injEq,Fin.ext_iff]
    change min ((levels).get x) (5*((groups).get c).length)=j.val ↔ 0<rad x ∧ ri x=j.val
    rw [NativeBranchRankScan.level,Nat.min_eq_left fit,and_iff_right positiveX]

def directory : Vector (Array (Option (Fin Q))) (parts).1 :=
  let w := NativeBranchWindows.windows G
  let lists := members G
  Vector.ofFn (fun c : Block => ((lists c).map (fun xs => xs.argmax (fun x => (w.get x).endRank))).toArray)
local notation "table" => directory G

def lookup (key : Block × Nat) := (((table).get key.1)[key.2]?).join

theorem lookup_at (c : Block) (j : Fin (width c)) : lookup G (c,j.val)=
    ((members G c).get j).argmax (fun x => (win x).endRank) := by
  have inner : (table).get c=(((members G c).map (fun xs => xs.argmax (fun x => (win x).endRank))).toArray) := Vector.getElem_ofFn c.isLt
  unfold lookup
  change ((table).get c)[j.val]?.join=_
  rw [inner,Array.getElem?_eq_getElem (by simpa only [Vector.size_toArray] using j.isLt)]
  change (((members G c).map _).get j)=_
  exact Vector.getElem_map _ j.isLt

def live (c : Block) := (List.range (width c)).filter (fun i => (lookup G (c,i)).isSome)

def keys := (List.finRange (parts).1).flatMap (fun c => (live G c).map (Prod.mk c))
local notation "allKeys" => keys G

theorem active (c : Block) (i : Nat) : (c,i)∈allKeys ↔ i<width c ∧ (lookup G (c,i)).isSome := by
  constructor
  · intro h
    obtain ⟨a,_,inA⟩ := List.mem_flatMap.mp h
    obtain ⟨b,hb,pair⟩ := List.mem_map.mp inA
    have ⟨rfl,rfl⟩ := Prod.mk.inj pair
    simpa only [live,List.mem_filter,List.mem_range] using hb
  · intro h
    apply List.mem_flatMap.mpr
    exact ⟨c,FiniteMetric.member_range c,List.mem_map.mpr ⟨i,by simpa only [live,List.mem_filter,List.mem_range] using h,rfl⟩⟩

theorem unique : (allKeys).Nodup := by
  apply List.nodup_flatMap.mpr
  constructor
  · intro a _
    exact ((List.nodup_range).filter _).map (fun _ _ h => congrArg Prod.snd h)
  · apply (List.nodup_finRange (parts).1).imp
    intro a b ne r l h
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp l
    obtain ⟨j,_,eq⟩ := List.mem_map.mp h
    exact ne (congrArg Prod.fst eq).symm

def pick (key : Block × Nat) := (lookup G key).getD src
local notation "atBox" => pick G

theorem located {b : Block × Nat} (named : b∈allKeys) : comp (atBox b)=b.1 ∧ ri (atBox b)=b.2 ∧ 0<rad (atBox b) := by
  obtain ⟨c,i⟩ := b
  obtain ⟨bounded,has⟩ := (active G c i).mp named
  let j : Fin (width c) := ⟨i,bounded⟩
  have entry := lookup_at G c j
  obtain ⟨x,eq⟩ := Option.isSome_iff_exists.mp has
  have read : atBox (c,i)=x := by simp only [pick,eq,Option.getD_some]
  rw [read]
  have source : x∈((members G c).get j).argmax (fun z => (win z).endRank) := entry.symm.trans eq
  obtain ⟨which,pos,atI⟩ := (grouped G c j x).mp (List.argmax_mem source)
  exact ⟨which,atI,pos⟩

theorem covers (x : Fin Q) (pos : 0<rad x) : (comp x,ri x)∈allKeys ∧ (win x).endRank≤(win (atBox (comp x,ri x))).endRank := by
  have last := NativeBranchRanks.indices G x pos
  rw [NativeBranchRanks.table_size] at last
  have bound : ri x<width (comp x) := Nat.lt_succ_of_le ((NativeBranchRanks.length_places G x pos).1.trans ((Nat.le_succ _).trans last))
  let j : Fin (width (comp x)) := ⟨ri x,bound⟩
  have present := (grouped G (comp x) j x).mpr ⟨rfl,pos,rfl⟩
  have read := lookup_at G (comp x) j
  let find := ((members G (comp x)).get j).argmax (fun z => (win z).endRank)
  cases h : find with
  | none =>
    have gone := List.argmax_eq_none.mp h
    rw [gone] at present
    contradiction
  | some z =>
    have selected : lookup G (comp x,ri x)=some z := read.trans h
    have val : atBox (comp x,ri x)=z := by simp [pick,selected]
    exact ⟨(active G _ _).mpr ⟨bound,Option.isSome_iff_exists.mpr ⟨z,selected⟩⟩,val ▸ List.le_of_mem_argmax (f:=fun y : Fin Q => (win y).endRank) present h⟩

def ticks (step : ℝ≥0) : Nat → ℝ≥0 → List ℝ≥0
  | 0,_ => []
  | n+1,t => t::ticks step n (t+step)

theorem ticks_length (step : ℝ≥0) (n : Nat) (t : ℝ≥0) : (ticks step n t).length=n := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih => simp [ticks,ih]

theorem tick_at (step : ℝ≥0) (n j : Nat) (t : ℝ≥0) (h : j<n) : (ticks step n t)[j]'(by rw [ticks_length]; exact h)=t+j*step := by
  induction n generalizing j t with
  | zero => omega
  | succ n ih =>
    cases j with
    | zero => simp [ticks]
    | succ j =>
      simp only [ticks,List.getElem_cons_succ,ih j (t+step) (by omega),Nat.cast_add,Nat.cast_one,add_mul,one_mul]
      ac_rfl

def clocks :=
  let names := allKeys
  let winners := atBox
  let w := NativeBranchWindows.windows G
  names.map (fun b => let x := winners b
                      let e := w.get x
                      (b,ticks e.low (32*2^(e.endRank-e.lowRank)+1) 0))

theorem slots : ((clocks G).map (fun e => e.2.length)).sum≤321*Q := by
  let bs := (allKeys).toFinset
  have count := NativeBranchPayments.calendar_slots G bs atBox
    (fun b h => located G (List.mem_toFinset.mp h))
  have injection : Set.InjOn atBox (↑bs) := by
    intro a ha b hb eq
    have ap := located G (List.mem_toFinset.mp ha)
    have bp := located G (List.mem_toFinset.mp hb)
    exact Prod.ext (ap.1.symm.trans ((congrArg comp eq).trans bp.1)) (ap.2.1.symm.trans ((congrArg ri eq).trans bp.2.1))
  have sites := Finset.card_le_card_of_injOn atBox (t:=Finset.univ) (fun _ _ => Finset.mem_univ _) injection
  simp only [Finset.card_univ,Fintype.card_fin] at sites
  have total : ((clocks G).map (fun e => e.2.length)).sum = ∑b∈bs,sizeAt (atBox b) := by
    rw [List.sum_toFinset _ (unique G)]
    simp only [clocks,List.map_map,Function.comp_def,ticks_length,NativeBranchPayments.count]
  rw [total]
  omega

end UndirectedSSSP.NativeBranchBoxes
