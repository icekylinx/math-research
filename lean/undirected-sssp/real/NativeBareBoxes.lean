import NativeBarePayments
import Mathlib.Data.List.MinMax

/-! Bucket the positive fine sites by comparison component and integer
width rank, retaining a real maximum-horizon witness at each occupied
slot. No comparison sorting is used. Materialize every tick to the
padded endpoint by successive additions in the common scale 32. -/
noncomputable section
namespace UndirectedSSSP.NativeBareBoxes

open scoped NNReal BigOperators
variable {n m k : Nat} {s : Fin n} {es : OriginalMarks.Original n m}
    {p : OriginalMarks.Prepared es s k} {g : HardeningPipeline.Geometry es p}
    {included : ∀ v,OriginalMarks.selected p v=true → g.stage.hard.get v=true}
variable (out : ReferencePivots.Result g included) (eta : ℝ≥0) (positive : ∀ i,0<(es i).cost) (limit : Nat) (nonzero : 0<limit)
set_option quotPrecheck false
local notation "F" => ReferenceFineScales.fine out eta positive limit nonzero
local notation "Q" => (ReferenceFinePhysical.index out eta positive limit nonzero).size
local notation "src" => (F).host 0
local notation "E" => NativeBareMetrics.rows out eta positive limit nonzero
local notation "flags" => NativeBareComponents.flags out eta positive limit nonzero
local notation "rad" => NativeBarePriceEdges.radius out eta positive limit nonzero
local notation "comp" => NativeBareComponents.comparisonAt out eta positive limit nonzero
local notation "parts" => NativeBareComponents.comparison out eta positive limit nonzero
local notation "Block" => NativeBareTables.Block out eta positive limit nonzero
local notation "win" => (NativeBareWindows.windows out eta positive limit nonzero).get
local notation "ri" => NativeBareRanks.rIndex out eta positive limit nonzero
local notation "li" => NativeBareRanks.lIndex out eta positive limit nonzero
local notation "groups" => NativeBareComponents.groups (E) flags
local notation "levels" => NativeBareRankScan.levels out eta positive limit nonzero
local notation "data" => NativeBarePriceEdges.data out eta positive limit nonzero
local notation "sizeAt" => NativeBarePayments.count out eta positive limit nonzero

def space (c : Block) := 5*((groups).get c).length+1
local notation "width" => space out eta positive limit nonzero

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
    x∈(members out eta positive limit nonzero c).get j ↔ comp x=c ∧ 0<rad x ∧ ri x=j.val := by
  change x∈(BusinessIndex.bucketed (address out eta positive limit nonzero c) ((groups).get c)).get j ↔ _
  have member : x∈(groups).get c ↔ comp x=c := NativeBareComponents.group_at (E) flags c x
  rw [BusinessIndex.bucketed_at,List.mem_filter,member,decide_eq_true_eq]
  change comp x=c ∧ address out eta positive limit nonzero c x=some j ↔ _
  refine and_congr_right (fun atC => ?_)
  by_cases zero : rad x=0
  · rw [address,ite_eq_left (show ((data).get x).radius=0 from zero),zero]
    simp
  · have positiveX : 0<rad x := lt_of_le_of_ne zero_le (Ne.symm zero)
    have count := NativeBareRanks.indices out eta positive limit nonzero x positiveX
    rw [NativeBareRanks.table_size,atC] at count
    have fit := (NativeBareRanks.length_places out eta positive limit nonzero x positiveX).1.trans ((Nat.le_succ _).trans count)
    rw [address,ite_eq_right (show ((data).get x).radius≠0 from zero),Option.some.injEq,Fin.ext_iff]
    change min ((levels).get x) (5*((groups).get c).length)=j.val ↔ 0<rad x ∧ ri x=j.val
    rw [NativeBareRankScan.level,Nat.min_eq_left fit,and_iff_right positiveX]

def directory : Vector (Array (Option (Fin Q))) (parts).1 :=
  let w := NativeBareWindows.windows out eta positive limit nonzero
  let lists := members out eta positive limit nonzero
  Vector.ofFn (fun c : Block => ((lists c).map (fun xs => xs.argmax (fun x => (w.get x).endRank))).toArray)
local notation "table" => directory out eta positive limit nonzero

def lookup (key : Block × Nat) := (((table).get key.1)[key.2]?).join

theorem lookup_at (c : Block) (j : Fin (width c)) : lookup out eta positive limit nonzero (c,j.val)=
    ((members out eta positive limit nonzero c).get j).argmax (fun x => (win x).endRank) := by
  have inner : (table).get c=(((members out eta positive limit nonzero c).map (fun xs => xs.argmax (fun x => (win x).endRank))).toArray) := Vector.getElem_ofFn c.isLt
  unfold lookup
  change ((table).get c)[j.val]?.join=_
  rw [inner,Array.getElem?_eq_getElem (by simpa only [Vector.size_toArray] using j.isLt)]
  change (((members out eta positive limit nonzero c).map _).get j)=_
  exact Vector.getElem_map _ j.isLt

def live (c : Block) := (List.range (width c)).filter (fun i => (lookup out eta positive limit nonzero (c,i)).isSome)

def keys := (List.finRange (parts).1).flatMap (fun c => (live out eta positive limit nonzero c).map (Prod.mk c))
local notation "allKeys" => keys out eta positive limit nonzero

theorem active (c : Block) (i : Nat) : (c,i)∈allKeys ↔ i<width c ∧ (lookup out eta positive limit nonzero (c,i)).isSome := by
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

def pick (key : Block × Nat) := (lookup out eta positive limit nonzero key).getD src
local notation "atBox" => pick out eta positive limit nonzero

theorem located {b : Block × Nat} (named : b∈allKeys) : comp (atBox b)=b.1 ∧ ri (atBox b)=b.2 ∧ 0<rad (atBox b) := by
  obtain ⟨c,i⟩ := b
  obtain ⟨bounded,has⟩ := (active out eta positive limit nonzero c i).mp named
  let j : Fin (width c) := ⟨i,bounded⟩
  have entry := lookup_at out eta positive limit nonzero c j
  obtain ⟨x,eq⟩ := Option.isSome_iff_exists.mp has
  have read : atBox (c,i)=x := by simp only [pick,eq,Option.getD_some]
  rw [read]
  have source : x∈((members out eta positive limit nonzero c).get j).argmax (fun z => (win z).endRank) := entry.symm.trans eq
  obtain ⟨which,pos,atI⟩ := (grouped out eta positive limit nonzero c j x).mp (List.argmax_mem source)
  exact ⟨which,atI,pos⟩

theorem covers (x : Fin Q) (pos : 0<rad x) : (comp x,ri x)∈allKeys ∧ (win x).endRank≤(win (atBox (comp x,ri x))).endRank := by
  have last := NativeBareRanks.indices out eta positive limit nonzero x pos
  rw [NativeBareRanks.table_size] at last
  have bound : ri x<width (comp x) := Nat.lt_succ_of_le ((NativeBareRanks.length_places out eta positive limit nonzero x pos).1.trans ((Nat.le_succ _).trans last))
  let j : Fin (width (comp x)) := ⟨ri x,bound⟩
  have present := (grouped out eta positive limit nonzero (comp x) j x).mpr ⟨rfl,pos,rfl⟩
  have read := lookup_at out eta positive limit nonzero (comp x) j
  let find := ((members out eta positive limit nonzero (comp x)).get j).argmax (fun z => (win z).endRank)
  cases h : find with
  | none =>
    have gone := List.argmax_eq_none.mp h
    rw [gone] at present
    contradiction
  | some z =>
    have selected : lookup out eta positive limit nonzero (comp x,ri x)=some z := read.trans h
    have val : atBox (comp x,ri x)=z := by simp [pick,selected]
    exact ⟨(active out eta positive limit nonzero _ _).mpr ⟨bound,Option.isSome_iff_exists.mpr ⟨z,selected⟩⟩,val ▸ List.le_of_mem_argmax (f:=fun y : Fin Q => (win y).endRank) present h⟩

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
  let w := NativeBareWindows.windows out eta positive limit nonzero
  names.map (fun b => let x := winners b
                      let e := w.get x
                      (b,ticks e.low (32*2^(e.endRank-e.lowRank)+1) 0))

theorem slots : ((clocks out eta positive limit nonzero).map (fun e => e.2.length)).sum≤321*Q := by
  let bs := (allKeys).toFinset
  have count := NativeBarePayments.calendar_slots out eta positive limit nonzero bs atBox
    (fun b h => located out eta positive limit nonzero (List.mem_toFinset.mp h))
  have injection : Set.InjOn atBox (↑bs) := by
    intro a ha b hb eq
    have ap := located out eta positive limit nonzero (List.mem_toFinset.mp ha)
    have bp := located out eta positive limit nonzero (List.mem_toFinset.mp hb)
    exact Prod.ext (ap.1.symm.trans ((congrArg comp eq).trans bp.1)) (ap.2.1.symm.trans ((congrArg ri eq).trans bp.2.1))
  have sites := Finset.card_le_card_of_injOn atBox (t:=Finset.univ) (fun _ _ => Finset.mem_univ _) injection
  simp only [Finset.card_univ,Fintype.card_fin] at sites
  have total : ((clocks out eta positive limit nonzero).map (fun e => e.2.length)).sum = ∑b∈bs,sizeAt (atBox b) := by
    rw [List.sum_toFinset _ (unique out eta positive limit nonzero)]
    simp only [clocks,List.map_map,Function.comp_def,ticks_length,NativeBarePayments.count]
  rw [total]
  omega

end UndirectedSSSP.NativeBareBoxes
