import NativeBranchBoxes
import NativeDyadicTicks


/-! The actual ticks and zero barriers of the rooted fine quotient.
Each tick carries bounded integer sort keys and its scaled real time.
Two bounded integer passes order all ticks; one stable component bucket
gives every component its chronological list without real sorting. -/
noncomputable section
namespace UndirectedSSSP.NativeBranchAgenda

open scoped NNReal BigOperators
variable {nv ne branchBound : Nat} (G : NativeBranchCalendarGeometry.Geometry nv ne branchBound)
set_option quotPrecheck false
local notation "Q" => nv
local notation "E" => G.edges
local notation "flags" => NativeBranchComponents.flags G
local notation "rad" => NativeBranchCalendarGeometry.radius G
local notation "comp" => NativeBranchComponents.comparisonAt G
local notation "parts" => NativeBranchComponents.comparison G
local notation "Block" => NativeBranchTables.Block G
local notation "base" => NativeBranchTables.base G
local notation "win" => (NativeBranchWindows.windows G).get
local notation "ri" => NativeBranchRanks.rIndex G
local notation "li" => NativeBranchRanks.lIndex G
local notation "groups" => NativeBareComponents.groups (E) flags
local notation "boxes" => NativeBranchBoxes.keys G
local notation "box" => NativeBranchBoxes.pick G
local notation "times" => NativeBranchBoxes.clocks G
local notation "ticks" => NativeBranchBoxes.ticks
local notation "count" => NativeBranchPayments.count G

structure Row (c z : Nat) where
  part : Fin c
  position : NativeDyadicTicks.Tick (5*z) (321*z)
  time : ℝ≥0
deriving DecidableEq

def stamp {c : Nat} (z : Nat) (a : Fin c) (i j : Nat) (t : ℝ≥0) : Row c z :=
  ⟨a,⟨⟨min i (5*z),Nat.lt_succ_of_le (min_le_right _ _)⟩,
       ⟨min j (321*z),Nat.lt_succ_of_le (min_le_right _ _)⟩⟩,t⟩

def zero {c z : Nat} (a : Fin c) : Row c z := ⟨a,⟨0,0⟩,0⟩

def rows : List (Row (parts).1 Q) :=
  (List.finRange (parts).1).map zero ++ (times).flatMap (fun e =>
    e.2.zipIdx.map (fun ⟨t,j⟩ => stamp Q e.1.1 e.1.2 j t))
local notation "agenda" => rows G

theorem size : (agenda).length≤(parts).1+321*Q := by
  have same : (agenda).length=(parts).1+((times).map (fun e => e.2.length)).sum := by
    simp only [rows,List.length_append,List.length_map,List.length_finRange,List.length_flatMap,List.length_zipIdx]
  rw [same]
  exact Nat.add_le_add_left (NativeBranchBoxes.slots G) _

theorem zero_row (c : Block) : zero c∈agenda :=
  List.mem_append_left _ (List.mem_map.mpr ⟨c,FiniteMetric.member_range c,rfl⟩)

private theorem length_at {A : Type*} (l : List A) (f : A → Nat) {a} (h : a∈l) : f a≤(l.map f).sum := by
  induction l with
  | nil => contradiction
  | cons b bs ih =>
    simp only [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp h with eq|mem
    · rw [eq]; omega
    · exact (ih mem).trans (Nat.le_add_left _ _)

private theorem clock (b : Block × Nat) (present : b∈boxes) :
    (b,ticks (win (box b)).low (count (box b)) 0)∈times :=
  List.mem_map.mpr ⟨b,present,rfl⟩

theorem rank_bound {b : Block × Nat} (found : b∈boxes) : b.2≤5*Q := by
  have within := (NativeBranchBoxes.active G b.1 b.2).mp found
  change b.2<5*((groups).get b.1).length+1 ∧ _ at within
  have cap : ((groups).get b.1).length≤Q := by simpa using (NativeBareComponents.unique (E) flags b.1).length_le_card
  omega

theorem tick_bound {b : Block × Nat} (found : b∈boxes) : count (box b)≤321*Q := by
  have v := length_at (times) (fun e => e.2.length) (clock G b found)
  rw [NativeBranchBoxes.ticks_length] at v
  exact v.trans (NativeBranchBoxes.slots G)

theorem tick_row {b : Block × Nat} (found : b∈boxes) {j : Nat} (bound : j<count (box b)) :
    stamp Q b.1 b.2 j (j*(win (box b)).low)∈agenda := by
  apply List.mem_append_right
  apply List.mem_flatMap.mpr
  refine ⟨_,clock G b found,?_⟩
  apply List.mem_map.mpr
  refine ⟨(j*(win (box b)).low,j),?_,rfl⟩
  apply List.mk_mem_zipIdx_iff_getElem?.mpr
  have fit : j<(ticks (win (box b)).low (count (box b)) 0).length := by rwa [NativeBranchBoxes.ticks_length]
  rw [List.getElem?_eq_getElem fit,NativeBranchBoxes.tick_at _ _ _ _ bound,zero_add]

theorem physical {e : Row (parts).1 Q} (present : e∈agenda) :
    e.time=base e.part*(NativeDyadicTicks.value e.position : ℝ≥0) := by
  rcases List.mem_append.mp present with zs|cs
  · obtain ⟨v,_,rfl⟩ := List.mem_map.mp zs
    simp [zero,NativeDyadicTicks.value]
  obtain ⟨⟨b,ts⟩,old,eMem⟩ := List.mem_flatMap.mp cs
  obtain ⟨boxKey,found,eq⟩ := List.mem_map.mp old
  have id : boxKey=b := congrArg Prod.fst eq
  subst b
  have list : ticks (win (box boxKey)).low (count (box boxKey)) 0=ts := congrArg Prod.snd eq
  subst ts
  obtain ⟨⟨t,j⟩,inTicks,rfl⟩ := List.mem_map.mp eMem
  have le : j<count (box boxKey) := by
    have h := List.snd_lt_of_mem_zipIdx inTicks
    simpa only [Nat.add_zero,NativeBranchBoxes.ticks_length] using h
  have foundValue := List.mk_mem_zipIdx_iff_getElem?.mp inTicks
  rw [List.getElem?_eq_getElem (by rwa [NativeBranchBoxes.ticks_length]),NativeBranchBoxes.tick_at _ _ _ _ le,zero_add,Option.some.injEq] at foundValue
  obtain ⟨c,i,p⟩ := NativeBranchBoxes.located G found
  have width : (win (box boxKey)).low=base boxKey.1*2^boxKey.2 := by
    rw [NativeBranchWindows.numbered G p]
    change base (comp (box boxKey))*2^(ri (box boxKey))=_
    rw [c,i]
  subst t
  simp only [stamp,NativeDyadicTicks.value,Fin.val_mk,Nat.min_eq_left (rank_bound G found),
    Nat.min_eq_left (le.le.trans (tick_bound G found)),Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,width]
  ring

def ordered :=
  let events := agenda
  let sorted := NativeDyadicTicks.order Row.position events
  BusinessIndex.bucketed (fun r : Row (parts).1 Q => some r.part) sorted
local notation "chain" => (ordered G).get

theorem present (c : Block) (e : Row (parts).1 Q) : e∈chain c ↔ e∈agenda ∧ e.part=c := by
  change e∈(BusinessIndex.bucketed _ _).get c ↔ _
  rw [BusinessIndex.bucketed_at,List.mem_filter]
  simp only [Option.some.injEq,decide_eq_true_eq,(NativeDyadicTicks.perm Row.position (agenda)).mem_iff]

theorem chronological (c : Block) : (chain c).Pairwise (fun a b => a.time≤b.time) := by
  let seq := NativeDyadicTicks.order Row.position (agenda)
  have eq : chain c=seq.filter (fun r => decide (some r.part=some c)) := BusinessIndex.bucketed_at _ _ _
  have localOrder := (NativeDyadicTicks.sorted Row.position (agenda)).filter (fun r => decide (some r.part=some c))
  rw [eq]
  apply localOrder.imp_of_mem
  intro a b ha hb le
  rw [←eq] at ha hb
  obtain ⟨ap,ac⟩ := (present G c a).mp ha
  obtain ⟨bp,bc⟩ := (present G c b).mp hb
  rw [physical G ap,physical G bp,ac,bc]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast le) zero_le

end UndirectedSSSP.NativeBranchAgenda
