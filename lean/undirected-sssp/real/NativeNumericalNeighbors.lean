import NativeDiscoveryPackets
import NativeColdPhysical

/-! Issue adjacent child decreases using stored scalar differences.
The physical route certificate is erased from every numeric lookup.
The resulting offers equal the offers used by the capped interpreter
on the proof-carrying packet, including early-opened neighbours. -/
noncomputable section
namespace UndirectedSSSP.NativeNumericalNeighbors
open scoped NNReal
open NativeClockGaps (Anchors Leg)
open NativeClockMachine (Frame)
open NativeGapRelease (Children)
open NativeDiscoveryRoutes (Mark)
variable {A V J : Type*} {G : OriginalOutput.Graph V ℝ≥0 J} {pts : Anchors A V}

structure Numeric (A : Type*) (k : Nat) where
  names : Vector A (k+1)
  reserve : Vector ℝ (k+1)
  gap : Fin k→ℝ

def before (c : Numeric A k) : Fin (k+1)→Option (Fin (k+1)×ℝ) :=
  Fin.cases none (fun i => some (i.castSucc,c.gap i))
def after (c : Numeric A k) : Fin (k+1)→Option (Fin (k+1)×ℝ) :=
  Fin.lastCases none (fun i => some (i.succ,c.gap i))

def messages (c : Numeric A k) (f : Frame w) (opened : Vector Bool (k+1)) (i : Fin (k+1)) (z : ℝ) :=
  let free_ := fun p : Fin (k+1)×ℝ => !opened.get p.1
  if opened.get i then [] else
    (((before c i).filter free_).toList++((after c i).filter free_).toList).map
      (fun p => (⟨c.names.get p.1,z+c.reserve.get i+p.2,f.nominal+w⟩ : WindowExhaustion.Offer A))

variable (c : Children G pts k) (nums : Numeric A k) (names : nums.names=c.anchor) (reserve : nums.reserve=c.reserve)
variable (gap : ∀i, nums.gap i=(c.between i).cost)

def erase {i} (r : NativeGapRelease.Send c i) := (r.target,r.gap.cost)

include gap in
theorem left (i : Fin (k+1)) : before nums i=(NativeGapRelease.before c i).map (erase c) := by
  induction i using Fin.cases with
  | zero => rfl
  | succ i => simp only [before,NativeGapRelease.before,Fin.cases_succ,gap];rfl

include gap in
theorem right (i : Fin (k+1)) : after nums i=(NativeGapRelease.after c i).map (erase c) := by
  induction i using Fin.lastCases with
  | last => simp [after,NativeGapRelease.after]
  | cast i => simp only [after,NativeGapRelease.after,Fin.lastCases_castSucc,gap];rfl

private theorem filter {i} (r : Option (NativeGapRelease.Send c i)) (bits : Vector Bool (k+1)) :
    ((r.map (erase c)).filter (fun p => !bits.get p.1)).toList=
      ((NativeGapRelease.available c bits r).toList.map (erase c)) := by
  cases r with
  | none => rfl
  | some v =>
    by_cases used : bits.get v.target=true <;> simp [NativeGapRelease.available,Option.filter_some,erase,used]

include names reserve gap in
theorem actual (f : Frame w) (bits : Vector Bool (k+1)) (i : Fin (k+1)) (z : ℝ) :
    messages nums f bits i z=NativeColdPhysical.messages c f bits i z := by
  rw [messages,NativeColdPhysical.messages,NativeGapRelease.issued]
  split
  · rfl
  · rw [left c nums gap,right c nums gap,filter,filter,←List.map_append,List.map_map]
    simp only [Function.comp_def,erase,names,reserve]

variable (xs : List (Mark d A)) (size : xs.length=k+1) (credit : Fin d→ℝ≥0)
def record : Numeric A k :=
  let data := NativeDiscoveryPackets.data xs size
  ⟨data.map (fun q => q.2.1),data.map (fun q => (credit q.1:ℝ)),fun i =>
    ((data.get i.castSucc).2.2:ℝ)-(data.get i.succ).2.2⟩

theorem recorded (next : ∀a b,(a,b)∈xs.zip xs.tail → ∃e : Leg G pts a.2.1 b.2.1,e.cost=(a.2.2:ℝ)-(b.2.2:ℝ))
    (f : Frame w) (bits : Vector Bool (k+1)) (i : Fin (k+1)) (z : ℝ) :
    messages (record xs size credit) f bits i z=NativeColdPhysical.messages (NativeDiscoveryPackets.packet xs size credit next) f bits i z :=
  actual _ _ rfl rfl (fun t => (NativeDiscoveryPackets.quote xs size credit next t).symm) f bits i z

end UndirectedSSSP.NativeNumericalNeighbors
