import NativeCappedMetricPivot
import NativeCappedLicensedFrames
import NativeCappedFenceCache

/-! A saved group's cursor retains its measured physical cap. A fresh
group retains a genuine pivot witness and its one isolated cold range.
All nested residents carry the same data in the real saved-item list. -/

noncomputable section
namespace UndirectedSSSP.NativeCappedMetricCache

open scoped NNReal
open NativeColdProgram (Program Group Saved fresh)
open NativeColdIntervals (Range)
open NativeClockGaps (Anchors)
open NativeCappedShape (Own embed)
open NativeCappedFenceCache (Data flat nested)
open NativeCappedFenceSweep (Good)
open NativeCappedPartitionStep (Idle)
open NativeCappedProgramRanges (Matches)
open NativeSplitBlocks (Index)
open NativeColdOrder (Item)
open MarkTree (Site)
open OriginalOutput (Graph)
variable {A V I : Type} {G : Graph V ℝ≥0 I} {pts : Anchors A V}
variable (price : A → ℝ)

def Seed {t : MarkTree.Tree ℝ} (name : Site t → Option A) (z : ℝ) := ∃a,Own name a ∧ price a≤z
def Cover {t : MarkTree.Tree ℝ} (name : Site t → Option A) (z : ℝ) := ∀a,Own name a → price a≤z

def entry (g : Group G pts h (Program G pts h k) t) (name : Site t → Option A) (mem : Saved (k+1) (Sum.inr g)) : Prop :=
  match mem.cursor with
  | none => Seed price name mem.first ∧ mem.items=[.cold g.range]
  | some old => Cover price name old.cap

def data : (k : Nat) → {t : MarkTree.Tree ℝ} → (p : Program G pts h k t) → (Site t → Option A) → Saved k p → Data h
  | 0,_,_,_,_ => ⟨True,[]⟩
  | _+1,_,.inl _,_,_ => ⟨True,[]⟩
  | k+1,_,.inr g,name,mem =>
    let sub := nested g (fun i => data k (g.child i) (name ∘ embed (g.route i)))
    let tree := flat g.directory sub g.range mem.items
    ⟨entry price g name mem ∧ tree.static,tree.ranges⟩

theorem group (g : Group G pts h (Program G pts h k) t) (name : Site t → Option A) (mem : Saved (k+1) (Sum.inr g)) (mask : Index h → Prop) :
    (data price (k+1) (Sum.inr g) name mem).Current g.range mask ↔ entry price g name mem ∧
      NativeCappedFenceFrames.Ready g.directory (nested g (fun i => data price k (g.child i) (name ∘ embed (g.route i)))) g.range mem.items mask := by
  rw [←NativeCappedFenceCache.flattened]
  exact ⟨fun ⟨⟨e,s⟩,r⟩ => ⟨e,s,r⟩,fun ⟨e,s,r⟩ => ⟨⟨e,s⟩,r⟩⟩

theorem first (k : Nat) {t} (p : Program G pts h k t) (name : Site t → Option A) (zone : Range h) (z : ℝ) (yes : Seed price name z)
    (fits : Matches k p zone) {mask : Index h → Prop} (idle : Idle mask zone) : (data price k p name (fresh k p z)).Current zone mask := by
  cases k with
  | zero => exact ⟨trivial,by simp [data]⟩
  | succ k =>
    cases p with
    | inl => exact ⟨trivial,by simp [data]⟩
    | inr g =>
      obtain ⟨rfl,_⟩ := fits
      apply (group ..).mpr
      refine ⟨⟨yes,rfl⟩,by simp [fresh],?_,?_⟩
      · intro p mem;obtain rfl := List.mem_singleton.mp mem;exact ⟨le_rfl,Nat.lt_succ_self _⟩
      · intro p mem;obtain rfl := List.mem_singleton.mp mem;exact (NativeCappedFenceSweep.cold ..).mpr idle

theorem child (g : Group G pts h (Program G pts h k) t) (name : Site t → Option A) (i : Fin (g.count+1))
    (memo : NativeCappedFenceCache.Memo g) (mask : Index h → Prop) :
    Good g.directory (nested g (fun i => data price k (g.child i) (name ∘ embed (g.route i)))) mask (.hot i memo) ↔
      memo.1=i ∧ (data price k (g.child memo.1) (name ∘ embed (g.route memo.1)) memo.2).Current (g.directory.bounds.get i) mask :=
  ⟨fun ⟨⟨e,s⟩,r⟩ => ⟨e,s,r⟩,fun ⟨e,s,r⟩ => ⟨⟨e,s⟩,r⟩⟩

end UndirectedSSSP.NativeCappedMetricCache
