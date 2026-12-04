import NativeCappedFenceFrames
import NativeCappedProgramRanges

/-! Interpret each persistent saved program as its ordered list of
live cold ranges. The proof retains the true child ordinal of every
hot memo and checks that its nested fences lie within that child. -/

noncomputable section
namespace UndirectedSSSP.NativeCappedFenceCache

open scoped NNReal
open NativeColdProgram (Program Group Saved Local fresh)
open NativeColdOrder (Item)
open NativeColdIntervals (Range Within)
open NativeColdPivot (Directory)
open NativeClockGaps (Anchors)
open NativeCappedPartitionStep (Idle)
open NativeCappedFenceSweep (Needs Following Inside area allowed leases)
open NativeCappedFenceFrames (Ready)
open NativeSplitBlocks (Index)
open OriginalOutput (Graph)
variable {A V I : Type} {G : Graph V ℝ≥0 I} {pts : Anchors A V}

structure Data (h : Nat) where
  static : Prop
  ranges : List (Range h)

def Data.Current (d : Data h) (scope : Range h) (cuts : Index h → Prop) :=
  d.static ∧ ∀r∈d.ranges,Within scope r ∧ Idle cuts r

def flat (d : Directory h m) (need : Needs h m M) (scope : Range h) (xs : List (Item M h m)) : Data h where
  static := xs.Pairwise (fun p q => Following (area d p) (area d q)) ∧
    (∀p∈xs,Inside scope.first.val (scope.last.val+1) (area d p)) ∧
    ∀p∈xs,allowed need p ∧ ∀u∈leases need p,Within (area d p) u
  ranges := xs.flatMap (leases need)

theorem flattened (d : Directory h m) (need : Needs h m M) (scope : Range h) (xs : List (Item M h m)) (cuts : Index h → Prop) :
    (flat d need scope xs).Current scope cuts ↔ Ready d need scope xs cuts := by
  constructor
  · rintro ⟨⟨sort,box,well⟩,active⟩
    refine ⟨sort,box,?_⟩
    intro p hp
    exact ⟨(well p hp).1,fun u hu => ⟨(well p hp).2 u hu,(active u (List.mem_flatMap.mpr ⟨p,hp,hu⟩)).2⟩⟩
  · intro ready
    refine ⟨⟨ready.ordered,ready.inside,fun p hp => ⟨(ready.good p hp).1,fun r hr => ((ready.good p hp).2 r hr).1⟩⟩,?_⟩
    intro r seen
    obtain ⟨p,hp,hr⟩ := List.mem_flatMap.mp seen
    obtain ⟨inside,idle⟩ := (ready.good p hp).2 r hr
    have bounded := ready.inside p hp
    exact ⟨⟨bounded.1.trans inside.1,inside.2.trans (Nat.le_of_lt_succ bounded.2)⟩,idle⟩

abbrev Memo (group : Group G pts h (Program G pts h k) t) := (i : Fin (group.count+1)) × Saved k (group.child i)

def nested (group : Group G pts h (Program G pts h k) t) (sub : ∀i,Saved k (group.child i) → Data h) : Needs h group.count (Memo group) where
  ranges _ resident := (sub resident.1 resident.2).ranges
  valid i resident := resident.1=i ∧ (sub resident.1 resident.2).static

def data : (k : Nat) → {t : MarkTree.Tree ℝ} → (p : Program G pts h k t) → Saved k p → Data h
  | 0,_,_,_ => ⟨True,[]⟩
  | _+1,_,.inl _,_ => ⟨True,[]⟩
  | k+1,_,.inr g,mem => flat g.directory (nested g (fun i => data k (g.child i))) g.range mem.items

theorem hot (g : Group G pts h (Program G pts h k) t) (i : Fin (g.count+1)) (resident : Memo g) (cuts : Index h → Prop) :
    NativeCappedFenceSweep.Good g.directory (nested g (fun i => data k (g.child i))) cuts (.hot i resident) ↔
    resident.1=i ∧ (data k (g.child resident.1) resident.2).Current (g.directory.bounds.get i) cuts := by
  exact ⟨fun ⟨⟨id,static⟩,live⟩ => ⟨id,static,live⟩,fun ⟨id,static,live⟩ => ⟨⟨id,static⟩,live⟩⟩

theorem initial (k : Nat) {t : MarkTree.Tree ℝ} (p : Program G pts h k t) (scope : Range h)
    (matching : NativeCappedProgramRanges.Matches k p scope) (z : ℝ) {cuts : Index h → Prop} (idle : Idle cuts scope) :
    (data k p (fresh k p z)).Current scope cuts := by
  cases k with
  | zero => exact ⟨trivial,by simp [data]⟩
  | succ k =>
    cases p with
    | inl => exact ⟨trivial,by simp [data]⟩
    | inr g =>
      obtain ⟨rfl,_⟩ := matching
      apply (flattened g.directory _ g.range _ cuts).mpr
      refine ⟨by simp [fresh],?_,?_⟩
      · intro p mem;obtain rfl := List.mem_singleton.mp mem;exact ⟨le_rfl,Nat.lt_succ_self _⟩
      · intro p mem;obtain rfl := List.mem_singleton.mp mem;exact (NativeCappedFenceSweep.cold ..).mpr idle

end UndirectedSSSP.NativeCappedFenceCache
