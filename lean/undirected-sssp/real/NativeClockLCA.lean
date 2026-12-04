import NativeVirtualRosters
import NativeOldRegistration
import RMQSize

/-! A shared Euler depth index for the binary old clock tree. Leaves and
internal clock containers have separate visits. An indexed query returns
the old container itself and its cached clock unit. -/

namespace UndirectedSSSP.NativeClockLCA

open MarkTree (Site)
open AffordablePlacement (Container)
open NativeVirtualRosters (lca)
open RangeMin (Attains)

variable {g : MarkTree.Tree ℝ}

def size : MarkTree.Tree ℝ → Nat
  | .vertex _ => 1
  | .join l _ r => size l + size r + 3

@[simp] theorem size_pos (g : MarkTree.Tree ℝ) : 0 < size g := by cases g <;> simp [size]

theorem size_leaves (g : MarkTree.Tree ℝ) : size g + 3 = 4 * OrderedCuts.rank.lpack g := by
  induction g with
  | vertex => rfl
  | join l _ r il ir => simp only [size,OrderedCuts.rank.lpack,Nat.mul_add]; omega

def offset : {g : MarkTree.Tree ℝ} → Site g → Nat
  | _, .vertex _ => 0
  | _, .left x => 1 + offset x
  | .join l _ _, .right x => (size l + 2) + offset x

theorem offset_lt (x : Site g) : offset x < size g := by
  induction x with
  | vertex => exact Nat.zero_lt_one
  | left _ ih => simp only [offset,size]; omega
  | right _ ih => simp only [offset,size]; omega

abbrev Sample (α : Type*) := α × Int

/-- A root visit before, between and after the two complete child tours. -/
def visit {α : Type*} : (g : MarkTree.Tree ℝ) → (Container g → α) → Int → Nat → Sample α
  | .vertex _,tag,d,_ => (tag .here,d)
  | .join l _ r,tag,d,i =>
    if i = 0 then (tag .here,d)
    else if i ≤ size l then visit l (fun a => tag (.left a)) (d+1) (i-1)
    else if i = size l+1 then (tag .here,d)
    else if i < size l+2+size r then visit r (fun a => tag (.right a)) (d+1) (i-(size l+2))
    else (tag .here,d)

@[simp] theorem start {α : Type*} (g : MarkTree.Tree ℝ) (tag : Container g → α) (d : Int) :
    visit g tag d 0 = (tag .here,d) := by cases g <;> simp [visit]

theorem last {α : Type*} (g : MarkTree.Tree ℝ) (tag : Container g → α) (d : Int) :
    visit g tag d (size g-1) = (tag .here,d) := by
  cases g with
  | vertex => rfl
  | join l w r =>
    have := size_pos r
    rw [show size (.join l w r)-1 = size l+2+size r by simp only [size]; omega]
    simp [visit,show ¬ size l+2+size r ≤ size l by omega,show size l+2+size r ≠ size l+1 by omega]

private theorem left_get {α : Type*} {l r : MarkTree.Tree ℝ} {w : ℝ}
    (tag : Container (.join l w r) → α) (d : Int) {i : Nat} (inside : i < size l) :
    visit (.join l w r) tag d (1+i) = visit l (fun a => tag (.left a)) (d+1) i := by
  simp [visit,show 1+i ≤ size l by omega]

private theorem right_get {α : Type*} {l r : MarkTree.Tree ℝ} {w : ℝ}
    (tag : Container (.join l w r) → α) (d : Int) {i : Nat} (inside : i < size r) :
    visit (.join l w r) tag d (size l+2+i) = visit r (fun a => tag (.right a)) (d+1) i := by
  simp [visit,show ¬size l+2+i ≤ size l by omega,
    show size l+2+i ≠ size l+1 by omega,show size l+2+i < size l+2+size r by omega]

private theorem middle {α : Type*} {l r : MarkTree.Tree ℝ} {w : ℝ}
    (tag : Container (.join l w r) → α) (d : Int) :
    visit (.join l w r) tag d (size l+1) = (tag .here,d) := by simp [visit]

private theorem lowest {α : Type*} (g : MarkTree.Tree ℝ) (tag : Container g → α) (d : Int) (i : Nat) :
    d ≤ (visit g tag d i).2 ∧ ((visit g tag d i).2 ≤ d → (visit g tag d i).1 = tag .here) := by
  induction g generalizing i d with
  | vertex => exact ⟨le_rfl,fun _ => rfl⟩
  | join l w r il ir =>
    unfold visit
    split_ifs <;> first | exact ⟨le_rfl,fun _ => rfl⟩ |
      (have h := (il (fun a => tag (.left a)) (d+1) (i-1)).1; exact ⟨by omega,by omega⟩) |
      (have h := (ir (fun a => tag (.right a)) (d+1) (i-(size l+2))).1; exact ⟨by omega,by omega⟩)

private theorem translate {α : Type*} (big small : Nat → Sample α) (off limit : Nat)
    (read : ∀ j < limit, big (off+j) = small j) {x y z : Nat} (hx : x < limit) (hy : y < limit)
    (best : Attains (fun i => (big i).2) (min (off+x) (off+y)) (max (off+x) (off+y)+1) z) :
    ∃ j, big z = small j ∧ Attains (fun i => (small i).2) (min x y) (max x y+1) j := by
  obtain ⟨zl,zr,least⟩ := best
  let j := z-off
  have ok : j < limit := by dsimp [j]; omega
  have loc : off+j = z := by dsimp [j]; omega
  have hit := loc ▸ read j ok
  refine ⟨j,hit,by dsimp [j]; omega,by dsimp [j]; omega,?_⟩
  intro k lo hi
  have hk := read k (by omega)
  have lower := least (off+k) (by omega) (by omega)
  dsimp only at lower
  rwa [hit,hk] at lower

/-- Any attaining Euler-depth minimum returns the same physical LCA,
including queries with repeated or reversed endpoints. -/
theorem interval {α : Type*} (g : MarkTree.Tree ℝ) (tag : Container g → α) (d : Int) (x y : Site g)
    (z : Nat) (best : Attains (fun i => (visit g tag d i).2) (min (offset x) (offset y))
      (max (offset x) (offset y)+1) z) : (visit g tag d z).1 = tag (lca x y) := by
  induction g generalizing d z with
  | vertex => cases x; cases y; rfl
  | join l w r il ir =>
    have cross (a : Site l) (b : Site r)
        (pick : Attains (fun i => (visit (.join l w r) tag d i).2)
          (min (1+offset a) (size l+2+offset b)) (max (1+offset a) (size l+2+offset b)+1) z) :
        (visit (.join l w r) tag d z).1 = tag .here := by
      have left := offset_lt a
      have least := pick.2.2 (size l+1) (by omega) (by omega)
      dsimp only at least
      rw [middle] at least
      exact (lowest _ _ _ _).2 least
    cases x <;> cases y
    · rename_i a b
      obtain ⟨i,found,lower⟩ := translate _ _ 1 (size l) (fun _ h => left_get tag d h)
        (offset_lt a) (offset_lt b) best
      exact (congrArg Prod.fst found).trans (il _ _ a b i lower)
    · exact cross _ _ best
    · rename_i a b
      apply cross b a
      simpa only [offset,min_comm,max_comm] using best
    · rename_i a b
      obtain ⟨i,found,lower⟩ := translate _ _ (size l+2) (size r) (fun _ h => right_get tag d h)
        (offset_lt a) (offset_lt b) best
      exact (congrArg Prod.fst found).trans (ir _ _ a b i lower)

theorem unit_steps {α : Type*} (g : MarkTree.Tree ℝ) (tag : Container g → α) (d : Int) :
    SignBlocks.UnitSteps (fun i => (visit g tag d i).2) (size g) := by
  induction g generalizing d with
  | vertex => intro i hi; simp [size] at hi
  | join l w r il ir =>
    intro i hi
    have leftPos := size_pos l
    have rightPos := size_pos r
    change i+1 < size l+size r+3 at hi
    let walk := visit (.join l w r) tag d
    change (walk (i+1)).2 = (walk i).2+1 ∨ (walk (i+1)).2 = (walk i).2-1
    have L (j : Nat) (hj : j < size l) := left_get tag d hj
    have R (j : Nat) (hj : j < size r) := right_get tag d hj
    by_cases begin_ : i = 0
    · subst i
      left
      simpa [walk] using congrArg Prod.snd ((L 0 leftPos).trans (start ..))
    by_cases inside : i < size l
    · let j := i-1
      have now : 1+j = i := by dsimp [j]; omega
      have next : 1+(j+1) = i+1 := by omega
      have move := il (fun a => tag (.left a)) (d+1) j (by omega)
      dsimp only at move
      rw [← L j (by omega), ← L (j+1) (by omega),now,next] at move
      exact move
    by_cases leftEnd : i = size l
    · subst i
      have lastL := (L (size l-1) (by omega)).trans (last ..)
      rw [show 1+(size l-1) = size l by omega] at lastL
      right
      simp [walk,middle,lastL]
    by_cases center : i = size l+1
    · subst i
      left
      have beginR := (R 0 rightPos).trans (start ..)
      simpa [walk,middle] using congrArg Prod.snd beginR
    by_cases inner : i+1 < size l+2+size r
    · let j := i-(size l+2)
      have now : size l+2+j = i := by dsimp [j]; omega
      have next : size l+2+(j+1) = i+1 := by omega
      have move := ir (fun a => tag (.right a)) (d+1) j (by omega)
      dsimp only at move
      rw [← R j (by omega), ← R (j+1) (by omega),now,next] at move
      exact move
    · have endR := (R (size r-1) (by omega)).trans (last ..)
      rw [show size l+2+(size r-1) = i by omega] at endR
      have root := last (.join l w r) tag d
      rw [show size (.join l w r)-1 = i+1 by simp only [size]; omega] at root
      right
      simp [walk,root,endR]


/-- Cache this offset when the leaf handle is installed. -/
theorem offset_before (x y : Site g) : offset x ≤ offset y ↔ BarrierOrder.Before x y := by
  induction g with
  | vertex => cases x; cases y; simp [offset,BarrierOrder.Before]
  | join l w r il ir =>
    cases x <;> cases y
    · simpa only [offset,Nat.add_le_add_iff_left,BarrierOrder.Before] using il _ _
    · rename_i a b
      have := offset_lt a
      simp only [offset,BarrierOrder.Before,iff_true]
      omega
    · rename_i a b
      have := offset_lt b
      simp only [offset,BarrierOrder.Before,iff_false]
      omega
    · simpa only [offset,Nat.add_le_add_iff_left,BarrierOrder.Before] using ir _ _

private def entries {α : Type*} : (g : MarkTree.Tree ℝ) → (Container g → α) → Int → List (Sample α)
  | .vertex _,tag,d => [(tag .here,d)]
  | .join l _ r,tag,d =>
    (tag .here,d) :: (entries l (fun a => tag (.left a)) (d+1) ++
      (tag .here,d) :: (entries r (fun a => tag (.right a)) (d+1) ++ [(tag .here,d)]))

private theorem length {α : Type*} (g : MarkTree.Tree ℝ) (tag : Container g → α) (d : Int) :
    (entries g tag d).length = size g := by
  induction g generalizing d with
  | vertex => rfl
  | join l w r il ir => simp [entries,size,il,ir]; omega

private theorem entries_get {α : Type*} (g : MarkTree.Tree ℝ) (tag : Container g → α) (d : Int)
    (i : Nat) (bound : i < size g) :
    (entries g tag d)[i]'(by rwa [length]) = visit g tag d i := by
  induction g generalizing d i with
  | vertex => have eq : i = 0 := by simpa [size] using bound
              subst i; rfl
  | join l w r il ir =>
    change i < size l+size r+3 at bound
    cases i with
    | zero => simp [entries]
    | succ j =>
      simp only [entries,List.getElem_cons_succ]
      by_cases left : j < size l
      · rw [List.getElem_append_left (by simpa [length] using left), il _ _ j left]
        exact (left_get tag d left).symm.trans (by rw [Nat.add_comm 1 j])
      · rw [List.getElem_append_right (by simp [length]; omega)]
        simp only [length]
        by_cases same : j = size l
        · subst j
          simp [middle]
        · let k := j-(size l+1)
          have shift : j-size l = k+1 := by dsimp [k]; omega
          simp only [shift,List.getElem_cons_succ]
          by_cases right : k < size r
          · rw [List.getElem_append_left (by simpa [length] using right), ir _ _ k right]
            have eq : size l+2+k = j+1 := by dsimp [k]; omega
            exact eq ▸ (right_get tag d right).symm
          · rw [List.getElem_append_right (by simp [length]; omega)]
            have endAt : k = size r := by dsimp [k] at *; omega
            simp only [length,endAt,Nat.sub_self,List.getElem_cons_zero]
            have endPos : size (.join l w r)-1 = j+1 := by simp only [size]; dsimp [k] at *; omega
            exact endPos ▸ (last (.join l w r) tag d).symm

/-- Difference-list tour. The unit is read at the current node, and each
node contributes its tag before the recursive traversal returns. -/
private def emit {α : Type*} : (t : MarkTree.Tree ℝ) → (Container t → α) → Int →
    List (Sample (α × ℝ)) → List (Sample (α × ℝ))
  | .vertex _,tag,d,tail => ((tag .here,0),d) :: tail
  | .join l w r,tag,d,tail =>
    let here := ((tag .here,w),d)
    here :: emit l (fun a => tag (.left a)) (d+1)
      (here :: emit r (fun a => tag (.right a)) (d+1) (here :: tail))

private theorem emit_exact {α : Type*} (g : MarkTree.Tree ℝ) (tag : Container g → α) (d : Int)
    (tail : List (Sample (α × ℝ))) :
    emit g tag d tail = entries g (fun a => (tag a,a.height)) d ++ tail := by
  induction g generalizing d tail with
  | vertex => rfl
  | join l w r il ir =>
    simp [emit,entries,il,ir,Container.height,BarrierOrder.unit,List.append_assoc]

abbrev Record (g : MarkTree.Tree ℝ) := Sample (Container g × ℝ)

private def array (g : MarkTree.Tree ℝ) := (emit g id 0 []).toArray

private theorem array_size (g : MarkTree.Tree ℝ) : (array g).size = size g := by
  simp [array,emit_exact,length]

private def read (samples : Array (Record g)) (i : Nat) : Record g :=
  samples[i]?.getD ((.here,BarrierOrder.unit g),0)

private theorem array_read (i : Nat) (ok : i < size g) :
    read (array g) i = visit g (fun a => (a,a.height)) 0 i := by
  have fits : i < (array g).size := by rwa [array_size]
  simp only [read,Array.getElem?_eq_getElem fits,Option.getD_some]
  simpa only [array,emit_exact,List.append_nil,List.getElem_toArray,id] using
    entries_get g (fun a => (a,a.height)) 0 i ok

private def depth (samples : Array (Record g)) (i : Nat) := (read samples i).2

structure Index (g : MarkTree.Tree ℝ) where
  samples : Array (Record g)
  ranges : EulerRMQ.Index samples.size (RMQSize.size samples.size)

def prepare (g : MarkTree.Tree ℝ) : Index g :=
  let data := array g
  ⟨data,EulerRMQ.build (depth data) data.size (RMQSize.size data.size)⟩

def query (idx : Index g) (i j : Nat) : Container g × ℝ :=
  (read idx.samples (EulerRMQ.query (depth idx.samples) idx.ranges (min i j) (max i j))).1

theorem query_correct (x y : Site g) :
    query (prepare g) (offset x) (offset y) = (lca x y,(lca x y).height) := by
  let data := array g
  let lo := min (offset x) (offset y)
  let hi := max (offset x) (offset y)
  have ds : data.size = size g := array_size g
  have valid : hi < data.size := by rw [ds]; exact max_lt (offset_lt x) (offset_lt y)
  have move : SignBlocks.UnitSteps (depth data) data.size := by
    intro i h
    have h' : i+1 < size g := ds ▸ h
    simpa only [depth,data,array_read i (by omega : i < size g),array_read (i+1) h'] using
      (unit_steps g (fun a => (a,a.height)) 0 i h')
  let z := EulerRMQ.query (depth data) (EulerRMQ.build (depth data) data.size (RMQSize.size data.size)) lo hi
  have best : Attains (depth data) lo (hi+1) z :=
    (RMQSize.index _ _ _ _ move ((min_le_left ..).trans (le_max_left ..)) valid).1
  have fits : z < size g := by have := best.2.1; omega
  have result := interval g (fun a => (a,a.height)) 0 x y z
  change (read data z).1 = _
  rw [array_read z fits]
  apply result
  refine ⟨best.1,best.2.1,fun i hl hr => ?_⟩
  have ok : i < size g := by change i < hi+1 at hr; omega
  simpa only [depth,data,array_read z fits,array_read i ok] using best.2.2 i hl hr

/-- For s leaves the tour has 4s−3 entries, and the shared RMQ tables
use at most 160s cells. -/
theorem index_size (g : MarkTree.Tree ℝ) :
    (prepare g).samples.size+3 = 4*OrderedCuts.rank.lpack g ∧
      RMQSize.setupCells (prepare g).samples.size ≤ 160*OrderedCuts.rank.lpack g := by
  change (array g).size+3 = _ ∧ RMQSize.setupCells (array g).size ≤ _
  rw [array_size]
  have count := size_leaves g
  have bound := RMQSize.linear (size g)
  omega

/-- Numeric Euler slot selected by the same shared range-minimum tables as query. -/
def sampleIndex (idx : Index g) (i j : Nat) : Nat :=
  EulerRMQ.query (depth idx.samples) idx.ranges (min i j) (max i j)

theorem sample_min (x y : Site g) :
    Attains (fun i => (visit g (fun a => (a,a.height)) 0 i).2)
      (min (offset x) (offset y)) (max (offset x) (offset y)+1)
      (sampleIndex (prepare g) (offset x) (offset y)) := by
  let data := array g
  let lo := min (offset x) (offset y)
  let hi := max (offset x) (offset y)
  have ds : data.size=size g := array_size g
  have valid : hi<data.size := ds ▸ max_lt (offset_lt x) (offset_lt y)
  have steps : SignBlocks.UnitSteps (depth data) data.size := by
    intro i h
    have h' : i+1 < size g := ds ▸ h
    simpa only [depth,data,array_read i (by omega : i < size g),array_read (i+1) h'] using
      unit_steps g (fun a => (a,a.height)) 0 i h'
  let z := sampleIndex (prepare g) (offset x) (offset y)
  have best : Attains (depth data) lo (hi+1) z :=
    (RMQSize.index _ _ _ _ steps ((min_le_left ..).trans (le_max_left ..)) valid).1
  have fits : z < size g := by have := best.2.1; omega
  refine ⟨best.1,best.2.1,fun i hl hr => ?_⟩
  have ok : i < size g := by change i<hi+1 at hr; omega
  simpa only [depth,data,array_read z fits,array_read i ok] using best.2.2 i hl hr

end UndirectedSSSP.NativeClockLCA
