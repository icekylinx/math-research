import NativeSoftBodyLaneInputs
import NativeMemorySparsePlan

/-! Integer inputs of the final lane encoder. A fixed leaf uses its cached
entry plus one. Moving to a selected virtual node reads that node's cached
entry or exit directly from the affordable-ancestor table. -/
noncomputable section
namespace UndirectedSSSP.NativeSoftBodyPlacementWords
open NativePhysicalExtremes (Position fixed extreme)
open AffordablePlacement (Container front rear oldSlot)
open NativeSoftBodyLaneInputs (direction)
open NativeMemorySparseBody (Body)
open NativeMemorySparseIndex (Cached)
open NativeVirtualParents (Times)
open NativeCappedForest (ClockTree)
open BarrierOrder (HeightOrdered)
open MarkTree (Site)

structure Words where
  tick : Nat
  move : Option Bool

def Words.ofPosition (p : Position t) : Words := ⟨p.tick,direction p⟩

private theorem fixed_bits (x : Site t) : Words.ofPosition (fixed x)=⟨front (Container.leaf x)+1,none⟩ := by
  have dir : direction (fixed x)=none := by induction x with | vertex => rfl | left _ ih | right _ ih => exact ih
  have previous : oldSlot x=front (Container.leaf x)+1 := by
    clear dir
    induction x with
    | vertex => rfl
    | left _ ih => simp only [oldSlot,Container.leaf,front,ih]
    | right _ ih => simp only [oldSlot,Container.leaf,front,ih];omega
  simp [Words.ofPosition,(NativePhysicalExtremes.fixed_coords x).2,dir,previous]

private theorem moved_bits (k : Bool) (c : Container t) (x : Site t) (inside : c.Holds x) :
    Words.ofPosition (extreme k c x inside)=⟨if k then front c else rear c,some k⟩ := by
  have dir : direction (extreme k c x inside)=some k := by
    induction c with
    | here => cases k <;> rfl
    | left c ih => cases x with | left x => exact ih x inside | right => contradiction
    | right c ih => cases x with | right x => exact ih x inside | left => contradiction
  simp [Words.ofPosition,(NativePhysicalExtremes.extreme_coords k c x inside).2,dir]

private theorem leaf_exit (x : Site t) : rear (Container.leaf x)=front (Container.leaf x)+2 := by
  induction x with
  | vertex => rfl
  | left _ ih => simp only [Container.leaf,rear,front,ih]
  | right _ ih => simp only [Container.leaf,rear,front,ih];omega

def choose (first : Bool) (enter leave : Nat) : Words := ⟨if first then enter else leave,some first⟩

def selected (cache : Cached times nodes) (entry : Nat) (dir : Option Bool) (fee : ℝ) : Words :=
  match dir with
  | none => ⟨entry+1,none⟩
  | some first =>
    match (NativeMemoryOrdinalLookup.lookup cache.ordinals entry).1 with
    | none => ⟨entry+1,none⟩
    | some i => if 0≤fee then
        let answer := NativeMemoryAffordableIndex.query cache.data.ancestors fee i
        let node := cache.data.nodes.get answer.1
        choose first node.enter node.leave
      else choose first entry (entry+2)

theorem selected_exact {g : ClockTree} (times : Times g) (nodes : List (Container g)) (cache : Cached times nodes)
    (order : HeightOrdered g) (x : Site g) (entry : Nat) (stored : entry=front (Container.leaf x)) (dir : Option Bool) (fee : ℝ) :
    selected cache entry dir fee=Words.ofPosition (NativeMemorySparseIndex.query times nodes cache order x entry stored dir fee).position := by
  cases dir with
  | none => simp only [selected,NativeMemorySparseIndex.query,fixed_bits,stored]
  | some dir =>
    unfold NativeMemorySparseIndex.query
    dsimp only
    split
    · rename_i missing
      simp only [selected,missing,fixed_bits]
      rw [stored]
    · rename_i i hit
      simp only [selected,hit]
      by_cases paid : 0≤fee
      · simp only [paid,↓reduceIte,↓reduceDIte,NativeMemoryIndexedPlacement.read,moved_bits,choose,
          NativeVirtualParents.Node.enters,NativeVirtualParents.Node.leaves]
      · simp only [paid,↓reduceIte,↓reduceDIte,moved_bits,choose,stored,leaf_exit]

def atBody (body : Option (Body t)) (entry : Nat) (dir : Option Bool) (fee : ℝ) : Words :=
  match body with
  | none => ⟨entry+1,none⟩
  | some cache => selected cache.cache entry dir fee

theorem atBody_exact (body : Option (Body t)) (order : HeightOrdered t) (x : Site t) (entry : Nat)
    (stored : entry=front (Container.leaf x)) (dir : Option Bool) (fee : ℝ) :
    atBody body entry dir fee=Words.ofPosition (NativeMemorySparsePlan.target body order x entry stored dir fee).position := by
  cases body with
  | none => simp [atBody,NativeMemorySparsePlan.target,fixed_bits,stored]
  | some b => exact selected_exact _ _ _ order x entry stored dir fee

open NativeCopiedRows (Copy)
open NativeRoles (Table)
open OrderedCuts (Location)
variable {trees : Nat→ClockTree} (data : Table n b) (memory : NativeBodyMemory.Table n ℝ) (ε : ℝ)
    (whereAt : Copy n (2*c)→Location trees) (xs : List (Copy n (2*c))) (count : Nat)

def withEntries (leaves : Vector (Vector Nat (2*c)) (8*n)) :=
  let roots := NativeMemorySparsePlan.indices count trees
  let cache := NativeMemorySparseRoots.bank roots (NativeMemorySparsePlan.prepared count trees) data whereAt xs
  fun (a : Copy n (2*c)) =>
    let old := (whereAt a).tree
    let entry := (leaves.get a.role.index).get a.slot
    if old<count then
      let chosen := (data.get a.site).body.bind (fun body => (NativeMemorySparseRoots.lookup (cache.get body) old).1)
      atBody chosen entry (NativeMemoryTargets.direction a.role.role) (NativeMemoryTargets.budget memory ε a)
    else ⟨entry+1,none⟩

def plan := withEntries data memory ε whereAt xs count (NativeMemorySparsePlan.entries whereAt)

theorem plan_exact (order : ∀r : Fin count,HeightOrdered (trees r.val)) (a : Copy n (2*c)) :
    plan data memory ε whereAt xs count a=Words.ofPosition (NativeMemorySparsePlan.plan data memory ε whereAt xs order a).position := by
  unfold plan withEntries NativeMemorySparsePlan.plan
  dsimp only
  split <;> rename_i test
  · exact atBody_exact _ _ _ _ (NativeMemorySparsePlan.entry whereAt a) _ _
  · rw [fixed_bits,NativeMemorySparsePlan.entry]

open NativeSoftBodyEulerWords (Layout interval tour prepare)
open OrderedCuts (rank)
open AffordablePlacement (span)

def preceding (p : Layout t) := interval p-tour p

private theorem span_nodes (t : ClockTree) : span t=NativeClockLCA.size t+rank.lpack t := by
  induction t with
  | vertex => rfl
  | join l w r il ir => simp only [span,NativeClockLCA.size,rank.lpack,il,ir];omega

theorem preceding_actual (t : ClockTree) : preceding (prepare t)=rank.lpack t := by
  simp [preceding,span_nodes]

private def rankList (t : ClockTree) (base : Nat) : List Nat :=
  match t with
  | .vertex _ => [base,base,base]
  | .join l _ r => base::(rankList l base++rankList r (base+rank.lpack l)++[base])

private theorem rankLength (t : ClockTree) (base : Nat) : (rankList t base).length=span t+1 := by
  induction t generalizing base with
  | vertex => rfl
  | join l w r il ir => simp only [rankList,List.length_cons,List.length_append,List.length_nil,il,ir,span];omega

def rankRows : Layout t→Nat→List Nat→List Nat
  | .leaf _,base,tail => base::base::base::tail
  | .fork l _ r _ _,base,tail => base::rankRows l base (rankRows r (base+preceding l) (base::tail))

private theorem rankRows_exact (t : ClockTree) (base : Nat) (tail : List Nat) :
    rankRows (prepare t) base tail=rankList t base++tail := by
  induction t generalizing base tail with
  | vertex => rfl
  | join l w r il ir => simp only [prepare,rankRows,rankList,il,ir,preceding_actual,List.cons_append,List.append_assoc,List.nil_append]

def ranks (t : ClockTree) := (rankRows (prepare t) 0 []).toArray

private theorem indexList {t : ClockTree} (x : Site t) (base : Nat) :
    (rankList t base)[front (Container.leaf x)]?=some (base+rank x) := by
  induction x generalizing base with
  | vertex => simp [rankList,front,Container.leaf,rank]
  | @left l r w x ih =>
    have low : front (Container.leaf x)<(rankList l base).length := by
      rw [rankLength];have := AffordablePlacement.slots (Container.leaf x);omega
    simp only [rankList,Container.leaf,front,List.getElem?_cons_succ,List.append_assoc,List.getElem?_append_left low,rank,ih]
  | @right l r w x ih =>
    have low : front (Container.leaf x)<(rankList r (base+rank.lpack l)).length := by
      rw [rankLength];have := AffordablePlacement.slots (Container.leaf x);omega
    let width := (rankList l base).length
    have shift : front (Container.leaf x)+span l+2=width+front (Container.leaf x)+1 := by simp [width,rankLength]; omega
    simp only [rankList,Container.leaf,front,shift,List.getElem?_cons_succ,List.append_assoc]
    rw [List.getElem?_append_right (by dsimp [width];omega),Nat.add_sub_cancel_left,List.getElem?_append_left low,ih]
    simp [rank,Nat.add_assoc]

theorem rankAt {t : ClockTree} (x : Site t) : (ranks t)[front (Container.leaf x)]?.getD 0=rank x := by
  simp [ranks,rankRows_exact,indexList]

end UndirectedSSSP.NativeSoftBodyPlacementWords
