import NativeGraftTreeVolume

/-! The real callback forest has linear leaf population. Padding of each
balanced callback packet is charged to its old leaf and its actual names.
The final bound uses the exact wide-mode occurrence inventory. -/

noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1600000
namespace UndirectedSSSP.NativeMemoryCallbackVolume
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeShadowSeeds (seed back)
open NativeVariableCenters (Prepared)
open NativeAtomBank (Bank)
open NativeGraftedClocks (Forest)
open NativeGraftedNames (Book Directory)
open NativeMemoryGraft (Fees)
open NativeCallbackLeaves (Slot)
open NativeZeroGraft (Shell groups)
open NativeOldFibers (leaves)
open OrderedCuts (rank)
variable {N : Nat}

theorem slot (a : Slot N) : rank.lpack a.tree≤2*(1+a.names.size) := by
  rw [Slot.tree,NativeFiberRefinement.leaves]
  exact (NativeFiberRefinement.depth_size a.names.size).2.trans
    (Nat.mul_le_mul_left 2 (by omega))

theorem slots (xs : List (Slot N)) :
    (xs.map (fun a => rank.lpack a.tree)).sum≤2*(xs.length+(xs.flatMap (fun a => a.names.toList)).length) := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have first := slot a
    simp only [List.map_cons,List.sum_cons,List.length_cons,List.flatMap_cons,List.length_append,Array.length_toList]
    omega

theorem output (s : Shell (Slot N)) :
    rank.lpack (NativeCallbackLeaves.output s)≤2*((groups s).length+
      ((leaves (NativeCallbackLeaves.output s)).filterMap (NativeCallbackLeaves.name s)).length) := by
  rw [NativeGraftEnumeration.named_output]
  change rank.lpack (NativeZeroGraft.put Slot.tree s none)≤_
  rw [NativeGraftTreeVolume.put_size]
  exact slots (groups s)

theorem numbered (data : Nat→Slot N) (t : NativeCappedForest.ClockTree) (lo : Nat) :
    (groups (NativeCallbackLeaves.number data t lo).2).length=rank.lpack t := by
  induction t generalizing lo with
  | vertex b => rfl
  | join l h r il ir =>
    simp only [NativeCallbackLeaves.number,groups,List.length_append,il,ir,rank.lpack]

def population {N : Nat} (D : NativeMemoryJobs.Forest N) : Nat :=
  ((List.range D.count).map (fun i => rank.lpack (D.trees i))).sum

variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s} {q : mask.Quotient}
  {limit : Nat} {p : Prepared q (seed q limit) (back q limit)} {index : NativeAtomCapIndex.Compiled q limit}
  {ε : ℝ≥0} {b : Bank q limit p index ε}

theorem piece (fees : Fees q ε) (one : Book b) :
    rank.lpack (NativeMemoryGraft.install fees one).tree≤2*(rank.lpack one.root.tree+
      ((leaves (NativeMemoryGraft.install fees one).tree).filterMap
        (NativeMemoryGraft.install fees one).name).length) := by
  have bound := output (NativeCallbackLeaves.number (NativeMemoryGraft.row fees one) one.root.tree 0).2
  rw [numbered] at bound
  exact bound

theorem combine {X : Type*} (xs : List X) (f g h : X→Nat)
    (each : ∀x∈xs,f x≤2*(g x+h x)) :
    (xs.map f).sum≤2*((xs.map g).sum+(xs.map h).sum) := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have first := each a (by simp)
    have rest := ih (fun x hx => each x (by simp [hx]))
    simp only [List.map_cons,List.sum_cons]
    omega

variable {f : Forest b} {d : Directory b f} {fees : Fees q ε}

theorem forest (out : NativeMemoryGraft.Output f d fees) (eps : 0<ε) :
    population (out.forest eps)≤324*q.addresses.size := by
  let D := out.forest eps
  let count := fun i : Fin f.roots.size =>
    ((leaves (D.trees i.val)).filterMap (D.names i.val)).length
  have each (i : Fin f.roots.size) :
      rank.lpack (D.trees i.val)≤2*(rank.lpack f.roots[i].tree+count i) := by
    change rank.lpack (NativeMemoryGraft.optTree out.roots[i.val]?)≤2*(rank.lpack f.roots[i].tree+
      ((leaves (NativeMemoryGraft.optTree out.roots[i.val]?)).filterMap
        (NativeMemoryGraft.optName out.roots[i.val]?)).length)
    rw [out.get i]
    exact piece fees (NativeGraftedNames.book f.roots[i])
  have combined := combine (List.finRange f.roots.size) (fun i => rank.lpack (D.trees i.val))
    (fun i => rank.lpack f.roots[i].tree) count (fun i _ => each i)
  have named : ((List.finRange f.roots.size).map count).sum=(NativeGraftInventory.inventory D).length := by
    unfold NativeGraftInventory.inventory
    change _=((List.range f.roots.size).flatMap _).length
    rw [←NativeGraftInventory.range_indices,List.flatMap_map,List.length_flatMap]
  have all := (NativeGraftInventory.all_names out eps).length_eq
  simp only [List.length_map,List.length_finRange] at all
  rw [named,all] at combined
  have old := NativeGraftTreeVolume.forest f
  unfold population
  change ((List.range f.roots.size).map (fun i => rank.lpack (D.trees i))).sum≤_
  rw [←NativeGraftInventory.range_indices,List.map_map]
  simp only [Function.comp_def]
  omega

theorem actual (q : mask.Quotient) (limit : Nat) (ε : ℝ≥0) (eps : 0<ε) :
    population (NativeMemoryGraft.run q limit ε eps)≤324*q.addresses.size :=
  forest (NativeMemoryGraft.compile _ _ _) eps

end UndirectedSSSP.NativeMemoryCallbackVolume
