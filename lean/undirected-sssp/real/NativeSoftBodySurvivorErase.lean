import NativeDonorBank

/-! Remove a still parked ticket when its logical owner expires. This uses one
existing donor handle, the same marked cleanup machinery as a matched occurrence,
and the bin's current count as its degree bound. -/

namespace UndirectedSSSP.NativeSoftBodySurvivorErase
open HandledHeap (Site liveSet)
open NativeDonorBank (Bin Local set read_set)
open HeapDonorOccurrence (Opened Holds)
open HeapDeleteCost (workPotential)

variable {W : Type*} [LinearOrder W]

def mark (b : Bin n W) (x : Site n) : Opened n W :=
  ⟨b.donor,set b.marks x true,[x]⟩

def erase (b : Bin n W) (x : Site n) : Bin n W × Nat :=
  let out := HeapDonorOccurrence.expire b.count (mark b x)
  (⟨out.donor,out.marks,b.count-1,b.parent⟩,out.work+1)

theorem paid (b : Bin n W) (ok : Local b) (x : Site n) (member : x∈liveSet b.donor.forest) :
    let out := erase b x
    Local out.1 ∧ out.1.parent=b.parent ∧
    (∀ y,out.1.donor.key.get y=if y=x then none else b.donor.key.get y) ∧
    liveSet out.1.donor.forest=(liveSet b.donor.forest).erase x ∧
    out.2+2*workPotential out.1.donor.forest ≤
      2*workPotential b.donor.forest + 1 + 515*(b.count.log2+1) := by
  let old := liveSet b.donor.forest
  have held : Holds (mark b x) (fun _ => false) old := by
    refine ⟨ok.valid,ok.cert,rfl,fun _ _ _ => rfl,?_,by simp [mark],?_⟩
    · intro y
      change (set b.marks x true).get y=true ↔ y∈[x]
      rw [read_set]
      by_cases eq : y=x <;> simp [eq,ok.free]
    · simpa [mark,old] using member
  obtain ⟨valid,cert,free,members,keys,cost⟩ := HeapDonorOccurrence.expire_spec held b.count ok.count.le
  let out := HeapDonorOccurrence.expire b.count (mark b x)
  have after_ : liveSet out.donor.forest=old.erase x := by
    rw [members]
    ext y
    simp [mark,and_comm]
  have size : (liveSet out.donor.forest).card=b.count-1 := by
    rw [after_,Finset.card_erase_of_mem member,ok.count]
  refine ⟨⟨valid,cert,size,free⟩,rfl,?_,after_,?_⟩
  · intro y
    simpa [erase,mark] using keys y
  · change out.work+1+2*workPotential out.donor.forest ≤ _
    change out.work+2*workPotential out.donor.forest ≤
      2*workPotential b.donor.forest+515*HeapThresholdDrain.price b.count [x].length at cost
    simp only [List.length_singleton,HeapThresholdDrain.price,Nat.div_one,Nat.mul_one] at cost
    omega

end UndirectedSSSP.NativeSoftBodySurvivorErase
