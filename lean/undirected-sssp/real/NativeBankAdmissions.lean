import NativeDonorBank

/-! Two conservation laws for real owner registrations. A new resident occupies
one previously vacant ticket location. A batch clears exactly its returned tickets
and extends each corresponding route by exactly one physical transfer or readiness. -/

namespace UndirectedSSSP.NativeBankAdmissions

open HandledHeap (Site liveSet)
open NativeOwnerLedger (Route Hook)
open NativeDonorBank (Bank Request Good)
open NativeDonorCharges (Batch)

variable {n m : Nat} {W : Type*} [LinearOrder W]

def stored (b : Bank n m W) : Finset (Site n) := Finset.univ.filter fun x => (b.position.get x).isSome

def entrances (b : Bank n m W) (routes : Vector Route n) (i : Site m) (x : Site n) :=
  if NativeDonorBank.allowed b routes i x then 1 else 0

theorem attach_stock (s : Bank n m W) (routes : Vector Route n) (i : Site m) (x : Site n) (price : W) :
    (stored (NativeDonorBank.attach s routes i x price)).card = (stored s).card + entrances s routes i x := by
  by_cases add : NativeDonorBank.allowed s routes i x=true
  · have conditions := add
    simp [NativeDonorBank.allowed] at conditions
    have vacancy := conditions.1.1
    have set : stored (NativeDonorBank.attach s routes i x price)=insert x (stored s) := by
      ext y
      by_cases same : y=x <;> simp [stored,NativeDonorBank.attach,add,NativeDonorBank.read_set,same]
    rw [set,Finset.card_insert_of_notMem (by simp [stored,vacancy])]
    simp [entrances,add]
  · simp [NativeDonorBank.attach,add,entrances]

theorem commit_stock {bank : Bank n m W} {routes : Vector Route n} (good : Good bank routes)
    (counts : Array Nat) (r : Request n m W) (down : HeapThresholdReport.Downward r.admit) :
    let b := NativeDonorBank.batch bank counts r
    (stored (NativeDonorBank.commit bank r.slot b.result)).card + b.result.released.length = (stored bank).card := by
  let b := NativeDonorBank.batch bank counts r
  have local_ := good.local_ r.slot
  obtain ⟨unique,subset,_,_,_,_,_⟩ := HeapDonorOccurrence.run_account local_.valid local_.cert down b.count
    local_.count.le b.marks local_.free b.stream
  change b.result.released.Nodup at unique
  change b.result.released.toFinset ⊆ liveSet (bank.bins.get r.slot).donor.forest at subset
  have set : stored (NativeDonorBank.commit bank r.slot b.result) = stored bank \ b.result.released.toFinset := by
    ext x
    by_cases gone : x∈b.result.released <;> simp [stored,NativeDonorBank.commit,NativeDonorBank.cleared,gone]
  have occupied : b.result.released.toFinset ⊆ stored bank := by
    intro x has
    have whereAt := (good.position r.slot x).mp (subset has)
    simp [stored,whereAt]
  have count := Finset.card_le_card occupied
  change (stored (NativeDonorBank.commit bank r.slot b.result)).card + b.result.released.length = _
  rw [set,Finset.card_sdiff_of_subset occupied,List.toFinset_card_of_nodup unique]
  rw [List.toFinset_card_of_nodup unique] at count
  omega

def mass (routes : Vector Route n) : Nat := ∑ x : Site n, (routes.get x).history.length

theorem deliver_mass (routes : Vector Route n) (h : Hook n) (unique : h.handles.Nodup)
    (owners : ∀ x ∈ h.handles, (routes.get x).ready=false ∧ (routes.get x).owner=h.parent) :
    mass (NativeOwnerLedger.deliver routes h) = mass routes + h.handles.length := by
  have step (x : Site n) : ((NativeOwnerLedger.deliver routes h).get x).history.length =
      (routes.get x).history.length + (if x∈h.handles.toFinset then 1 else 0) := by
    rw [NativeDonorLedger.deliver_read h unique]
    by_cases moved : x∈h.handles
    · obtain ⟨active,parent⟩ := owners x moved
      simp only [moved,↓reduceIte,List.mem_toFinset]
      cases row : (routes.get x).remaining with
      | nil => simp [NativeOwnerLedger.dispatch,active,parent,row]
      | cons a rest =>
        by_cases crosses : a=h.interval ∧ h.readyNow x=false <;>
          simp [NativeOwnerLedger.dispatch,active,parent,row,crosses]
    · simp [moved]
  unfold mass
  have exists_ : Finset.univ.filter (fun x : Site n => x∈h.handles.toFinset) = h.handles.toFinset := by ext; simp
  simp only [step,Finset.sum_add_distrib,Finset.sum_boole,exists_,List.toFinset_card_of_nodup unique,Nat.cast_id]

theorem mass_bounded {g : MarkTree.Tree ℝ} (idx : NativeCutPatches.Index g) (addresses : Site n → MarkTree.Site g)
    (lo : Nat) (trace : List (Hook n)) :
    mass (NativeOwnerLedger.execute (NativeOwnerLedger.seed idx addresses 0 lo) trace) ≤ n*((NativePassiveDeltas.leaves g).log2+1) := by
  calc
    _ ≤ ∑ _ : Site n, ((NativePassiveDeltas.leaves g).log2+1) := Finset.sum_le_sum
      (fun x _ => NativeOwnerLedger.history_depth idx addresses 0 lo trace x)
    _ = _ := by simp

end UndirectedSSSP.NativeBankAdmissions
