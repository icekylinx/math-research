import NativeSoftBodyExpiryDonors
import NativeSoftBodyExpiryWrites

/-! Track the source of every physical donor key as offers install or
decrease it. The actual generation consumer obtains its prices from
raw slots of the supplied indexed store. -/
noncomputable section
namespace UndirectedSSSP.NativeSoftBodyExpiryKeys
open scoped NNReal
open NativeDonorBank (Bank Bin Local set read_set)
open IndexedPassiveRetirement (Storage Addressing)
open NativeSoftBodyPriorityUpdates (State Good lower offer consume)
open NativeCuts (Cut)

def Sources (F : Fin n→ℝ→Prop) (s : Bank n m ℝ) : Prop :=
  ∀i x v,(s.bins.get i).donor.key.get x=some v → F x v

theorem empty (F : Fin n→ℝ→Prop) : Sources F (NativeDonorBank.empty n m ℝ) := by
  intro i x v h
  simp [NativeDonorBank.empty,HandledHeap.blank,Vector.get] at h

theorem attached (F : Fin n→ℝ→Prop) (s : Bank n m ℝ) (ok : Sources F s)
    (routes : Vector NativeOwnerLedger.Route n) (i : Fin m) (x : Fin n) (k : ℝ) (written : F x k) :
    Sources F (NativeDonorBank.attach s routes i x k) := by
  by_cases yes : NativeDonorBank.allowed s routes i x=true
  · let old := s.bins.get i
    let bin : Bin n ℝ := ⟨HandledHeap.insert old.donor x k,old.marks,old.count+1,(routes.get x).owner⟩
    have bins : (NativeDonorBank.attach s routes i x k).bins=set s.bins i bin := by
      simp [NativeDonorBank.attach,yes,bin,old]
    intro j y v hv
    rw [bins,read_set] at hv
    by_cases same : j=i
    · subst j
      have updated : (HandledHeap.insert old.donor x k).key.get y=if y=x then some k else old.donor.key.get y :=
        read_set old.donor.key x y (some k)
      change (if i=i then bin else s.bins.get i).donor.key.get y=some v at hv
      rw [if_pos rfl] at hv
      change (HandledHeap.insert old.donor x k).key.get y=some v at hv
      rw [updated] at hv
      by_cases at_ : y=x
      · subst y
        obtain rfl := Option.some.inj (by simpa using hv : (some k : Option ℝ)=some v)
        exact written
      · exact ok i y v (by simpa only [if_neg at_] using hv)
    · exact ok j y v (by simpa only [if_neg same] using hv)
  · simpa [NativeDonorBank.attach,yes] using ok

theorem offered (F : Fin n→ℝ→Prop) (s : State n m) {routes : Vector NativeOwnerLedger.Route n}
    (good : Good routes s) (ok : Sources F s.donors) (x : Fin n) (k : ℝ) (written : F x k) :
    Sources F (offer s x k).state.donors := by
  cases slot : s.donors.position.get x with
  | none => simpa only [offer,slot] using ok
  | some i =>
    let b := s.donors.bins.get i
    let ed := lower b x k
    have keys := (NativeSoftBodyPriorityUpdates.lower_spec b (good.1.local_ i) x k).2.2.2.1
    have bins : (offer s x k).state.donors.bins=set s.donors.bins i ed.1 := by
      simp [offer,slot,NativeSoftBodyPriorityUpdates.resident,ed,b]
    intro j y v present
    rw [bins,read_set] at present
    by_cases same : j=i
    · subst j
      rw [if_pos rfl] at present
      rw [show ed.1.donor.key.get y=_ from keys y] at present
      by_cases hit : y=x
      · subst y
        rw [if_pos rfl] at present
        obtain ⟨old,known,hv⟩ := Option.map_eq_some_iff.mp present
        by_cases cheaper : k≤old
        · rw [min_eq_left cheaper] at hv
          exact hv ▸ written
        · rw [min_eq_right (le_of_not_ge cheaper)] at hv
          exact hv ▸ ok i x old known
      · exact ok i y v (by simpa only [if_neg hit] using present)
    · exact ok j y v (by simpa only [if_neg same] using present)

theorem consumed (F : Fin n→ℝ→Prop) (raw : Storage n ℝ≥0) (adjust : Fin n→ℝ≥0→ℝ)
    (actual : ∀x z,raw.raw.get x=some z → F x (adjust x z))
    (s : State n m) {routes : Vector NativeOwnerLedger.Route n} (good : Good routes s)
    (ok : Sources F s.donors) (xs : List (Fin n)) :
    Sources F (consume raw adjust s xs).state.donors := by
  induction xs generalizing s with
  | nil => exact ok
  | cons x xs ih =>
    cases stored : raw.raw.get x with
    | none => simpa only [consume,stored] using ih s good ok
    | some z =>
      have next := (NativeSoftBodyPriorityUpdates.offer_paid good x (adjust x z)).1
      have kept := offered F s good ok x _ (actual x z stored)
      simpa only [consume,stored] using ih (offer s x (adjust x z)).state next kept

def Quoted (ports : ClosedPhysicalRoot.Ports A T) (addr : Addressing T n)
    (raw : Storage n ℝ≥0) (x : Fin n) (v : ℝ) : Prop :=
  ∀t,addr.slot t=x → ∃z,(raw.view addr).raw t=some z ∧ ports.adjust t z≤v

theorem read (ports : ClosedPhysicalRoot.Ports A T) (addr : Addressing T n)
    (raw : Storage n ℝ≥0) (x : Fin n) (z : ℝ≥0) (found : raw.raw.get x=some z) :
    Quoted ports addr raw x (ports.adjust (addr.decode x) z) := by
  rintro t rfl
  exact ⟨z,found,by rw [addr.decode_slot]⟩

theorem carried [DecidableEq T] (ports : ClosedPhysicalRoot.Ports A T) (addr : Addressing T n)
    (ordered : ∀t,Monotone (ports.adjust t)) {prior next : Storage n ℝ≥0}
    (step : NativeSoftBodyExpiryWrites.Bounds addr prior next) {x : Fin n} {v : ℝ}
    (before : Quoted ports addr prior x v) : Quoted ports addr next x v := by
  intro t hit
  obtain ⟨u,stored,paid⟩ := before t hit
  obtain ⟨z,now,small⟩ := step t u ⟨u,stored,le_rfl⟩
  exact ⟨z,now,(ordered t small).trans paid⟩

theorem flushed (ports : ClosedPhysicalRoot.Ports A T) (addr : Addressing T n)
    (raw : Storage n ℝ≥0) (inbox : NativeSoftBodyPending.Bank n b) (j : Fin b)
    (s : State n m) {routes : Vector NativeOwnerLedger.Route n} (good : Good routes s)
    (ok : Sources (Quoted ports addr raw) s.donors) :
    Sources (Quoted ports addr raw) (NativeSoftBodyPriorityUpdates.flush inbox j raw
      (fun x => ports.adjust (addr.decode x)) s).1.state.donors :=
  consumed _ _ _ (read ports addr raw) s good ok _

end UndirectedSSSP.NativeSoftBodyExpiryKeys
