import NativeSoftBodyGrowingHook

/-! Local heap validity of the resting slots is preserved even while other slots
hold stale marked tickets. An insertion requires a vacant physical key in the
one resting slot. A conflict leaves the incoming ticket and price unconsumed. -/

noncomputable section
namespace UndirectedSSSP.NativeSoftBodyGrowingLocals
open scoped NNReal
open NativeSoftBodyGrowingAt (Bank)
open NativeSoftBodyGrowingInput (State park reduce resting positioned)
open NativeSoftBodyFusedRoster (Directory)
open NativeSoftBodyFusedOccurrence (At)
open NativeDonorBank (Bin Local set read_set)
open HandledHeap (liveSet)

def Locals (s : Bank n m b) := ∀i,Local (s.base.get i)

private theorem insert_valid (bin : Bin n ℝ) (ok : Local bin) (x : Fin n) (v : ℝ)
    (parent : Nat) (none_ : bin.donor.key.get x=none) :
    Local {bin with donor:=HandledHeap.insert bin.donor x v,parent:=parent,count:=bin.count+1} := by
  have fresh : bin.donor.forest.live.get x=false := by
    cases on : bin.donor.forest.live.get x with
    | false => rfl
    | true =>
      obtain ⟨z,written⟩ := (ok.valid.keyLive x).mp on
      rw [none_] at written
      contradiction
  have absent : x∉liveSet bin.donor.forest := by simp [liveSet,fresh]
  have members : liveSet (HandledHeap.insert bin.donor x v).forest=insert x (liveSet bin.donor.forest) := by
    let session : NativeSoftBodyOpenOccurrence.Session n ℝ :=
      ⟨bin.count,(fun _ => false),[],⟨bin.donor,bin.marks,[]⟩,[],0⟩
    exact NativeSoftBodyGrowingDonor.live_insert session x v
  refine ⟨HeapOfferReadiness.insert_invariant ok.valid x v fresh,ok.cert.insert x ok.valid.parents fresh,?_,ok.free⟩
  change (liveSet (HandledHeap.insert bin.donor x v).forest).card=bin.count+1
  rw [members,Finset.card_insert_of_notMem absent,ok.count]

theorem parked (s : Bank n m b) (ok : Locals s) (i : Fin m) (x : Fin n) (v : ℝ) :
    Locals (park s i x v) := by
  let old : NativeDonorBank.Bank n m ℝ := ⟨s.base,s.shared.owners.position⟩
  intro j
  by_cases eq : j=i
  · subst j
    cases existsKey : (s.base.get i).donor.key.get x with
    | some k => simpa only [park,existsKey,Option.isNone_some,Bool.false_eq_true,ite_false] using ok i
    | none =>
      by_cases allowed : NativeDonorBank.allowed old s.shared.owners.routes i x=true
      · have formed := insert_valid (s.base.get i) (ok i) x v (s.shared.owners.routes.get x).owner existsKey
        simpa only [park,existsKey,Option.isNone_none,ite_true,NativeDonorBank.attach,
          show NativeDonorBank.allowed (⟨s.base,s.shared.owners.position⟩ : NativeDonorBank.Bank n m ℝ)
            s.shared.owners.routes i x=true from allowed,read_set,ite_eq_left rfl] using formed
      · simpa only [park,existsKey,Option.isNone_none,ite_true,NativeDonorBank.attach,
          show ¬NativeDonorBank.allowed (⟨s.base,s.shared.owners.position⟩ : NativeDonorBank.Bank n m ℝ)
            s.shared.owners.routes i x=true from allowed,Bool.false_eq_true,ite_false] using ok i
  · rw [NativeSoftBodyGrowingInput.park_away s i j x v eq]
    exact ok j

private theorem reduced (s : Bank n m b) (ok : Locals s) (i : Fin m) (x : Fin n) (v : ℝ) :
    Locals (reduce s i x v) := by
  intro j
  change Local ((set s.base i (NativeSoftBodyPriorityUpdates.lower (s.base.get i) x v).1).get j)
  rw [read_set]
  by_cases eq : j=i
  · rw [if_pos eq];exact (NativeSoftBodyPriorityUpdates.lower_spec _ (ok i) x v).1
  · rw [if_neg eq];exact ok j

theorem rested (owners : Array Nat) (headers : NativeSoftBodyWarmProgram.Page room)
    (d : Directory n m) (cursor : WarmCursor.Cursor) (s : State n m b) (ok : Locals s.bank)
    (i : Fin m) (x : Fin n) (v : ℝ) (present : Bool) :
    Locals (resting owners headers d cursor s i x v present).state.bank := by
  let bank := if present then reduce s.bank i x v else park s.bank i x v
  let checked := {bank with work:=bank.work+4}
  have next : Locals bank := by cases present <;> first | exact parked s.bank ok i x v | exact reduced s.bank ok i x v
  have fields := (NativeSoftBodyGrowingInput.positioned_fields owners headers d cursor s checked i x v).1
  intro j
  change Local ((positioned owners headers d cursor s checked i x v).state.bank.base.get j)
  rw [fields]
  exact next j

variable {g : MarkTree.Tree ℝ} {v : NativeVirtualTree.View g} {p : NativeWarmPaths.Spine v.tree}
variable {physical : NativeColdGeometry.View A none g}
variable (body : Fin n→Option (Fin b)) (compare : DecidableLE ℝ) (src : NativeSoftBodyEulerQueries.Index)
    (owners : Array Nat) (headers : NativeSoftBodyWarmProgram.Page room)
    (dir : Directory n p.width) (cursor : WarmCursor.Cursor)

theorem one (a : At v p physical) (s : State n p.width b) (ok : Locals s.bank) (x : Fin n) (z : ℝ) :
    Locals (NativeSoftBodyGrowingInput.offer body compare src owners headers dir cursor a s x z).state.bank := by
  let bank := {s.bank with work:=s.bank.work+2}
  cases chosen : (s.bank.shared.owners.position.get x).orElse (fun _ => dir.membership.get x) with
  | none => simpa only [NativeSoftBodyGrowingInput.offer,chosen,Locals] using ok
  | some i =>
    cases active : s.bank.active.get i with
    | none =>
      let passed := (s.bank.shared.owners.position.get x).isSome
      simpa only [NativeSoftBodyGrowingInput.offer,chosen,active] using
        rested owners headers dir cursor {s with bank:=bank} ok i x z passed
    | some active_ => simpa only [NativeSoftBodyGrowingInput.offer,chosen,active,Locals] using ok

variable {T : Type} (addr : IndexedPassiveRetirement.Addressing T n) (ports : ClosedPhysicalRoot.Ports A T)

theorem feed (a : At v p physical) (raw : IndexedPassiveRetirement.Storage n ℝ≥0) (s : State n p.width b)
    (ok : Locals s.bank) (xs : List (Fin n)) :
    Locals (NativeSoftBodyGrowingHook.feed addr body compare src owners headers dir cursor ports a raw s xs).state.bank := by
  induction xs generalizing s with
  | nil => exact ok
  | cons x xs ih =>
    cases stored : raw.raw.get x with
    | none => simpa only [NativeSoftBodyGrowingHook.feed,stored] using ih s ok
    | some z =>
      simpa only [NativeSoftBodyGrowingHook.feed,stored] using ih _
        (one body compare src owners headers dir cursor a s ok x (ports.adjust (addr.decode x) z))

end UndirectedSSSP.NativeSoftBodyGrowingLocals
