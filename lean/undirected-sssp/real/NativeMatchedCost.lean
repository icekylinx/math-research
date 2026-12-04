import NativeMatchedJobs

/-! Section 9 matched-group work for a real native job. The proof reconstructs
an accounting history from the executed array and heap operations. The history
is a witness only. Neither the interpreter nor the entry book supplies it. -/

noncomputable section
namespace UndirectedSSSP.NativeMatchedCost

open HandledHeap (Site)
open NativeBodyDonors (World Event Output)
open NativeMatchedCallbacks (State applyEvent attach relay sweep callback)
open NativeMatchRows (Match)
open NativeFrameRun (Snapshot)

private theorem assoc (a b c : Output n m ℝ) :
    NativeBodyDonors.combine a (NativeBodyDonors.combine b c) =
      NativeBodyDonors.combine (NativeBodyDonors.combine a b) c := by
  simp [NativeBodyDonors.combine,List.append_assoc,Nat.add_assoc]

private theorem snoc (s : World n m ℝ) (events : List (Event n m ℝ)) (e : Event n m ℝ) :
    NativeBodyDonors.run s (events++[e]) =
      NativeBodyDonors.combine (NativeBodyDonors.run s events) (NativeBodyDonors.step (NativeBodyDonors.run s events).world e) := by
  induction events generalizing s with
  | nil =>
    simp only [List.nil_append,NativeBodyDonors.run]
    cases NativeBodyDonors.step s e
    simp [NativeBodyDonors.combine]
  | cons a rest ih =>
    rw [List.cons_append,NativeBodyDonors.run,ih,assoc]
    rfl

def Tracked (initial : World n m ℝ) (s : State n m) : Prop :=
  ∃ events : List (Event n m ℝ),
    let out := NativeBodyDonors.run initial events
    out.world=s.body ∧ out.work=s.work ∧ out.restore=s.restore ∧ out.released=s.released ∧
      out.raw=0 ∧ events.length=s.actions

private theorem advance (s : State n m) (e : Event n m ℝ) (h : Tracked initial s)
    (zero : (NativeBodyDonors.step s.body e).raw=0) : Tracked initial (applyEvent s e) := by
  obtain ⟨events,world,work,restore,released,raw,count⟩ := h
  refine ⟨events++[e],?_⟩
  rw [snoc]
  dsimp only [NativeBodyDonors.combine,applyEvent]
  simp only [world,work,restore,released,raw,count,zero,List.length_append,List.length_singleton,Nat.zero_add,and_self]

/-- One attempted relay changes at most one entrance and never reports a
second donor batch. -/
private structure Bound (s t : State n m) (credit : Nat) : Prop where
  probes : t.probes=s.probes
  released : t.released=s.released
  actions : t.actions≤s.actions+credit

private theorem idle (s : State n m) : Bound s s 1 := ⟨rfl,rfl,by omega⟩

private theorem attachment (s : State n m) (x : Site n) (price : ℝ) (h : Tracked initial s) :
    Tracked initial (attach s x price) ∧ Bound s (attach s x price) 1 := by
  unfold attach
  split
  · exact ⟨h,idle s⟩
  · split
    · dsimp only; split
      · exact ⟨advance s (.enter _ x price) h rfl,⟨rfl,by simp [applyEvent,NativeBodyDonors.step],Nat.le_refl _⟩⟩
      · exact ⟨h,idle s⟩
    · exact ⟨h,idle s⟩

private theorem offer (s : State n m) (x : Site n) (v : Option ℝ) (h : Tracked initial s) :
    let t := v.elim s (fun p => attach s x p)
    Tracked initial t ∧ Bound s t 1 := by
  cases v with
  | none => exact ⟨h,idle s⟩
  | some z => exact attachment s x z h

private theorem forward (d : NativeDonorBank.Bin n ℝ) (s : State n m) (x : Site n) (h : Tracked initial s) :
    Tracked initial (relay d s x) ∧ Bound s (relay d s x) 1 := by
  unfold relay
  split
  · exact ⟨h,idle s⟩
  · exact offer _ _ _ h

private theorem foldBound (xs : List α) (step : State n m → α → State n m)
    (ok : ∀ s x, Tracked initial s → Tracked initial (step s x) ∧ Bound s (step s x) 1)
    (s : State n m) (h : Tracked initial s) :
    Tracked initial (xs.foldl step s) ∧ Bound s (xs.foldl step s) xs.length := by
  induction xs generalizing s with
  | nil => exact ⟨h,⟨rfl,rfl,by simp⟩⟩
  | cons x xs ih =>
    obtain ⟨tracked,first⟩ := ok s x h
    obtain ⟨later,last⟩ := ih (step s x) tracked
    exact ⟨later,⟨last.probes.trans first.probes,last.released.trans first.released,by
      have a := last.actions
      have b := first.actions
      simp only [List.foldl_cons,List.length_cons]
      omega⟩⟩

def Paid (initial : World n m ℝ) (s : State n m) : Prop :=
  Tracked initial s ∧ s.actions≤n+s.probes+s.released

theorem registered {g : MarkTree.Tree ℝ} (idx : NativeCutPatches.Index g) (target : Site n → MarkTree.Site g)
    (c : NativeMatchedCallbacks.Static g n) (prices : Site n → Option ℝ) :
    let base := NativeMatchedCallbacks.start idx target c m
    Paid base.body (NativeMatchedCallbacks.seed base prices) := by
  let base := NativeMatchedCallbacks.start idx target c m
  have h : Tracked base.body base := ⟨[],rfl,rfl,rfl,rfl,rfl,rfl⟩
  obtain ⟨done_,bounds⟩ := foldBound (List.finRange n) (fun a x => (prices x).elim a (fun v => attach a x v))
    (fun s x ok => offer s x (prices x) ok) base h
  refine ⟨done_,?_⟩
  have a := bounds.actions
  change (NativeMatchedCallbacks.seed base prices).actions≤0+(List.finRange n).length at a
  simp only [List.length_finRange,Nat.zero_add] at a
  exact a.trans (by omega)

theorem swept (c : NativeMatchedCallbacks.Static g n) (snap : Snapshot) (s : State n m) (group : Match) (physicalSlot : Nat)
    (h : Paid initial s) : Paid initial (NativeMatchedCallbacks.sweepAt c snap s group physicalSlot) := by
  let counted := {s with probes := s.probes+1}
  have base : Tracked initial counted := h.1
  have counter := h.2
  unfold NativeMatchedCallbacks.sweepAt
  split
  · rename_i fits
    split
    · exact ⟨base,by dsimp; omega⟩
    · rename_i frame found
      let slot : Site m := ⟨group.slot,fits⟩
      let donor := s.body.donors.bins.get slot
      let check := NativeMatchedCallbacks.fine c snap donor
      let e : Event n m ℝ := .occurrence slot frame.earlier.endpoint frame.earlier.closed [] group.interval check
      let req := NativeBodyDonors.request slot frame.earlier.endpoint frame.earlier.closed [] group.interval check
      let batch := (NativeDonorBank.batch s.body.donors s.body.counts req).result
      let next := NativeMatchedCallbacks.applyBatch counted slot batch group.interval check
      have agrees : next=applyEvent counted e := NativeMatchedCallbacks.applyBatch_eq ..
      have tracked : Tracked initial next := agrees ▸ advance counted e base rfl
      obtain ⟨valid,bounds⟩ := foldBound batch.released (relay donor) (forward donor) next tracked
      refine ⟨valid,?_⟩
      change (batch.released.foldl (relay donor) next).actions ≤
        n+(batch.released.foldl (relay donor) next).probes+(batch.released.foldl (relay donor) next).released
      rw [bounds.probes,bounds.released]
      have acts := bounds.actions
      change (batch.released.foldl (relay donor) next).actions ≤ s.actions+1+batch.released.length at acts
      change (batch.released.foldl (relay donor) next).actions ≤ n+(s.probes+1)+(s.released+batch.released.length)
      omega
  · exact ⟨base,by dsimp; omega⟩

theorem folds {P : β → Prop} (f : β → α → β) (ok : ∀ s a, P s → P (f s a))
    (xs : List α) (s : β) (h : P s) : P (xs.foldl f s) := by
  induction xs generalizing s with
  | nil => exact h
  | cons a rest ih => exact ih _ (ok s a h)

private theorem observed (c : NativeMatchedCallbacks.Static g n) (s : State n m) (snap : Snapshot)
    (h : Paid initial s) : Paid initial (callback c s snap) :=
  folds (sweep c snap) (fun a group valid => swept c snap a group group.slot valid) _ _ h

/-- Concrete donor work, positive restorations and the number of genuine
releases in an actual job. The right side uses only finite ticket capacity,
the leaf count, and the original physical job's successful callbacks. -/
theorem job {A T V Id : Type*} [DecidableEq A] [DecidableEq T] {g : OriginalOutput.Graph V NNReal Id}
    {point : T → V} (compare : DecidableLE ℝ) (rows : PhysicalBusiness.GraphRows g point)
    (addr : IndexedPassiveRetirement.Addressing T n) (j : NativeRootForest.Job A T) (book : ClosedPhysicalRoot.Book A T) :
    let out := (NativeMatchedJobs.run compare rows addr j book).acc
    let height := (NativePassiveDeltas.leaves j.tree).log2
    let q := (j.run rows book).readings.length
    out.released≤n*(height+1) ∧ out.actions≤n+q*height+n*(height+1) ∧
      out.work+771*out.restore≤15*(n+q*height)+23*(n*(height+1))+1294*(n*(n.log2+4*(height+1))) := by
  let idx := NativeCutPatches.index j.tree
  let address := NativeMatchedJobs.target j addr
  let c := NativeMatchedCallbacks.prepare compare idx address
  let base := NativeMatchedCallbacks.start idx address c (NativeClockLCA.size j.tree)
  let birth := NativeMatchedCallbacks.seed base (NativeMatchedJobs.price compare j addr book)
  let result := NativeMatchedJobs.run compare rows addr j book
  have seeded : Paid base.body birth := registered ..
  have done_ : Paid base.body result.acc := by
    dsimp only [result,NativeMatchedJobs.run,NativeMatchedCallbacks.evaluate]
    rw [NativeFrameFold.exact]
    exact folds (callback c) (observed c) _ _ seeded
  obtain ⟨events,world,work,restore,released,raw,count⟩ := done_.1
  have prior := NativeBodyDonors.body idx address 0 events
  have probes := (NativeMatchedJobs.exact compare rows addr j book).2.2
  have charged := done_.2
  change result.acc.probes≤_ at probes
  let levels := (NativePassiveDeltas.leaves j.tree).log2+1
  let q := (j.run rows book).readings.length
  change (NativeBodyDonors.run base.body events).released≤n*levels ∧ _ at prior
  obtain ⟨exits,_,cost⟩ := prior
  change (NativeBodyDonors.run base.body events).work+771*(NativeBodyDonors.run base.body events).restore ≤
    15*events.length+57*(NativeBodyDonors.run base.body events).raw+8*(n*levels)+1294*(n*(n.log2+4*levels)) at cost
  rw [work,restore,raw,count] at cost
  rw [released] at exits
  dsimp only [result,levels,q] at *
  exact ⟨exits,by omega,by omega⟩

end UndirectedSSSP.NativeMatchedCost
