import NativeRootReceipts

/-! In the actual role forest, every retired passive ticket has already
relaxed its indexed original rows. Also, a root cannot retire a ticket
that belongs to a strictly later root. These facts supply the prior-bank
obligations used by the selected passive-chain argument. -/

noncomputable section

namespace UndirectedSSSP.NativeRoleRetirement

open scoped NNReal
open NativeCuts (Clock Cut)
open ClosedPhysicalRoot (Book Ports)
open PhysicalBusiness (Body GraphRows)
open RawRetirement (Bank Covers)
open ProxyCalendar (Fire)

local instance : Clock ℝ := ProxyCalendar.realClock

variable {A T V Id : Type*} [DecidableEq T] [DecidableEq A]
variable {graph : OriginalOutput.Graph V ℝ≥0 Id} {point : T → V}

/-- A retired value has already reached every raw receiver in its
compiled row. Improvements by later senders preserve this bound. -/
def Relaxed (rows : T → List (T × ℝ≥0)) (bank : Bank T ℝ≥0) : Prop :=
  ∀ x y w z, (y,w) ∈ rows x → bank.done x = some z → Covers (bank.raw y) (z+w)

private theorem retire_relaxed (rows : T → List (T × ℝ≥0)) (bank : Bank T ℝ≥0)
    (old : Relaxed rows bank) (x : T) (z : ℝ≥0) : Relaxed rows (RawRetirement.retire bank rows x z) := by
  intro a b w q row done
  by_cases current : a = x
  · subst a
    have cost : z = q := by simpa [RawRetirement.retire,RawRetirement.mark] using done
    subst q
    exact RawRetirement.covers_all_rows bank.raw z (rows x) row
  · have prior : bank.done a = some q := by
      simpa [RawRetirement.retire,RawRetirement.mark,current] using done
    exact RawRetirement.relax_preserves (old a b w q row prior) z (rows x)

private theorem run_relaxed (rows : T → List (T × ℝ≥0)) (tickets : List T)
    (admit : T → ℝ≥0 → Prop) [∀ x z, Decidable (admit x z)] (fuel : Nat)
    (bank : Bank T ℝ≥0) (old : Relaxed rows bank) :
    Relaxed rows (RawRetirement.run admit rows tickets fuel bank) := by
  induction fuel generalizing bank with
  | zero => exact old
  | succ fuel ih =>
    rw [RawRetirement.run]
    split
    · exact old
    · exact ih _ (retire_relaxed rows bank old _ _)

omit [DecidableEq A] in
private theorem callback_relaxed (ports : Ports A T) (rows : GraphRows graph point) (cuts : A → Cut ℝ)
    (a : A) (key : ℝ) (book : Book A T) (old : Relaxed rows.internal book.physical.bank) :
    let next := (ClosedPhysicalRoot.work ports rows cuts a key book).1
    Relaxed rows.internal next.physical.bank ∧
      ∀ record ∈ next.samples, record ∈ book.samples ∨ Relaxed rows.internal record.2.bank := by
  let c := ClosedPhysicalRoot.event ports a key book.next
  let gate := ClosedPhysicalRoot.gate ports cuts
  let snap := rows.passive gate c book.physical
  let front := fun target => cuts (ports.destination target)
  have passive : Relaxed rows.internal snap.bank := run_relaxed rows.internal rows.tickets _ _ book.physical.bank old
  constructor
  · intro x y w z row done
    have frozen : (rows.deliver c front snap).1.bank.done = snap.bank.done :=
      ReadyItems.business_frozen c snap front rows.batches (snap,[])
    change (rows.deliver c front snap).1.bank.done x = some z at done
    rw [frozen] at done
    exact ExteriorWrites.sends_keep c snap front rows.batches (snap,[]) y .receipt (z+w)
      (passive x y w z row done)
  · intro record archived
    change record ∈ (c,snap)::book.samples at archived
    exact (List.mem_cons.mp archived).elim (fun eq => .inr (eq.symm ▸ passive)) Or.inl

/-- Both the final bank and every actual stored passive snapshot satisfy
the relaxation invariant for the compiled array of original rows. -/
theorem run_history (rows : GraphRows graph point) (seeds : List Nat) (jobs : List (NativeRootForest.Job A T))
    (source : T) :
    let final := (NativeRootForest.run rows seeds jobs (GraphForest.initial source)).book
    Relaxed rows.internal final.physical.bank ∧ ∀ record ∈ final.samples, Relaxed rows.internal record.2.bank := by
  refine NativeRootReceipts.preserves rows (fun b => Relaxed rows.internal b.physical.bank ∧
    ∀ record ∈ b.samples, Relaxed rows.internal record.2.bank) seeds jobs ?_ (GraphForest.initial source) ?_
  · intro j _ cuts a key b prior
    have kept := callback_relaxed j.location.ports rows cuts a key b prior.1
    exact ⟨kept.1,fun sample seen => (kept.2 sample seen).elim (prior.2 sample) id⟩
  · exact ⟨fun _ _ _ _ _ none => by contradiction,fun _ none => by contradiction⟩

private theorem cannot_retire (rows : T → List (T × ℝ≥0)) (tickets : List T)
    (admit : T → ℝ≥0 → Prop) [∀ x z, Decidable (admit x z)] (fuel : Nat) (bank : Bank T ℝ≥0)
    (ticket : T) (excluded : ∀ z, ¬ admit ticket z) (old : bank.done ticket = none) :
    (RawRetirement.run admit rows tickets fuel bank).done ticket = none := by
  induction fuel generalizing bank with
  | zero => exact old
  | succ fuel ih =>
    rw [RawRetirement.run]
    split
    · exact old
    next x z chosen =>
      have result := RawRetirement.minimum_spec (RawRetirement.eligible bank admit) tickets
      rw [chosen] at result
      have admitted := (RawRetirement.eligible_some.mp result.2.1).2.2
      have different : ticket ≠ x := fun equal => excluded z (equal ▸ admitted)
      exact ih _ (by simpa [RawRetirement.retire,RawRetirement.mark,different] using old)

omit [DecidableEq T] [DecidableEq A] in
private theorem future_not_admitted (ports : Ports A T) (cuts : A → Cut ℝ) (c : Fire)
    (ticket : T) (later : ports.root < ports.ticketRoot ticket) (z : ℝ≥0) :
    ¬ ClosedPhysicalRoot.gate ports cuts c ticket z = true := by
  classical
  intro h
  unfold ClosedPhysicalRoot.gate at h
  rcases of_decide_eq_true h with earlier | same
  · exact (Nat.not_lt_of_ge later.le) earlier
  · exact (Nat.ne_of_lt later) same.1.symm

private theorem callback_no_future (ports : Ports A T) (rows : GraphRows graph point)
    (cuts : A → Cut ℝ) (a : A) (key : ℝ) (book : Book A T) (ticket : T)
    (later : ports.root < ports.ticketRoot ticket) (old : book.physical.bank.done ticket = none) :
    (ClosedPhysicalRoot.work ports rows cuts a key book).1.physical.bank.done ticket = none := by
  let c := ClosedPhysicalRoot.event ports a key book.next
  let gate := ClosedPhysicalRoot.gate ports cuts
  let snap := rows.passive gate c book.physical
  let front := fun target => cuts (ports.destination target)
  have frozen : (rows.deliver c front snap).1.bank.done = snap.bank.done :=
    ReadyItems.business_frozen c snap front rows.batches (snap,[])
  change (rows.deliver c front snap).1.bank.done ticket = none
  rw [frozen]
  exact cannot_retire rows.internal rows.tickets _ _ book.physical.bank ticket
    (future_not_admitted ports cuts c ticket later) old

/-- No actually visited job can retire a future raw ticket before the
job that owns its clock has run. In particular the entire later root
starts with that ticket unretired, even when its raw slot already holds
a write from an earlier open root. -/
theorem unretired_at_open (rows : GraphRows graph point) (seeds : List Nat)
    (jobs : List (NativeRootForest.Job A T)) (ordered : jobs.Pairwise (fun a b => a.id < b.id))
    (ticket : T) (home : Nat) (placed : ∀ job ∈ jobs, job.location.ports.ticketRoot ticket = home)
    (before : Book A T) (unretired : before.physical.bank.done ticket = none)
    (record : NativeRootForest.Executed A T) (opened : record ∈ (NativeRootForest.run rows seeds jobs before).opened)
    (future : record.job.id ≤ home) : record.before.physical.bank.done ticket = none := by
  induction jobs generalizing before with
  | nil => simp [NativeRootForest.run] at opened
  | cons job rest ih =>
    have later := fun j hj => placed j (List.mem_cons_of_mem _ hj)
    unfold NativeRootForest.run at opened
    split at opened
    · rcases List.mem_cons.mp opened with first | tail
      · rw [first]
        exact unretired
      · have registered := (NativeRootForest.entered rows seeds rest (job.run rows before).after record tail).1
        have earlier : job.id < home := ((List.pairwise_cons.mp ordered).1 _ registered).trans_le future
        have after : (job.run rows before).after.physical.bank.done ticket = none := by
          have preserves := NativeRootReceipts.preserves rows
            (fun b => b.physical.bank.done ticket = none) [job.id] [job]
            (fun j member => by
              have same := List.mem_singleton.mp member
              subst j
              intro cuts a key book old
              exact callback_no_future job.location.ports rows cuts a key book ticket
                ((placed job (List.mem_cons_self ..)).symm ▸ earlier) old) before unretired
          have enabled : GraphForest.rootEnabled [job.id] before job.id = true :=
            (GraphActivation.enabled_iff _ _ _).mpr (.inl (List.mem_singleton_self _))
          simpa only [NativeRootForest.run,enabled,ite_true] using preserves
        exact ih ordered.tail later _ after tail
    · exact ih ordered.tail later before unretired opened

end UndirectedSSSP.NativeRoleRetirement
