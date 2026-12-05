import NativeSoftBodyGrowingCatalogue

/-! At the end of a physical root, close all body sessions and archive the
common header page exactly once. Keep the unresolved price batches and the
actual descent queue from every body, without retaining obsolete donor heaps. -/

noncomputable section
namespace UndirectedSSSP.NativeSoftBodyGrowingAccounts
open scoped NNReal
open NativeSoftBodyGrowingPool (Pool Rows active store Ready)
open NativeSoftBodyGrowingDirectory (Plan)
open NativeSoftBodyGrowingBodies (width)
open NativeSoftBodyFrontierTransaction (Carry Valid)
open NativeSoftBodyWarmProgram (Page)
open IndexedPassiveRetirement (Addressing)
open ClosedPhysicalRoot (Book)

variable {A T : Type} [DecidableEq T] (addr : Addressing T n) (owner : Fin n→Option (Fin b))
variable (home : Fin n→Nat) (degree : T→Nat)
variable {g : MarkTree.Tree ℝ} (plans : Vector (Plan n g) b) (owners : Array Nat) (page : Page room)

def stopBody (pool : Pool n (width plans)) (j : Fin b) :=
  store pool j (NativeSoftBodyGrowingBoot.expire owners page (plans.get j).directory (active pool j))

theorem stopped (pool : Pool n (width plans)) (j : Fin b) (book : Book A T)
    (ok : Ready addr owner home degree book pool) :
    let out := stopBody plans owners page pool j
    Ready addr owner home degree book out ∧ (∀i,((out.rows.get j).state.bank.active.get i)=none) ∧
      (out.rows.get j).deferred=(pool.rows.get j).deferred ∧ ∀k,k≠j → out.rows.get k=pool.rows.get k := by
  let finish := NativeSoftBodyGrowingBoot.expire owners page (plans.get j).directory (active pool j)
  have closed := NativeSoftBodyGrowingBoot.expired addr owner home degree owners page (plans.get j).directory
    (active pool j) book ⟨ok.locals j,ok.held j,ok.observed⟩
  have same : ((stopBody plans owners page pool j).rows.get j)=finish := NativeSoftBodyGrowingPool.written pool.rows j finish
  have rest (k : Fin b) (apart : k≠j) : (stopBody plans owners page pool j).rows.get k=pool.rows.get k :=
    NativeSoftBodyGrowingPool.unchanged pool.rows j k finish apart
  refine ⟨⟨closed.1.carry,?_,?_⟩,?_,?_,rest⟩
  · intro k
    by_cases eq : k=j
    · subst k;rw [same];exact closed.1.locals
    · rw [rest k eq];exact ok.locals k
  · intro k
    by_cases eq : k=j
    · subst k;rw [same];exact closed.1.held
    · rw [rest k eq];exact ok.held k
  · rw [same];exact closed.2.1
  · rw [same];exact closed.2.2

def stop (pool : Pool n (width plans)) := (List.finRange b).foldl (stopBody plans owners page) pool

theorem all (pool : Pool n (width plans)) (book : Book A T) (ok : Ready addr owner home degree book pool) :
    let out := stop plans owners page pool
    Ready addr owner home degree book out ∧ ∀j,(out.rows.get j).deferred=(pool.rows.get j).deferred ∧
      ∀i,(out.rows.get j).state.bank.active.get i=none := by
  let closed (s : Pool n (width plans)) (j : Fin b) := ∀i,(s.rows.get j).state.bank.active.get i=none
  have drained (xs : List (Fin b)) (s : Pool n (width plans)) (good : Ready addr owner home degree book s) :
      let out := xs.foldl (stopBody plans owners page) s
      Ready addr owner home degree book out ∧ ∀j,(out.rows.get j).deferred=(s.rows.get j).deferred ∧
        (closed s j ∨ j∈xs → closed out j) := by
    induction xs generalizing s with
    | nil => exact ⟨good,fun j => ⟨rfl,fun h => h.resolve_right (by simp)⟩⟩
    | cons k xs ih =>
      let next := stopBody plans owners page s k
      obtain ⟨ready,done_,kept,rest⟩ := stopped addr owner home degree plans owners page s k book good
      obtain ⟨final,reads⟩ := ih next ready
      refine ⟨final,?_⟩
      intro j
      obtain ⟨prices,tail⟩ := reads j
      by_cases eq : j=k
      · subst j
        exact ⟨prices.trans kept,fun _ => tail (.inl done_)⟩
      · have same := rest j eq
        refine ⟨prices.trans (congrArg (·.deferred) same),?_⟩
        rintro (before | listed)
        · apply tail
          apply Or.inl
          change ∀i,(next.rows.get j).state.bank.active.get i=none
          rw [show next.rows.get j=s.rows.get j from same]
          exact before
        · exact tail (.inr ((List.mem_cons.mp listed).resolve_left eq))
  obtain ⟨ready,details⟩ := drained (List.finRange b) pool ok
  exact ⟨ready,fun j => ⟨(details j).1,(details j).2 (.inr (List.mem_finRange j))⟩⟩

structure Residual (n : Nat) where
  prices : List (List (Fin n × ℝ))
  forward : List (Fin n)
  childPrices : Array (List (NativeSoftBodyChildInbox.Item n))
  stale : List (Fin n × ℝ)

structure State (n b : Nat) where
  raw : Carry n b
  history : List (Vector (Residual n) b)

def blank (c : Carry n b) : State n b := ⟨c,[]⟩

def collect {w : Fin b→Nat} (pool : Pool n w) : Vector (Residual n) b :=
  Vector.ofFn fun j =>
    let resident := pool.rows.get j
    ⟨resident.deferred,resident.state.bank.shared.forward,resident.state.bank.shared.children.queues,
      resident.state.bank.shared.children.unclaimed⟩

def archive (s : State n b) (pool : Pool n (width plans)) : State n b :=
  let final := stop plans owners page pool
  ⟨NativeSoftBodyFrontierTransaction.retain final.current page,collect final::s.history⟩

theorem archived (s : State n b) (pool : Pool n (width plans)) (book : Book A T)
    (ok : Ready addr owner home degree book pool) (good : NativeSoftBodyWarmProgram.Good page)
    (log : NativeSoftBodyWarmProgram.Logged page) :
    let out := archive plans owners page s pool
    let final := stop plans owners page pool
    Valid addr owner home degree book out.raw ∧ out.history=collect final::s.history ∧
      ∀j,((collect final).get j).prices=(pool.rows.get j).deferred ∧
        ((collect final).get j).forward=(final.rows.get j).state.bank.shared.forward := by
  let final := stop plans owners page pool
  obtain ⟨valid,held⟩ := all addr owner home degree plans owners page pool book ok
  refine ⟨NativeSoftBodyFrontierTransaction.retained addr owner home degree final.current valid.observed page good log,rfl,?_⟩
  intro j
  have eq : (collect final).get j=⟨(final.rows.get j).deferred,(final.rows.get j).state.bank.shared.forward,
      (final.rows.get j).state.bank.shared.children.queues,(final.rows.get j).state.bank.shared.children.unclaimed⟩ :=
    Vector.getElem_ofFn j.isLt
  rw [eq]
  exact ⟨(held j).1,rfl⟩

end UndirectedSSSP.NativeSoftBodyGrowingAccounts
