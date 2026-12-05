import NativeBodyDonors

/-! A physical transfer changes the ticket's owner and donor position in
the same callback that reports it. The receiving occurrence's population
is incremented on descent. The heap cleanup may take place much later. -/
namespace UndirectedSSSP.NativeSoftBodyOnlineOwner
open HandledHeap (Site)
open NativeOwnerLedger (Hook Route Interval write dispatch)
open NativeDonorBank (set read_set)

structure Target where
  parent : Nat
  child : Nat
  region : Interval

def Target.hook (t : Target) (ready : Site n → Bool) (xs : List (Site n)) : Hook n :=
  ⟨t.parent,t.child,t.region,ready,xs⟩

structure State (n m : Nat) where
  routes : Vector Route n
  position : Vector (Option (Site m)) n
  children : Nat
  flags : Vector Bool n

abbrev Vote (n : Nat) := Site n × Bool

def transfer (t : Target) (s : State n m) (v : Vote n) : State n m :=
  let h := t.hook (fun _ => v.2) []
  let count := (NativeDonorLedger.descends h (s.routes.get v.1) v.1).toNat
  ⟨write h s.routes v.1,set s.position v.1 none,s.children+count,set s.flags v.1 v.2⟩

def send (t : Target) (s : State n m) (xs : List (Vote n)) :=
  xs.foldl (transfer t) s

theorem pause (t : Target) (s : State n m) (xs ys : List (Vote n)) :
    send t s (xs++ys)=send t (send t s xs) ys := List.foldl_append

private theorem moved (t : Target) (s : State n m) (v : Vote n) (ready : Site n → Bool)
    (same : ready v.1=v.2) (tickets : List (Site n)) :
    (transfer t s v).routes=write (t.hook ready tickets) s.routes v.1 ∧
      (NativeDonorLedger.descends (t.hook ready tickets) (s.routes.get v.1) v.1).toNat+
        s.children=(transfer t s v).children := by
  constructor
  · cases row : (s.routes.get v.1).remaining <;> simp only [transfer,write,dispatch,Target.hook,row,same]
  · cases row : (s.routes.get v.1).remaining with
    | nil => simp [transfer,NativeDonorLedger.descends,Target.hook,row]
    | cons head tail =>
      by_cases eq : head=t.region <;> simp [transfer,NativeDonorLedger.descends,Target.hook,row,same,Nat.add_comm,eq]

private theorem unchanged (t : Target) (s : State n m) (v : Vote n) (x : Site n)
    (away : x≠v.1) : (transfer t s v).routes.get x=s.routes.get x :=
  Vector.getElem_set_ne v.1.isLt x.isLt (fun e => away (Fin.ext e.symm))

private theorem replay (t : Target) (ready : Site n → Bool) (xs : List (Vote n)) (s : State n m)
    (unique : (xs.map Prod.fst).Nodup) (recorded : ∀v∈xs,ready v.1=v.2) :
    let tickets := xs.map Prod.fst
    let h := t.hook ready tickets
    let next := send t s xs
    next.routes=NativeOwnerLedger.deliver s.routes h ∧ next.position=NativeDonorBank.clear s.position tickets ∧
      next.children=s.children+NativeOwnerCounts.childCount s.routes h := by
  induction xs generalizing s with
  | nil => exact ⟨rfl,rfl,(Nat.add_zero _).symm⟩
  | cons v vs ih =>
    let s' := transfer t s v
    let rest := vs.map Prod.fst
    let h := t.hook ready (v.1::rest)
    have fresh := List.nodup_cons.mp unique
    obtain ⟨routes,pos,count⟩ := ih s' fresh.2 (fun v mem => recorded v (List.mem_cons_of_mem _ mem))
    obtain ⟨eq,inc⟩ := moved t s v ready (recorded v List.mem_cons_self) (v.1::rest)
    refine ⟨?_,pos,?_⟩
    · change (send t s' vs).routes=rest.foldl (write h) (write h s.routes v.1)
      rw [←eq];exact routes
    · let test (r : Vector Route n) (x : Site n) := NativeDonorLedger.descends h (r.get x) x
      have match_ : rest.countP (test s'.routes)=rest.countP (test s.routes) := by
        apply List.countP_congr
        intro x listed
        have away : x≠v.1 := fun eq => fresh.1 (eq ▸ listed)
        simp only [test,s',unchanged t s v x away]
      change (send t s' vs).children=s.children+(v.1::rest).countP (test s.routes)
      change (send t s' vs).children=s'.children+rest.countP (test s'.routes) at count
      change (test s.routes v.1).toNat+s.children=s'.children at inc
      rw [count,match_,List.countP_cons]
      cases hit : test s.routes v.1 <;> simp [hit] at inc ⊢ <;> omega

private theorem stable (t : Target) (s : State n m) (xs : List (Vote n)) (x : Site n) (away : x∉xs.map Prod.fst) :
    (send t s xs).flags.get x=s.flags.get x := by
  induction xs generalizing s with
  | nil => rfl
  | cons a as ih =>
    have fresh : x≠a.1 ∧ x∉as.map Prod.fst := by simpa only [List.map_cons,List.mem_cons,not_or] using away
    change (send t (transfer t s a) as).flags.get x=_
    rw [ih _ fresh.2]
    exact (read_set s.flags a.1 x a.2).trans (ite_eq_right fresh.1)

theorem flags (t : Target) (s : State n m) (xs : List (Vote n)) (unique : (xs.map Prod.fst).Nodup)
    (v : Vote n) (seen : v∈xs) : (send t s xs).flags.get v.1=v.2 := by
  induction xs generalizing s with
  | nil => contradiction
  | cons a as ih =>
    have fresh := List.nodup_cons.mp unique
    change (send t (transfer t s a) as).flags.get _=_
    rcases List.mem_cons.mp seen with rfl|mem
    · rw [stable _ _ _ _ fresh.1]
      exact (read_set s.flags v.1 v.1 v.2).trans (ite_eq_left rfl)
    · exact ih _ fresh.2 mem

/-- Each per-ticket flag in the accounting hook is the answer recorded at
its own transfer. The online algorithm needs no future observation. -/
theorem reconciled (t : Target) (s : State n m) (xs : List (Vote n)) (unique : (xs.map Prod.fst).Nodup) :
    let next := send t s xs
    let tickets := xs.map Prod.fst
    let h := t.hook next.flags.get tickets
    next.routes=NativeOwnerLedger.deliver s.routes h ∧ next.position=NativeDonorBank.clear s.position tickets ∧
      next.children=s.children+NativeOwnerCounts.childCount s.routes h :=
  replay t _ xs s unique (flags t s xs unique)

end UndirectedSSSP.NativeSoftBodyOnlineOwner
