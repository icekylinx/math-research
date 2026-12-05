import NativeSoftBodyMoveProgress

/-! Deliver subordinate decreases and arrivals until the same ticket's
stored light prefix runs out. Each continuation is a new real donor move
and consumes the head of this prefix. Siblings are held by the outer
batch while this ticket is in flight. -/

noncomputable section
namespace UndirectedSSSP.NativeSoftBodyNestedMoves
open NativeSoftBodyGrowingDelivery (Shared note)
open NativeSoftBodyChildCells (Rack)
open NativeSoftBodyOnlineOwner (Target)
open NativeSoftBodyFrontierTransaction (Carry)
open NativeSoftBodyLightDirectory (Edge)

abbrev Move (n : Nat) := Target × Fin n × ℝ

def rack (s : Shared n m b) (r : Rack n) : Shared n m b :=
  {s with children:={s.children with rack:=r}}

def take (s : Shared n m b) : List (Move n) × Shared n m b :=
  (s.children.rack.moves,rack s {s.children.rack with moves:=[],visits:=s.children.rack.visits+1})

variable (owner : Fin n→Option (Fin b)) (fine : Fin n→ℝ→Bool)
variable (x : Fin n) (z : ℝ)

def step (s : Shared n m b) (t : Target) :=
  let start := (take s).2
  let sent := NativeSoftBodyGrowingDelivery.dispatch owner start t x z (fine x z)
  let out := take sent
  (out.2,out.1.head?.map Prod.fst)

theorem shortened (s : Shared n m b) (t next : Target) (seen : (step owner fine x z s t).2=some next) :
    ∃e,s.children.paths.get x=e::(step owner fine x z s t).1.children.paths.get x := by
  let start := (take s).2
  let sent := NativeSoftBodyGrowingDelivery.dispatch owner start t x z (fine x z)
  change sent.children.rack.moves.head?.map Prod.fst=some next at seen
  rcases NativeSoftBodyMoveProgress.dispatched owner start t x z (fine x z) with quiet | ⟨edge,tail,other,path,later,on⟩
  · change sent.children.rack.moves=[] at quiet
    rw [quiet] at seen
    contradiction
  · refine ⟨edge,?_⟩
    change s.children.paths.get x=edge::sent.children.paths.get x
    rw [show sent.children.paths.get x=tail from later]
    exact path

def loop : (path : List Edge) → (s : Shared n m b) → s.children.paths.get x=path → Target → Shared n m b × Nat
  | [],s,_,t => ((step owner fine x z s t).1,1)
  | edge::tail,s,path,t =>
    let out := step owner fine x z s t
    match hit : out.2 with
    | none => (out.1,1)
    | some child =>
      have next := shortened owner fine x z s t child hit
      have left : out.1.children.paths.get x=tail := by
        obtain ⟨e,same⟩ := next
        rw [path] at same
        exact (List.cons.inj same).2.symm
      let more := loop tail out.1 left child
      (more.1,more.2+1)

theorem terminal (s : Shared n m b) (t : Target) (nil : s.children.paths.get x=[]) :
    (step owner fine x z s t).2=none := by
  cases h : (step owner fine x z s t).2 with
  | none => rfl
  | some a =>
    obtain ⟨e,left⟩ := shortened owner fine x z s t a h
    rw [nil] at left;contradiction

theorem paid (path : List Edge) (s : Shared n m b) (read : s.children.paths.get x=path) (t : Target) :
    (loop owner fine x z path s read t).2≤path.length+1 := by
  induction path generalizing s t with
  | nil => exact le_rfl
  | cons e tail ih =>
    unfold loop
    dsimp only
    split
    · simp
    · apply Nat.succ_le_succ
      exact ih _ _ _

def one (s : Shared n m b) (e : Move n) := (loop owner fine e.2.1 e.2.2 (s.children.paths.get e.2.1) s rfl e.1).1

def drain (s : Shared n m b) : Shared n m b :=
  let batch := take s
  batch.1.foldl (one owner fine) batch.2

theorem kept (P : Carry n b→Prop) (post : ∀s,P s→∀x,P (note owner s x)) (s : Shared n m b)
    (ok : P s.carry) : P (drain owner fine s).carry := by
  have each (x : Fin n) (z : ℝ) (path : List Edge) (w : Shared n m b) (read : w.children.paths.get x=path)
      (t : Target) (h : P w.carry) : P (loop owner fine x z path w read t).1.carry := by
    induction path generalizing w t with
    | nil => exact NativeSoftBodyGrowingDelivery.dispatch_carry owner P post (take w).2 h t x z (fine x z)
    | cons e tail ih =>
      have first : P (step owner fine x z w t).1.carry :=
        NativeSoftBodyGrowingDelivery.dispatch_carry owner P post (take w).2 h t x z (fine x z)
      unfold loop
      dsimp only
      split
      · exact first
      · apply ih
        exact first
  have all (xs : List (Move n)) (w : Shared n m b) (ready : P w.carry) :
      P (xs.foldl (one owner fine) w).carry := by
    induction xs generalizing w with
    | nil => exact ready
    | cons e es ih => exact ih _ (each _ _ _ w rfl e.1 ready)
  exact all _ _ ok

end UndirectedSSSP.NativeSoftBodyNestedMoves
