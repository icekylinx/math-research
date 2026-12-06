import Std

/-! A pending suffix of a perfect dyadic tree is a sequence of pieces with
strictly increasing height. Exposing its first deadline produces the leftmost
leaf and one right sibling at each lower height. The numerical potential also
distinguishes the first two siblings of equal height. -/
namespace UndirectedSSSP.DyadicMailbox

structure Piece where
  height : Nat
  right : Bool
  deriving Repr, DecidableEq

def potential (p : Piece) := 2*p.height + p.right.toNat

/-- Siblings to the right of the leftmost path, in deadline order. -/
def siblings : Nat → List Piece
  | 0 => []
  | h+1 => siblings h ++ [⟨h,true⟩]

def exposed (p : Piece) : List Piece :=
  match p.height with
  | 0 => [p]
  | _+1 => ⟨0,false⟩ :: siblings p.height

theorem siblings_height {h : Nat} {p : Piece} (mem : p ∈ siblings h) :
    p.height < h ∧ p.right = true := by
  induction h with
  | zero => simp [siblings] at mem
  | succ h ih =>
    simp only [siblings, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with old | rfl
    · exact ⟨Nat.lt.step (ih old).1, (ih old).2⟩
    · exact ⟨Nat.lt_succ_self _,rfl⟩

theorem siblings_order (h : Nat) : (siblings h).Pairwise (fun a b => a.height < b.height) := by
  induction h with
  | zero => exact .nil
  | succ h ih =>
    apply List.pairwise_append.mpr
    refine ⟨ih, by simp, ?_⟩
    intro a ha b hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    subst b
    exact (siblings_height ha).1

theorem lower_height_lower_potential {a b : Piece} (h : a.height < b.height) :
    potential a < potential b := by
  cases a with | mk ah ar =>
    cases b with | mk bh br =>
      cases ar <;> cases br <;> simp_all [potential] <;> omega

theorem after_front (p : Piece) (rest : List Piece)
    (inv : (p :: rest).Pairwise (fun a b => a.height < b.height)) :
    ((exposed p).tail ++ rest).Pairwise (fun a b => a.height < b.height) := by
  cases p with
  | mk h r =>
    cases h with
    | zero => simpa [exposed] using inv.tail
    | succ h =>
      simp only [exposed, List.tail_cons]
      apply List.pairwise_append.mpr
      refine ⟨siblings_order _, inv.tail, ?_⟩
      intro a ha b hb
      have hab := (siblings_height ha).1
      have hhb := (List.pairwise_cons.mp inv).1 _ hb
      exact Nat.lt_trans hab hhb

/-- Every leftward pointer traversal in the exposed suffix decreases the
potential, including equality of heights at the two front siblings. -/
theorem exposed_order (p : Piece) (rest : List Piece)
    (inv : (p :: rest).Pairwise (fun a b => a.height < b.height)) :
    (exposed p ++ rest).Pairwise (fun a b => potential a < potential b) := by
  cases p with
  | mk h r =>
    cases h with
    | zero =>
      simpa [exposed] using inv.imp (fun hp => lower_height_lower_potential hp)
    | succ h =>
      simp only [exposed, List.cons_append, List.pairwise_cons]
      refine ⟨?_, ?_⟩
      · intro b hb
        rcases List.mem_append.mp hb with sib | later
        · have bit := (siblings_height sib).2
          simp [potential, bit]
        · apply lower_height_lower_potential
          have hr := (List.pairwise_cons.mp inv).1 _ later
          exact Nat.lt_trans (Nat.zero_lt_succ h) hr
      · have hh := after_front ⟨h+1,r⟩ rest inv
        simp only [exposed, List.tail_cons] at hh
        exact hh.imp (fun hp => lower_height_lower_potential hp)

inductive Move : Piece → Piece → Prop where
  | lower {a b} (smaller : b.height < a.height) : Move a b
  | siblings (h : Nat) : Move ⟨h,true⟩ ⟨h,false⟩

theorem Move.decreases {a b : Piece} (m : Move a b) : potential b < potential a := by
  cases m with
  | lower h => exact lower_height_lower_potential h
  | siblings h => simp [potential]

inductive Moves : Piece → Nat → Piece → Prop where
  | idle (a : Piece) : Moves a 0 a
  | next {a b c k} (prior : Moves a k b) (step : Move b c) : Moves a (k+1) c

theorem record_bound {a b : Piece} {k : Nat} (history : Moves a k b) :
    k + potential b ≤ potential a := by
  induction history with
  | idle => omega
  | next _ step ih => have := step.decreases; omega

end UndirectedSSSP.DyadicMailbox
