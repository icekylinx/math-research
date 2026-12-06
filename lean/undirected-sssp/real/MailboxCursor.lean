import SSSP.DyadicMailbox
import RealWeights

/-! Numeric ranges and decreases in a handled dyadic nearest-mark mailbox.
The cursor follows preceding handles and tests their actual right deadlines.
Redistributing a record on a split tests only the new left child's endpoint. -/
namespace UndirectedSSSP.MailboxCursor
open UndirectedSSSP.DyadicMailbox (Piece Move Moves potential)
open scoped NNReal
abbrev W := NNReal

noncomputable section

structure Cell where
  start : Nat
  shape : Piece
  deriving DecidableEq

def past (c : Cell) := c.start+2^c.shape.height
def last (c : Cell) := past c-1

def child (start h : Nat) (right : Bool) : Cell :=
  ⟨if right then start+2^h else start,⟨h,right⟩⟩

@[simp] theorem last_right (a h : Nat) (r : Bool) : last (child a h true)=last ⟨a,⟨h+1,r⟩⟩ := by
  simp only [last,past,child,if_true,pow_succ]; omega

@[simp] theorem last_left (a h : Nat) : last (child a h false)=a+2^h-1 := rfl

theorem left_before (a h : Nat) : last (child a h false)<last (child a h true) := by
  have positive := Nat.two_pow_pos h
  simp [last,past,child]; omega

/-- Split the front subdivision. Once cut is monotone, selecting the right
child means every earlier slot in the left child misses the true price. -/
def onSplit (cut : Nat → W) (a h : Nat) (price : W) : Cell :=
  if price ≤ cut (last (child a h false)) then child a h false else child a h true

theorem split_correct (cut : Nat → W) (inc : Monotone cut) (a h : Nat) (r : Bool) (price : W)
    (covers : price ≤ cut (last ⟨a,⟨h+1,r⟩⟩)) :
    price ≤ cut (last (onSplit cut a h price)) ∧
    (∀ j, a≤j → j < (onSplit cut a h price).start → cut j < price) ∧
    Move ⟨h+1,r⟩ (onSplit cut a h price).shape := by
  by_cases left : price ≤ cut (last (child a h false))
  · rw [onSplit,if_pos left]
    exact ⟨left,fun j lo hi => (Nat.not_lt_of_ge lo hi).elim,.lower (Nat.lt_succ_self h)⟩
  · rw [onSplit,if_neg left]
    refine ⟨(last_right a h r).symm ▸ covers,?_,.lower (Nat.lt_succ_self h)⟩
    intro j _ below
    apply lt_of_le_of_lt (b := cut (last (child a h false))) _ (lt_of_not_ge left)
    apply inc
    change j<a+2^h at below
    rw [last_left]; omega

structure Result where
  here : Cell
  earlier : List Cell
  moves : Nat
  tests : Nat

/-- Earlier pieces are a backward linked list, nearest piece first. A
nonmoving decrease tests at most its immediately preceding right boundary. -/
def reprice (cut : Nat → W) (price : W) (here : Cell) : List Cell → Result
  | [] => ⟨here,[],0,0⟩
  | prev::rest =>
    if price ≤ cut (last prev) then
      let r := reprice cut price prev rest
      ⟨r.here,r.earlier,r.moves+1,r.tests+1⟩
    else ⟨here,prev::rest,0,1⟩

private theorem by_potential {a b : Piece} (less : potential b < potential a) : Move a b := by
  by_cases height : b.height<a.height
  · exact .lower height
  · cases a with | mk ah ar =>
      cases b with | mk bh br =>
        cases ar <;> cases br <;> simp [potential] at less height <;> try omega
        obtain rfl : ah=bh := by omega
        exact .siblings _

private theorem prepend {a b c : Piece} {n} (first : Move a b) (rest : Moves b n c) : Moves a (n+1) c := by
  induction rest with
  | idle => exact .next (.idle _) first
  | next _ step ih => exact .next ih step

/-- Every *performed* cursor traversal is a real dyadic potential decrease.
The result names the earliest qualifying remaining piece and includes the
executed numeric comparison count. -/
theorem reprice_correct (cut : Nat → W) (inc : Monotone cut) (price : W) (here : Cell) (back : List Cell)
    (time : (here::back).Pairwise (fun a b => last b ≤ last a))
    (order : (here::back).Pairwise (fun a b => potential b.shape < potential a.shape))
    (admissible : price ≤ cut (last here)) :
    let out := reprice cut price here back
    price ≤ cut (last out.here) ∧ (∀ earlier ∈ out.earlier, cut (last earlier)<price) ∧
      Moves here.shape out.moves out.here.shape ∧ out.tests ≤ out.moves+1 := by
  induction back generalizing here with
  | nil => exact ⟨admissible,by simp [reprice],.idle _,by simp [reprice]⟩
  | cons prev back ih =>
    by_cases cross : price ≤ cut (last prev)
    · obtain ⟨hit,first,log,fuel⟩ := ih prev (List.pairwise_cons.mp time).2 (List.pairwise_cons.mp order).2 cross
      simp only [reprice,if_pos cross]
      refine ⟨hit,first,prepend (by_potential ((List.pairwise_cons.mp order).1 _ List.mem_cons_self)) log,?_⟩
      omega
    · simp only [reprice,if_neg cross]
      refine ⟨admissible,?_,.idle _,by decide⟩
      intro earlier mem
      rcases List.mem_cons.mp mem with rfl | older
      · exact lt_of_not_ge cross
      · exact (inc ((List.pairwise_cons.mp (List.pairwise_cons.mp time).2).1 _ older)).trans_lt (lt_of_not_ge cross)

/-- Taking all successive real update histories costs at most one unit of
initial potential per successful movement. A failed/nonmoving test is the
single baseline charge to its decrease request. -/
inductive Transactions : Piece → Nat → Nat → Piece → Prop
  | nil (p) : Transactions p 0 0 p
  | extend : Transactions a operations tests b → Moves b movements c →
      ownTests ≤ movements+1 → Transactions a (operations+1) (tests+ownTests) c

theorem Transactions.amortized {a b : Piece} {operations tests : Nat} (log : Transactions a operations tests b) :
    tests + potential b ≤ operations+potential a := by
  induction log with
  | nil => omega
  | extend _ moves count ih => have paid := DyadicMailbox.record_bound moves; omega

/-- A full box record starts at its padded root. Across all its future
real split/left traversals, only twice the root height is available. -/
theorem root_updates (h : Nat) {b : Piece} {requests tests : Nat} (log : Transactions ⟨h,false⟩ requests tests b) :
    tests ≤ requests + 2*h := by
  have bound := log.amortized
  simp [potential] at bound
  omega

/-- Consecutive numerical dyadic pieces cover a half-open integer interval. -/
inductive Tiled : Nat → List Cell → Nat → Prop
  | empty (a) : Tiled a [] a
  | cell (c : Cell) : Tiled (past c) cs hi → Tiled c.start (c::cs) hi

theorem Tiled.contains {lo hi : Nat} {cs : List Cell} (tape : Tiled lo cs hi)
    (j : Nat) (left : lo≤j) (right : j<hi) : ∃ c∈cs, c.start≤j ∧ j≤last c := by
  induction tape with
  | empty => omega
  | @cell cs hi c tail ih =>
    by_cases early : j<past c
    · exact ⟨c,List.mem_cons_self,left,by unfold last; omega⟩
    · obtain ⟨r,hr,fr,upto⟩ := ih (Nat.le_of_not_gt early) right
      exact ⟨r,List.mem_cons_of_mem _ hr,fr,upto⟩

theorem Tiled.before {lo hi : Nat} (ls : List Cell) (c : Cell) (rs : List Cell)
    (tape : Tiled lo (ls++c::rs) hi) : Tiled lo ls c.start := by
  induction ls generalizing lo with
  | nil => cases tape; exact .empty _
  | cons a ls ih => cases tape with | cell _ tail => exact .cell a (ih tail)

theorem reprice_tiles (cut : Nat → W) (price : W) (front : Nat) (here : Cell) (back : List Cell)
    (tape : Tiled front back.reverse here.start) :
    let out := reprice cut price here back
    Tiled front out.earlier.reverse out.here.start := by
  induction back generalizing here with
  | nil => exact tape
  | cons c cs ih =>
    by_cases yes : price ≤ cut (last c)
    · simp only [reprice,if_pos yes]
      apply ih c
      exact Tiled.before cs.reverse c [] (by simpa using tape)
    · simpa [reprice,yes] using tape

/-- Every unprocessed slot strictly before the returned cell really misses
the price. This derives slot minimality from its concrete tiling and the
boundary comparisons performed by the cursor. -/
theorem first_cell (cut : Nat → W) (inc : Monotone cut) (price : W) (front : Nat) (here : Cell) (back : List Cell)
    (tape : Tiled front back.reverse here.start)
    (time : (here::back).Pairwise (fun a b => last b ≤ last a))
    (order : (here::back).Pairwise (fun a b => potential b.shape < potential a.shape))
    (ok : price≤cut (last here)) :
    let out := reprice cut price here back
    price≤cut (last out.here) ∧ ∀ j, front≤j → j<out.here.start → cut j<price := by
  have sound := reprice_correct cut inc price here back time order ok
  refine ⟨sound.1,?_⟩
  intro j frontJ before
  obtain ⟨p,belongs,_,hi⟩ := (reprice_tiles cut price front here back tape).contains j frontJ before
  exact (inc hi).trans_lt (sound.2.1 _ (List.mem_reverse.mp belongs))

end
end UndirectedSSSP.MailboxCursor
