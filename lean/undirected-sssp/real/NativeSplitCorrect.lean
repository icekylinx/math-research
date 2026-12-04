import NativeSplitBinding
import NativeSplitPotential

/-! Complete the base split--findmin state transition. The two new
intervals have exact handle ownership and attained minima, every disjoint
old interval keeps its winner, and later decreases remain licensed. -/

noncomputable section
namespace UndirectedSSSP.NativeSplitCorrect

open NativeSplitPieces (Piece cover)
open NativeSplitPaint (first)
open NativeSplitBase (Tape split current subcap top carve)
open NativeSplitLayout (Full Segment Inside)
open NativeSplitBinding (Range bind tiles)
open NativeSplitRegisters (put)

def Safe (s : Tape h) := Full s ∧ NativeSplitRegisters.Ready s.cells.regs

theorem first_state (h : Nat) (prices : Vector NativeSplitRegisters.Price (2^h)) : Safe (NativeSplitBase.initial h prices) :=
  ⟨NativeSplitLayout.initial h prices,NativeSplitBase.initial_ready h prices⟩

theorem decreased (s : Tape h) (valid : Safe s) (i : Fin (2^h)) (v : ℝ) : Safe (NativeSplitBase.decrease s i v) := by
  refine ⟨?_,(NativeSplitRegisters.decreased s.cells.regs valid.2 i v).1⟩
  intro x
  obtain ⟨lo,hi,seg,hit⟩ := valid.1 x
  exact ⟨lo,hi,⟨seg.nonempty,seg.stop,seg.limit,seg.member,seg.height,seg.owner⟩,hit⟩

private theorem separated {s : Tape h} {a b : Fin (2^h)} {u v : Nat} (one : Segment s a u) (two : Segment s b v)
    (different : a≠b) : NativeSplitBinding.Disjoint a.val u b.val v := by
  by_contra non
  unfold NativeSplitBinding.Disjoint at non
  have x : b.val<u ∧ a.val<v := by omega
  by_cases left : a.val≤b.val
  · exact different ((one.find b ⟨left,x.1⟩).1.symm.trans (two.find b ⟨le_rfl,two.nonempty⟩).1)
  · exact different ((one.find a ⟨le_rfl,one.nonempty⟩).1.symm.trans (two.find a ⟨by omega,x.2⟩).1)

private theorem keep {s : Tape h} {a : Fin (2^h)} {hi : Nat} (outside : Range s.cells a hi) (p : Piece) (k : Nat)
    (lo stop : Nat) (subrange : lo≤p.start ∧ p.stop≤stop) (apart : NativeSplitBinding.Disjoint a.val hi lo stop) :
    Range (carve p k s.cells).state a hi := by
  have unchanged := NativeSplitSurvivors.stationary p k s.cells
  obtain ⟨price,tags,mins⟩ := unchanged
  refine ⟨outside.nonempty,outside.bounded,?_,?_,?_,?_⟩
  · intro q m
    have bounds := (NativeSplitPieces.partition a.val hi (top h)).1 q m
    apply NativeSplitSurvivors.spared k (outside.saved q m)
    intro x hit miss
    have old : a.val≤x ∧ x<hi := ⟨bounds.2.2.1.trans hit.1,hit.2.trans_le bounds.2.2.2.1⟩
    have cur : lo≤x ∧ x<stop := ⟨subrange.1.trans miss.1,miss.2.trans_le subrange.2⟩
    rcases apart with le|le <;> omega
  · intro q m;rw [tags];exact outside.owner q m
  · rw [mins];exact outside.winner
  · intro x hit;rw [mins,price];exact outside.minimum x hit

private def replacement (s : Tape h) (i g : Fin (2^h)) (stop : Nat) : Tape h :=
  let changed := (carve (current s i) i.val s.cells).state
  ⟨bind (bind changed g i.val) i stop,put (put s.ends g i.val) i stop⟩

private theorem updated (s : Tape h) (i g : Fin (2^h)) (stop : Nat) (found : s.cells.regs.group i=g)
    (bound : s.ends.get g=stop) (within : g.val<i.val ∧ i.val<stop) :
    (split s i).state=replacement s i g stop := by
  subst g;subst stop
  simp only [split,within]
  rfl

private theorem skipped (s : Tape h) (i g : Fin (2^h)) (stop : Nat) (found : s.cells.regs.group i=g)
    (bound : s.ends.get g=stop) (empty : ¬(g.val<i.val ∧ i.val<stop)) : (split s i).state=s := by
  subst g;subst stop
  simp only [split]
  split
  · rename_i yes;exact False.elim (empty yes)
  · rfl

/-- Ownership after the actual executing cut, expressed against the old
numeric range. Both subintervals get their own dense start register. -/
theorem divided {s : Tape h} (valid : Safe s) {g : Fin (2^h)} {stop} (old : Segment s g stop)
    (i : Fin (2^h)) (inside : g.val<i.val ∧ i.val<stop) :
    let out := (split s i).state
    Range out.cells g i.val ∧ Range out.cells i stop ∧ out.ends.get g=i.val ∧ out.ends.get i=stop := by
  let p := current s i
  let changes := (carve p i.val s.cells).state
  have hi := (old.find i ⟨inside.1.le,inside.2⟩).1
  have end_ := old.limit
  have heads : i≠g := fun eq => (not_lt_of_ge (le_of_eq (congrArg Fin.val eq))) inside.1
  have namedL (q) (m : q∈tiles h g.val i.val) :=
    NativeSplitSurvivors.recovered valid.1 valid.2 old i ⟨inside.1.le,inside.2⟩ (Or.inl m)
  have namedR (q) (m : q∈tiles h i.val stop) :=
    NativeSplitSurvivors.recovered valid.1 valid.2 old i ⟨inside.1.le,inside.2⟩ (Or.inr m)
  let l := bind changes g i.val
  let r := bind l i stop
  have left := NativeSplitBinding.assigned changes g i.val inside.1 i.isLt.le namedL
  have right := NativeSplitBinding.assigned l i stop inside.2 old.stop
    (fun q m => NativeSplitBinding.unchanged changes g i.val (namedR q m))
  have keepLeft := NativeSplitBinding.unrelated left i stop inside.2 (.inl le_rfl)
  dsimp only
  rw [updated s i g stop hi end_ inside]
  dsimp only [replacement]
  exact ⟨keepLeft,right,by simp [heads],by simp⟩

/-- Every other interval keeps its original piece owners and attained
winner exactly when the current interval is cut. -/
theorem unaffected {s : Tape h} (valid : Safe s) {g other : Fin (2^h)} {stop z : Nat}
    (active : Segment s g stop) (i : Fin (2^h)) (inside : g.val<i.val ∧ i.val<stop)
    (previous : Segment s other z) (same : other≠g) :
    Range (split s i).state.cells other z ∧ (split s i).state.ends.get other=z := by
  have inHome : Inside g.val stop i := ⟨inside.1.le,inside.2⟩
  have here := (active.find i inHome).1
  have limit := active.limit
  let piece := current s i
  have origin := (active.find i inHome).2.1
  have bounds := (NativeSplitPieces.partition g.val stop (top h)).1 piece origin
  have separate := separated previous active same
  have otherFirst : NativeSplitBinding.Disjoint other.val z g.val i.val := by
    rcases separate with low|high
    · exact .inl low
    · exact .inr (inside.2.le.trans high)
  have otherLast : NativeSplitBinding.Disjoint other.val z i.val stop := by
    rcases separate with low|high
    · exact .inl (low.trans inside.1.le)
    · exact .inr high
  have distinct : i≠other := by
    intro eq
    have bad := NativeSplitBinding.apart separate (x:=i) (by rw [eq];exact ⟨le_rfl,previous.nonempty⟩) inHome
    exact bad
  have original := NativeSplitBinding.before valid.1 valid.2 previous
  have survived := keep original piece i.val g.val stop ⟨bounds.2.2.1,bounds.2.2.2.1⟩ separate
  have first := NativeSplitBinding.unrelated survived g i.val inside.1 otherFirst
  have both := NativeSplitBinding.unrelated first i stop inside.2 otherLast
  constructor
  · rw [updated s i g stop here limit inside];exact both
  · rw [updated s i g stop here limit inside]
    change (put (put s.ends g i.val) i stop).get other=z
    simp [distinct,Ne.symm same,previous.limit]

/-- The left endpoint of an existing interval makes no alteration. -/
theorem boundary {s : Tape h} {g : Fin (2^h)} {stop : Nat} (active : Segment s g stop) :
    (split s g).state=s :=
  skipped s g g stop (active.find g ⟨le_rfl,active.nonempty⟩).1 active.limit (fun yes => (Nat.lt_irrefl _) yes.1)

/-- The complete representation invariant is preserved by a genuine,
boundary or repeated split. The caller only supplies its existing tape. -/
theorem split_valid (s : Tape h) (valid : Safe s) (i : Fin (2^h)) : Safe (split s i).state := by
  obtain ⟨g,stop,active,inHome⟩ := valid.1 i
  have here := (active.find i inHome).1
  have limit := active.limit
  by_cases fresh : g.val<i.val
  · have inside : g.val<i.val ∧ i.val<stop := ⟨fresh,inHome.2⟩
    obtain ⟨l,r,limL,limR⟩ := divided valid active i inside
    apply NativeSplitBinding.after
    intro x
    obtain ⟨other,z,previous,site⟩ := valid.1 x
    by_cases same : other=g
    · subst other
      have sameEnd : z=stop := previous.limit.symm.trans active.limit
      subst z
      by_cases before : x.val<i.val
      · exact ⟨g,i.val,l,limL,site.1,before⟩
      · exact ⟨i,stop,r,limR,le_of_not_gt before,site.2⟩
    · have outside := unaffected valid active i inside previous same
      exact ⟨other,z,outside.1,outside.2,site⟩
  · have off : ¬(g.val<i.val ∧ i.val<stop) := fun yes => fresh yes.1
    rw [skipped s i g stop here limit off]
    exact valid

end UndirectedSSSP.NativeSplitCorrect
