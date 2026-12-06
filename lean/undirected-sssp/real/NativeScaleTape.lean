import ArchiveRoot
import NativeLevelGroups

/-! Section 6.2 scale tables. Each group builds a shared immutable stack
by actual additions. Children start at their parent's pointer and advance
down that stack using comparisons. Real division and real logarithms appear
only in the analysis. -/

noncomputable section
namespace UndirectedSSSP.NativeScaleTape

structure Tape where
  unit : ℝ
  smaller : List ℝ

def Tape.push (t : Tape) : Tape := ⟨t.unit+t.unit,t.unit::t.smaller⟩

inductive Ladder (base : ℝ) : Tape → Prop where
  | nil : Ladder base ⟨base,[]⟩
  | push {t : Tape} : Ladder base t → Ladder base t.push

theorem Ladder.power {base : ℝ} {t : Tape} (ok : Ladder base t) :
    t.unit=base*2^t.smaller.length := by
  induction ok with
  | nil => simp
  | push step ih =>
    simp only [Tape.push,List.length_cons,pow_succ]
    linarith

theorem Ladder.at_least {base : ℝ} {t : Tape} (ok : Ladder base t) (pos : 0<base) : base≤t.unit := by
  induction ok with
  | nil => rfl
  | push _ ih => change base≤_+_;linarith

structure Search where
  level : Tape
  comparisons : Nat

private theorem anti (w : ℝ) (positive : 0<w) (limit a b : ℝ) (step : a≤b) :
    ArchiveRoot.budget b limit w positive≤ArchiveRoot.budget a limit w positive := by
  apply Nat.find_min'
  have found := Nat.find_spec (WindowExhaustion.budget_exists a limit w positive)
  change limit≤a+(ArchiveRoot.budget a limit w positive:ℝ)*w at found
  change limit≤b+(ArchiveRoot.budget a limit w positive:ℝ)*w
  linarith

private theorem advance (base : ℝ) (positive : 0<base) (limit : ℝ) (t : Tape) (above : base≤t.unit)
    (room : t.unit+t.unit≤limit) :
    ArchiveRoot.budget t.push.unit limit base positive<ArchiveRoot.budget t.unit limit base positive :=
  (anti base positive limit (t.unit+base) t.push.unit (by change _≤t.unit+t.unit; linarith)).trans_lt
    (ArchiveRoot.advances t.unit limit base positive (by linarith))

def climb (base : ℝ) (positive : 0<base) (limit : ℝ) (t : Tape) (above : base≤t.unit) : Search :=
  if room : t.unit+t.unit≤limit then
    let more := climb base positive limit t.push (by change base≤t.unit+t.unit; linarith)
    ⟨more.level,more.comparisons+1⟩
  else ⟨t,1⟩
termination_by ArchiveRoot.budget t.unit limit base positive
decreasing_by exact advance base positive limit t above room

theorem climbed (base : ℝ) (pos : 0<base) (limit : ℝ) (t : Tape) (above : base≤t.unit)
    (ok : Ladder base t) (fits : t.unit≤limit) :
    let done := climb base pos limit t above
    Ladder base done.level ∧ done.level.unit≤limit ∧ limit<done.level.unit+done.level.unit ∧
      done.comparisons+t.smaller.length=done.level.smaller.length+1 := by
  rw [climb.eq_def]
  split
  · rename_i room
    obtain ⟨built,lower,upper,count⟩ := climbed base pos limit t.push (by change base≤t.unit+t.unit;linarith) ok.push room
    refine ⟨built,lower,upper,?_⟩
    dsimp only at count ⊢
    change _+(t.smaller.length+1)=_ at count
    omega
  · rename_i end_
    exact ⟨ok,fits,lt_of_not_ge end_,Nat.add_comm 1 _⟩
termination_by ArchiveRoot.budget t.unit limit base pos
decreasing_by exact advance base pos limit t above ‹_›

/-- Safe total search also on an empty tail. The invariant places the
positive table base below every child request in this connected component. -/
def descend (target : ℝ) (u : ℝ) : List ℝ → Search
  | [] => ⟨⟨u,[]⟩,1⟩
  | v::vs =>
    if u≤target then ⟨⟨u,v::vs⟩,1⟩ else
      let lower := descend target v vs
      ⟨lower.level,lower.comparisons+1⟩

theorem descended {base : ℝ} (_basePos : 0<base) (target : ℝ) (low : base≤target) {t : Tape}
    (ok : Ladder base t) (high : target<t.unit+t.unit) :
    let done := descend target t.unit t.smaller
    Ladder base done.level ∧ done.level.unit≤target ∧ target<done.level.unit+done.level.unit ∧
      done.comparisons+done.level.smaller.length=t.smaller.length+1 ∧ done.level.smaller.length≤t.smaller.length := by
  induction ok with
  | nil => exact ⟨.nil,low,high,rfl,le_rfl⟩
  | @push t ok ih =>
    cases found : decide (t.push.unit≤target) with
    | true =>
      have fits : t.unit+t.unit≤target := of_decide_eq_true found
      simpa only [Tape.push,descend,ite_eq_left fits] using (show Ladder base t.push ∧ t.push.unit≤target ∧
        target<t.push.unit+t.push.unit ∧ 1+t.push.smaller.length=t.push.smaller.length+1 ∧
        t.push.smaller.length≤t.push.smaller.length from ⟨ok.push,fits,high,by omega,le_rfl⟩)
    | false =>
      have next : target<t.unit+t.unit := lt_of_not_ge (of_decide_eq_false found)
      obtain ⟨built,ready,end_,count,small⟩ := ih next
      simp only [Tape.push,descend,ite_eq_right (not_le.mpr next),List.length_cons]
      exact ⟨built,ready,end_,by omega,by omega⟩

/-- A downward search is charged only for the levels it actually crosses.
The additional unit is the final test on its selected stack cell. -/
theorem crossed {base : ℝ} (basePos : 0<base) (target : ℝ) (low : base≤target) {t : Tape}
    (ok : Ladder base t) (high : target<t.unit+t.unit) :
    let done := descend target t.unit t.smaller
    let k := t.smaller.length-done.level.smaller.length
    done.comparisons=k+1 ∧ t.unit=done.level.unit*2^k ∧ (k:ℝ)*done.level.unit≤t.unit := by
  let done := descend target t.unit t.smaller
  let k := t.smaller.length-done.level.smaller.length
  obtain ⟨built,_,_,count,small⟩ := descended basePos target low ok high
  have power : t.unit=done.level.unit*2^k := by
    rw [ok.power,show done.level.unit=base*2^done.level.smaller.length from built.power,mul_assoc,←pow_add]
    congr 2
    change _=_+(t.smaller.length-done.level.smaller.length)
    change done.level.smaller.length≤t.smaller.length at small
    omega
  have size_ : (k:ℝ)≤2^k := by exact_mod_cast (Nat.lt_two_pow_self (n:=k)).le
  have nonneg : 0≤done.level.unit := basePos.le.trans (built.at_least basePos)
  change done.comparisons=k+1 ∧ t.unit=done.level.unit*2^k ∧ (k:ℝ)*done.level.unit≤t.unit
  exact ⟨by dsimp [k,done] at *;omega,power,by rw [power,mul_comm (k:ℝ)]; exact mul_le_mul_of_nonneg_left size_ nonneg⟩

end UndirectedSSSP.NativeScaleTape
