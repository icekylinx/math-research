import NativeScaleTape

/-! Build the scale-table components of the actual merge tree. A bottom-up
pass stores each certificate subtree's reserve and its least linked height.
A downward pass shares the computed doubling stack across linked nodes. -/

noncomputable section
namespace UndirectedSSSP.NativeScaleRoots

open scoped NNReal
open NativeMergeHierarchy (Link Tree)
open NativeScaleTape (Tape Ladder Search)

structure Metric where
  height : ℝ
  positive : 0<height
  length : ℝ≥0

structure Node where
  metric : Metric
  span : ℝ
  reserve : metric.height≤span
  base : ℝ
  positive : 0<base
  below : base≤metric.height

def root : Tree n I W → Option W
  | .leaf _ => none
  | .join _ e _ => some e.height

def mass (t : Tree n I Node) := (root t).elim 0 Node.span

private theorem mass_pos (t : Tree n I Node) : 0≤mass t := by
  cases t with
  | leaf => rfl
  | join l e r => exact e.height.metric.positive.le.trans e.height.reserve

/-- A disconnected child starts a fresh component with its own minimum. -/
def contribution (parent : ℝ) (t : Tree n I Node) : ℝ :=
  (root t).elim parent (fun x => if parent≤4*x.span then x.base else parent)

private theorem contribution_pos (p : Metric) (t : Tree n I Node) : 0<contribution p.height t := by
  cases t with
  | leaf => exact p.positive
  | join l e r =>
    change 0<(if p.height≤4*e.height.span then e.height.base else p.height)
    split <;> first | exact e.height.positive | exact p.positive

def compute (C : Nat) (reserve : 0<C) (m : Metric) (l r : Tree n I Node) : Node :=
  let span := (C:ℝ)*(m.height+m.length)+mass l+mass r
  let b := min m.height (min (contribution m.height l) (contribution m.height r))
  ⟨m,span,by
    have big : (1:ℝ)≤C := by exact_mod_cast reserve
    have positive := m.positive
    have a := mass_pos l
    have b := mass_pos r
    have length := m.length.coe_nonneg
    dsimp [span]
    nlinarith [mul_nonneg (sub_nonneg.mpr big) (add_nonneg positive.le length)],b,
    lt_min m.positive (lt_min (contribution_pos m l) (contribution_pos m r)),min_le_left ..⟩

def prepare (C : Nat) (reserve : 0<C) : Tree n I Metric → Tree n I Node
  | .leaf x => .leaf x
  | .join l e r =>
    let left := prepare C reserve l
    let right := prepare C reserve r
    .join left ⟨e.tail,e.head,e.id,compute C reserve e.height left right⟩ right

theorem leaves (C : Nat) (reserve : 0<C) (t : Tree n I Metric) : (prepare C reserve t).leaves=t.leaves := by
  induction t with
  | leaf => rfl
  | join l e r il ir => simp only [prepare,Tree.leaves,il,ir]

def physicalMass (t : Tree n I Metric) := ((t.links.map (fun e => e.height.height+(e.height.length:ℝ))).sum)

theorem actual_mass (C : Nat) (reserve : 0<C) (t : Tree n I Metric) :
    mass (prepare C reserve t)=(C:ℝ)*physicalMass t := by
  induction t with
  | leaf => simp [mass,prepare,root,physicalMass,Tree.links]
  | join l e r il ir =>
    change (C:ℝ)*(e.height.height+e.height.length)+mass (prepare C reserve l)+mass (prepare C reserve r)=_
    rw [il,ir]
    simp [physicalMass,Tree.links,List.map_append,List.sum_append]
    ring

structure Header where
  height : ℝ
  base : ℝ
  tape : Tape

structure Good (h : Header) : Prop where
  positive : 0<h.base
  ladder : Ladder h.base h.tape
  lower : h.tape.unit≤h.height
  upper : h.height<h.tape.unit+h.tape.unit

structure Level where
  node : Node
  now : Header
  built : Nat
  descended : Nat

def fresh (d : Node) : Level :=
  let top := NativeScaleTape.climb d.base d.positive d.metric.height ⟨d.base,[]⟩ le_rfl
  ⟨d,⟨d.metric.height,d.base,top.level⟩,top.comparisons,0⟩

def select (d : Node) : Option Header → Level
  | none => fresh d
  | some p =>
    if p.height≤4*d.span then
      let chosen := NativeScaleTape.descend d.metric.height p.tape.unit p.tape.smaller
      ⟨d,⟨d.metric.height,p.base,chosen.level⟩,0,chosen.comparisons⟩
    else fresh d

def Context (d : Node) : Option Header → Prop
  | none => True
  | some p => Good p ∧ d.metric.height≤p.height ∧ (p.height≤4*d.span → p.base≤d.base)

structure Relations (d : Node) (p : Header) (s : Level) : Prop where
  spacing : s.now.tape.unit=p.tape.unit ∨ s.now.tape.unit+s.now.tape.unit≤p.tape.unit
  normalized : (∃ m : Nat,p.tape.unit=(m:ℝ)*s.now.tape.unit) ∨ 2*d.span<p.tape.unit
  same : s.now.tape.unit=p.tape.unit → s.descended=1
  downward : (s.descended:ℝ)≤1+4*d.span/s.now.tape.unit

private theorem new_level (d : Node) :
    Good (fresh d).now ∧ (fresh d).now.base=d.base ∧ (fresh d).built=(fresh d).now.tape.smaller.length+1 := by
  obtain ⟨ladder,lo,hi,fee⟩ := NativeScaleTape.climbed d.base d.positive d.metric.height ⟨d.base,[]⟩ le_rfl .nil d.below
  exact ⟨⟨d.positive,ladder,lo,hi⟩,rfl,by simpa [fresh] using fee⟩

theorem selected (d : Node) (parent : Option Header) (actual : Context d parent) :
    let s := select d parent
    Good s.now ∧ s.now.base≤d.base ∧ s.now.height=d.metric.height ∧ s.node=d ∧
      (∀ p,parent=some p → Relations d p s) := by
  cases parent with
  | none =>
    obtain ⟨good,base,_⟩ := new_level d
    exact ⟨good,base.le,rfl,rfl,by simp⟩
  | some p =>
    obtain ⟨good,ordered,floor_⟩ := actual
    by_cases linked : p.height≤4*d.span
    · have low := (floor_ linked).trans d.below
      have hi := ordered.trans_lt good.upper
      let down := NativeScaleTape.descend d.metric.height p.tape.unit p.tape.smaller
      obtain ⟨ladder,under,over,counts,size⟩ := NativeScaleTape.descended good.positive _ low good.ladder hi
      obtain ⟨steps,ratio,paid⟩ := NativeScaleTape.crossed good.positive _ low good.ladder hi
      let k := p.tape.smaller.length-down.level.smaller.length
      change down.comparisons=k+1 at steps
      change p.tape.unit=down.level.unit*2^k at ratio
      change (k:ℝ)*down.level.unit≤p.tape.unit at paid
      have positive : 0<down.level.unit := good.positive.trans_le (ladder.at_least good.positive)
      simp only [select,linked,↓reduceIte]
      refine ⟨⟨good.positive,ladder,under,over⟩,floor_ linked,trivial,trivial,?_⟩
      rintro q eq
      obtain rfl := Option.some.inj eq
      refine ⟨?_,.inl ⟨2^k,by simpa [mul_comm] using ratio⟩,?_,?_⟩
      · cases hk : k with
        | zero => exact .inl (by simpa [hk] using ratio.symm)
        | succ j =>
          have pow : (2:ℝ)≤2^k := by rw [hk]; simpa using pow_le_pow_right₀ (a:=(2:ℝ)) (by norm_num) (Nat.succ_le_succ (Nat.zero_le j))
          right
          change down.level.unit+down.level.unit≤p.tape.unit
          rw [ratio]
          nlinarith [mul_nonneg positive.le (sub_nonneg.mpr pow)]
      · intro equal
        have at_ : down.level.unit=p.tape.unit := equal
        rw [←at_] at ratio
        have pow : (2:ℝ)^k=1 := by nlinarith [positive]
        have zero : k=0 := by
          by_contra! pos
          have two : (2:ℝ)≤2^k := by simpa using pow_le_pow_right₀ (a:=(2:ℝ)) (by norm_num) (show 1≤k by omega)
          linarith
        simpa [zero] using steps
      · change (down.comparisons:ℝ)≤1+4*d.span/down.level.unit
        rw [steps,Nat.cast_add,Nat.cast_one]
        have charge := (le_div_iff₀ positive).mpr ((paid.trans good.lower).trans linked)
        linarith
    · obtain ⟨child,base,_⟩ := new_level d
      simp only [select,ite_eq_right linked]
      refine ⟨child,base.le,rfl,rfl,?_⟩
      rintro q eq
      obtain rfl := Option.some.inj eq
      have narrow : 2*d.span<p.tape.unit := by linarith [lt_of_not_ge linked,good.upper]
      have small : (fresh d).now.tape.unit≤d.span := child.lower.trans d.reserve
      have pos := good.positive.trans_le (good.ladder.at_least good.positive)
      refine ⟨.inr (by linarith),.inr narrow,fun eq => (by linarith : False).elim,?_⟩
      have positive := child.positive.trans_le (child.ladder.at_least child.positive)
      have mass_ := d.metric.positive.le.trans d.reserve
      change (0:ℝ)≤1+4*d.span/(fresh d).now.tape.unit
      positivity

/-- Preserve the true edge witness and both endpoints when attaching the
computed scale cursor and its metered instructions at every merge. -/
def assign (parent : Option Header) : Tree n I Node → Tree n I Level
  | .leaf x => .leaf x
  | .join l e r =>
    let h := select e.height parent
    .join (assign (some h.now) l) ⟨e.tail,e.head,e.id,h⟩ (assign (some h.now) r)

theorem assign_leaves (parent : Option Header) (t : Tree n I Node) : (assign parent t).leaves=t.leaves := by
  induction t generalizing parent with
  | leaf => rfl
  | join l e r il ir => simp [assign,Tree.leaves,il,ir]

end UndirectedSSSP.NativeScaleRoots
