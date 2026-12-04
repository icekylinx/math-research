import NativeScaleMass

/-! Charge actual table construction to downward pointer advances. A new
component's least linked height is witnessed in its own descendants. The
descent to that witness pays for every doubled entry exactly once. -/

noncomputable section
namespace UndirectedSSSP.NativeScaleSetup

open scoped NNReal
open NativeMergeHierarchy (Tree Link)
open NativeScaleRoots (Node Metric Header Level Good prepare assign root compute select)
open NativeScaleMass (Safe Ordered native billed)

def growWork : Tree n I Level → Nat
  | .leaf _ => 0
  | .join l e r => e.height.built+growWork l+growWork r

def downWork : Tree n I Level → Nat
  | .leaf _ => 0
  | .join l e r => e.height.descended+downWork l+downWork r

private def funds (p : Option Header) (t : Tree n I Node) : Nat :=
  match p,root t with
  | some h,some d => if h.height≤4*d.span ∧ h.base=d.base then h.tape.smaller.length else 0
  | _,_ => 0

private theorem no_steps (p : Header) (good : Good p) (first : p.base=p.height) : p.tape.smaller.length=0 := by
  have le := good.lower
  rw [good.ladder.power,←first] at le
  by_contra bad
  have power : (2:ℝ)≤2^p.tape.smaller.length := by
    simpa using pow_le_pow_right₀ (a:=(2:ℝ)) (by norm_num) (show 1≤p.tape.smaller.length by omega)
  nlinarith [mul_nonneg good.positive.le (sub_nonneg.mpr power),good.positive]

private theorem sponsor (C : Nat) (positive : 0<C) (m : Metric) (l r : Tree n I Node)
    (p : Header) (good : Good p) (height : p.height=m.height) (base : p.base=(compute C positive m l r).base) :
    p.tape.smaller.length≤funds (some p) l+funds (some p) r := by
  let d := compute C positive m l r
  change p.base=d.base at base
  by_cases bottom : d.base=m.height
  · rw [no_steps p good ((base.trans bottom).trans height.symm)];omega
  have attain (u : Tree n I Node) (same : d.base=NativeScaleRoots.contribution m.height u) :
      funds (some p) u=p.tape.smaller.length := by
    cases u with
    | leaf => exact (bottom same).elim
    | join a e b =>
      by_cases linked : m.height≤4*e.height.span
      · have equal : d.base=e.height.base := by simpa [NativeScaleRoots.contribution,root,linked] using same
        simp [funds,root,height,linked,base.trans equal]
      · exact (bottom (by simpa [NativeScaleRoots.contribution,root,linked] using same)).elim
  have smaller : d.base= min (NativeScaleRoots.contribution m.height l) (NativeScaleRoots.contribution m.height r) := by
    change min m.height _=_; exact (min_choice m.height _).resolve_left bottom
  rcases min_choice (NativeScaleRoots.contribution m.height l) (NativeScaleRoots.contribution m.height r) with a|b
  · rw [attain l (smaller.trans a)];omega
  · rw [attain r (smaller.trans b)];omega

private theorem fresh_cost (d : Node) :
    (NativeScaleRoots.fresh d).built=(NativeScaleRoots.fresh d).now.tape.smaller.length+1 := by
  have := (NativeScaleTape.climbed d.base d.positive d.metric.height ⟨d.base,[]⟩ le_rfl .nil d.below).2.2.2
  simpa [NativeScaleRoots.fresh] using this

private theorem ledger (C : Nat) (positive : 0<C) (t : Tree n I Metric) (p : Option Header)
    (ctx : ∀ d,root (prepare C positive t)=some d → NativeScaleRoots.Context d p)
    (order : Ordered t) :
    let tree := assign p (prepare C positive t)
    growWork tree+funds p (prepare C positive t)≤downWork tree+t.links.length := by
  induction t generalizing p with
  | leaf => cases p <;> simp [growWork,downWork,prepare,assign,funds,root,Tree.links]
  | join l e r il ir =>
    let left := prepare C positive l
    let right := prepare C positive r
    let d := compute C positive e.height left right
    let lv := select d p
    have here := ctx d rfl
    obtain ⟨good,base,height,_,_⟩ := NativeScaleRoots.selected d p here
    change Good lv.now at good
    change lv.now.base≤d.base at base
    change lv.now.height=e.height.height at height
    have context (u : Tree n I Metric) (ch : Node) (seen : root (prepare C positive u)=some ch)
        (under : NativeScaleMass.Below u e.height.height)
        (min_ : d.base≤NativeScaleRoots.contribution d.metric.height (prepare C positive u)) :
        NativeScaleRoots.Context ch (some lv.now) := by
      cases u with
      | leaf => contradiction
      | join a raw b =>
        obtain rfl := Option.some.inj seen
        refine ⟨good,?_,?_⟩
        · rw [height]; exact under _ rfl
        · intro linked
          rw [height] at linked
          change d.metric.height≤4*(compute C positive raw.height (prepare C positive a) (prepare C positive b)).span at linked
          exact base.trans (by simpa [NativeScaleRoots.contribution,root,prepare,linked] using min_)
    have lcost := il (some lv.now)
      (fun ch seen => context l ch seen order.1 ((min_le_right ..).trans (min_le_left ..))) order.2.2.1
    have rcost := ir (some lv.now)
      (fun ch seen => context r ch seen order.2.1 ((min_le_right ..).trans (min_le_right ..))) order.2.2.2
    have fee : lv.built+funds p (prepare C positive (.join l e r)) ≤
        lv.descended+1+funds (some lv.now) left+funds (some lv.now) right := by
      have subsidized (same : lv.now.base=d.base) := sponsor C positive e.height left right lv.now good height same
      cases p with
      | none =>
        have sub := subsidized rfl
        change (NativeScaleRoots.fresh d).built+0 ≤ 0+1+funds (some lv.now) left+funds (some lv.now) right
        rw [fresh_cost];change (lv.now.tape.smaller.length+1)+0≤_;omega
      | some parent =>
        by_cases linked : parent.height≤4*d.span
        · obtain ⟨prior,ordered,within_⟩ := here
          have pass := (NativeScaleTape.descended prior.positive d.metric.height ((within_ linked).trans d.below)
            prior.ladder (ordered.trans_lt prior.upper)).2.2.2.1
          have b0 : lv.built=0 := by simp [lv,select,linked]
          have count : lv.descended+lv.now.tape.smaller.length=parent.tape.smaller.length+1 := by
            simpa [lv,select,linked] using pass
          rw [b0]
          by_cases same : parent.base=d.base
          · have sub := subsidized (by simpa [lv,select,linked] using same)
            change 0+(if parent.height≤4*d.span ∧ parent.base=d.base then parent.tape.smaller.length else 0)≤_
            rw [ite_eq_left ⟨linked,same⟩];omega
          · change 0+(if parent.height≤4*d.span ∧ parent.base=d.base then parent.tape.smaller.length else 0)≤_
            simp [same]
        · have isNew : lv=NativeScaleRoots.fresh d := by simp [lv,select,linked]
          have sub := subsidized (isNew ▸ rfl)
          have b0 : lv.built=lv.now.tape.smaller.length+1 := isNew ▸ fresh_cost d
          change lv.built+(if parent.height≤4*d.span ∧ parent.base=d.base then parent.tape.smaller.length else 0)≤_
          simp only [linked,false_and,↓reduceIte,Nat.add_zero,b0]
          omega
    change growWork (assign (some lv.now) left)+funds (some lv.now) left≤downWork (assign (some lv.now) left)+l.links.length at lcost
    change growWork (assign (some lv.now) right)+funds (some lv.now) right≤downWork (assign (some lv.now) right)+r.links.length at rcost
    change (lv.built+growWork (assign (some lv.now) left)+growWork (assign (some lv.now) right))+funds p (prepare C positive (.join l e r))≤
      lv.descended+downWork (assign (some lv.now) left)+downWork (assign (some lv.now) right)+(.join l e r : Tree n I Metric).links.length
    simp only [Tree.links,List.length_cons,List.length_append]
    omega

theorem construction (C : Nat) (positive : 0<C) (t : Tree n I Metric) (order : Ordered t) :
    growWork (native C positive t)≤downWork (native C positive t)+t.links.length := by
  simpa [funds] using ledger C positive t none (fun _ _ => trivial) order

private theorem down_bound (C : Nat) (p : Option Header) (t : Tree n I Level) (valid : Safe C p t) :
    (downWork t:ℝ)≤t.links.length+4*billed p t := by
  induction t generalizing p with
  | leaf => simp [downWork,Tree.links,billed]
  | join l e r il ir =>
    obtain ⟨good,_,_,relation,top,ls,rs⟩ := valid
    have a := il _ ls
    have b := ir _ rs
    have fee : (e.height.descended:ℝ)≤1+4*NativeScaleMass.bill p e.height := by
      cases p with
      | none =>
        rw [top rfl]
        have pos := good.positive.trans_le (good.ladder.at_least good.positive)
        have nn := e.height.node.metric.positive.le.trans e.height.node.reserve
        simp only [NativeScaleMass.bill,Option.any_none,Bool.false_eq_true,↓reduceIte,Nat.cast_zero]
        positivity
      | some h =>
        have actual := relation h rfl
        by_cases same : h.tape.unit=e.height.now.tape.unit
        · simp [NativeScaleMass.bill,same,actual.same same.symm]
        · simpa [NativeScaleMass.bill,same,mul_div_assoc] using actual.downward
    simp only [downWork,Tree.links,List.length_cons,List.length_append,billed,Nat.cast_add,Nat.cast_one]
    linarith

/-- Both the initial doubling and every actual descendant comparison have
linear total cost over the full merge tree, independent of weight ratios. -/
theorem comparisons (C : Nat) (positive : 0<C) (K : ℝ) (Kpos : 0≤K) (t : Tree n I Metric)
    (order : Ordered t) (certificate : ∀ e∈t.links,(e.height.length:ℝ)≤K*e.height.height) :
    let tree := native C positive t
    ((growWork tree+downWork tree:Nat):ℝ)≤(3+32*(C:ℝ)*(1+K))*t.links.length := by
  let tree := native C positive t
  have grew := construction C positive t order
  have down := down_bound C none tree (NativeScaleMass.safe C positive t order)
  have bill := NativeScaleMass.global C positive K Kpos t order certificate
  have same (p) (t : Tree n I Metric) : (assign p (prepare C positive t)).links.length=t.links.length := by
    induction t generalizing p with
    | leaf => rfl
    | join l e r il ir => simp [assign,prepare,Tree.links,il,ir]
  rw [show tree.links.length=t.links.length from same none t] at down
  dsimp only
  rw [Nat.cast_add]
  change (growWork tree:ℝ)+(downWork tree:ℝ)≤_
  have ca : (growWork tree:ℝ)≤(downWork tree:ℝ)+t.links.length := by exact_mod_cast grew
  change billed none tree≤_ at bill
  nlinarith

end UndirectedSSSP.NativeScaleSetup
