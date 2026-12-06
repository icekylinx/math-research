import NativeScaleRoots

/-! Section 6.2 reserve accounting on the tree emitted by the scale-table
passes. Equal-unit merges share a clock. Every other parent has at least
twice the child's unit. The complete sum of local lifetime ratios is charged
directly to the original node heights and their true certificate lengths. -/

noncomputable section
namespace UndirectedSSSP.NativeScaleMass

open scoped NNReal
open NativeMergeHierarchy (Tree Link)
open NativeScaleRoots (Metric Node Header Level Good Relations Context root prepare select assign compute)
open NativeScaleTape (Tape)

abbrev native (C : Nat) (pos : 0<C) (t : Tree n I Metric) := assign none (prepare C pos t)

def Below (t : Tree n I Metric) (h : ℝ) := ∀ m,root t=some m → m.height≤h

def Ordered : Tree n I Metric → Prop
  | .leaf _ => True
  | .join l e r => Below l e.height.height ∧ Below r e.height.height ∧ Ordered l ∧ Ordered r

def span (t : Tree n I Level) := (root t).elim 0 (fun e => e.node.span)

def Safe (C : Nat) : Option Header → Tree n I Level → Prop
  | _,.leaf _ => True
  | parent,.join l e r =>
    Good e.height.now ∧ e.height.now.height=e.height.node.metric.height ∧
      e.height.node.span=(C:ℝ)*(e.height.node.metric.height+e.height.node.metric.length)+span l+span r ∧
      (∀ p,parent=some p → Relations e.height.node p e.height) ∧
      (parent=none → e.height.descended=0) ∧ Safe C (some e.height.now) l ∧ Safe C (some e.height.now) r

private theorem root_elim (C : Nat) (pos : 0<C) (t : Tree n I Metric) {d : Node} (hit : root (prepare C pos t)=some d) :
    root t=some d.metric := by
  cases t with
  | leaf => contradiction
  | join l e r => obtain rfl := Option.some.inj hit;rfl

private theorem root_node (d : Node) (parent : Option Header) : (select d parent).node=d := by
  cases parent with
  | none => rfl
  | some h => by_cases linked : h.height≤4*d.span <;> simp [select,NativeScaleRoots.fresh,linked]

private theorem span_assign (p : Option Header) (t : Tree n I Node) :
    span (assign p t)=NativeScaleRoots.mass t := by
  cases t with
  | leaf => rfl
  | join l e r => exact congrArg Node.span (root_node e.height p)

private theorem contribution (height : ℝ) (t : Tree n I Node) (d : Node) (at_ : root t=some d)
    (linked : height≤4*d.span) : NativeScaleRoots.contribution height t=d.base := by
  simp [NativeScaleRoots.contribution,at_,linked]

private theorem safe_run (C : Nat) (pos : 0<C) (t : Tree n I Metric) (order : Ordered t) (p : Option Header)
    (context : ∀ d,root (prepare C pos t)=some d → Context d p) : Safe C p (assign p (prepare C pos t)) := by
  induction t generalizing p with
  | leaf => trivial
  | join l e r il ir =>
    let left := prepare C pos l
    let right := prepare C pos r
    let d := compute C pos e.height left right
    let lv := select d p
    obtain ⟨good,base,h,named,relations⟩ := NativeScaleRoots.selected d p (context d rfl)
    change Good lv.now at good
    change lv.now.base≤d.base at base
    change lv.now.height=d.metric.height at h
    change lv.node=d at named
    have localCtx (u : Tree n I Metric) (child : Node) (seen : root (prepare C pos u)=some child)
        (under : Below u e.height.height) (min_ : d.base≤NativeScaleRoots.contribution d.metric.height (prepare C pos u)) :
        Context child (some lv.now) := by
      refine ⟨good,?_,?_⟩
      · rw [h]; exact under _ (root_elim C pos u seen)
      · intro linked
        rw [h] at linked
        exact base.trans (min_.trans (contribution _ _ _ seen linked).le)
    refine ⟨good,h.trans (congrArg (fun a : Node => a.metric.height) named.symm),?_,?_,?_,?_,?_⟩
    · change lv.node.span=(C:ℝ)*(lv.node.metric.height+lv.node.metric.length)+span (assign (some lv.now) left)+span (assign (some lv.now) right)
      rw [named,span_assign,span_assign]
      rfl
    · intro parent eq
      change Relations lv.node parent lv
      rw [named]; exact relations parent eq
    · intro absent; subst p; rfl
    · apply il order.2.2.1 (some lv.now)
      intro child seen
      exact localCtx l child seen order.1 ((min_le_right ..).trans (min_le_left ..))
    · apply ir order.2.2.2 (some lv.now)
      intro child seen
      exact localCtx r child seen order.2.1 ((min_le_right ..).trans (min_le_right ..))

/-- Includes every scale break, aligned parent/child pair and actual cached
reserve on the built tree. No per-node normalization certificate is supplied. -/
theorem safe (C : Nat) (positive : 0<C) (t : Tree n I Metric) (order : Ordered t) :
    Safe C none (native C positive t) :=
  safe_run C positive t order none (fun _ _ => trivial)

def bill (p : Option Header) (e : Level) : ℝ :=
  if p.any (fun h => decide (h.tape.unit=e.now.tape.unit)) then 0 else e.node.span/e.now.tape.unit

def billed : Option Header → Tree n I Level → ℝ
  | _,.leaf _ => 0
  | p,.join l e r => bill p e.height+billed (some e.height.now) l+billed (some e.height.now) r

private def border (p : Option Header) (v : ℝ) := p.elim 0 (fun x => 2*v/x.tape.unit)

def fee (C : Nat) (e : Level) := 2*(C:ℝ)*(e.node.metric.height+e.node.metric.length)/e.now.tape.unit

def primitive (C : Nat) : Tree n I Level → ℝ
  | .leaf _ => 0
  | .join l e r => fee C e.height+primitive C l+primitive C r

private theorem bill_bound (p : Option Header) (e : Level) (good : Good e.now)
    (local_ : ∀ h,p=some h → Relations e.node h e) :
    bill p e+border p e.node.span≤2*e.node.span/e.now.tape.unit := by
  have pos := good.positive.trans_le (good.ladder.at_least good.positive)
  have mass := e.node.metric.positive.le.trans e.node.reserve
  cases p with
  | none => simp [bill,border]; exact div_le_div_of_nonneg_right (by linarith) pos.le
  | some h =>
    by_cases same : h.tape.unit=e.now.tape.unit
    · simp [bill,border,same]
    · have gap := (local_ h rfl).spacing.resolve_left (Ne.symm same)
      have pp : 0<h.tape.unit := by linarith
      have ratio : 2*e.node.span/h.tape.unit≤e.node.span/e.now.tape.unit :=
        (div_le_div_iff₀ pp pos).mpr (by nlinarith [mul_nonneg mass (sub_nonneg.mpr gap)])
      simp [bill,border,same]
      linarith [show 2*e.node.span/e.now.tape.unit=2*(e.node.span/e.now.tape.unit) by ring]

private theorem telescopes (C : Nat) (p : Option Header) (t : Tree n I Level) (valid : Safe C p t) :
    billed p t+border p (span t)≤primitive C t := by
  induction t generalizing p with
  | leaf => cases p <;> simp [billed,border,span,root,primitive]
  | join l e r il ir =>
    obtain ⟨good,_,mass,reln,_,ls,rs⟩ := valid
    have first := bill_bound p e.height good reln
    have a := il _ ls
    have b := ir _ rs
    change billed (some e.height.now) l+2*span l/e.height.now.tape.unit≤primitive C l at a
    change billed (some e.height.now) r+2*span r/e.height.now.tape.unit≤primitive C r at b
    change bill p e.height+billed (some e.height.now) l+billed (some e.height.now) r+border p e.height.node.span≤fee C e.height+primitive C l+primitive C r
    have spread : 2*e.height.node.span/e.height.now.tape.unit =
        fee C e.height+2*span l/e.height.now.tape.unit+2*span r/e.height.now.tape.unit := by
      rw [mass]; unfold fee;ring
    linarith

private theorem per_node (C : Nat) (K : ℝ) (p : Option Header) (t : Tree n I Level) (valid : Safe C p t)
    (Kpos : 0≤K) (cert : ∀ e∈t.links,(e.height.node.metric.length:ℝ)≤K*e.height.node.metric.height) :
    primitive C t ≤ 4*(C:ℝ)*(1+K)*t.links.length := by
  induction t generalizing p with
  | leaf => simp [primitive,Tree.links]
  | join l e r il ir =>
    obtain ⟨good,height,_,_,_,ls,rs⟩ := valid
    have a := il _ ls (fun f mem => cert f (List.mem_cons_of_mem _ (List.mem_append_left _ mem)))
    have b := ir _ rs (fun f mem => cert f (List.mem_cons_of_mem _ (List.mem_append_right _ mem)))
    have pos := good.positive.trans_le (good.ladder.at_least good.positive)
    have cap := cert e List.mem_cons_self
    have upper := good.upper
    rw [height] at upper
    have nativePrice : fee C e.height ≤ 4*(C:ℝ)*(1+K) := by
      apply (div_le_iff₀ pos).mpr
      calc
        2*(C:ℝ)*(e.height.node.metric.height+e.height.node.metric.length) ≤
            2*(C:ℝ)*((1+K)*e.height.node.metric.height) := by gcongr;linarith
        _ ≤ 2*(C:ℝ)*((1+K)*(e.height.now.tape.unit+e.height.now.tape.unit)) := by gcongr
        _ = _ := by ring
    simp only [primitive,Tree.links,List.length_cons,List.length_append,Nat.cast_add,Nat.cast_one]
    nlinarith

private theorem metric_kept (C : Nat) (pos : 0<C) (p : Option Header) (t : Tree n I Metric) :
    ((assign p (prepare C pos t)).links.map (fun e => e.height.node.metric))=t.links.map Link.height := by
  induction t generalizing p with
  | leaf => rfl
  | join l e r il ir =>
    simp only [prepare,assign,Tree.links,List.map_cons,List.map_append,il,ir,root_node]
    rfl

/-- All local clock lifetimes on the completed scale tree. The cost includes
one reserve ratio per distinct normalized node after equal-unit flattening. -/
theorem global (C : Nat) (pos : 0<C) (K : ℝ) (Kpos : 0≤K) (t : Tree n I Metric)
    (order : Ordered t) (certificate : ∀ e∈t.links,(e.height.length:ℝ)≤K*e.height.height) :
    billed none (native C pos t) ≤ 4*(C:ℝ)*(1+K)*t.links.length := by
  let built := native C pos t
  have retained := metric_kept C pos none t
  have same : built.links.length=t.links.length := by simpa [built] using congrArg List.length retained
  have paid (e : Link n I Level) (found : e∈built.links) : (e.height.node.metric.length:ℝ)≤K*e.height.node.metric.height := by
    have key : e.height.node.metric∈t.links.map Link.height := retained ▸ List.mem_map_of_mem found
    obtain ⟨old,mem,eq⟩ := List.mem_map.mp key
    exact eq ▸ certificate old mem
  have total := per_node C K none built (safe C pos t order) Kpos paid
  rw [same] at total
  exact (by simpa [border] using telescopes C none built (safe C pos t order) : billed none built≤primitive C built) |>.trans total

/-- The global bill with a separate actual certificate price for each retained link. -/
theorem measured_bills (C : Nat) (positive : 0<C) (t : Tree n I Metric) (order : Ordered t) :
    billed none (native C positive t)≤4*(C:ℝ)*(t.links.length+ (t.links.map (fun e => (e.height.length:ℝ)/e.height.height)).sum) := by
  let ratio := fun e : Metric => (e.length:ℝ)/e.height
  have bound (p : Option Header) (u : Tree n I Level) (valid : Safe C p u) :
      primitive C u≤4*(C:ℝ)*(u.links.length+(u.links.map (fun e => ratio e.height.node.metric)).sum) := by
    induction u generalizing p with
    | leaf => simp [primitive,Tree.links]
    | join l e r il ir =>
      obtain ⟨good,height,_,_,_,ls,rs⟩ := valid
      have a := il _ ls
      have b := ir _ rs
      let m := e.height.node.metric
      have pos := good.positive.trans_le (good.ladder.at_least good.positive)
      have unit : m.height≤e.height.now.tape.unit+e.height.now.tape.unit := height ▸ good.upper.le
      have seen : m.length+ m.height=(1+ratio m)*m.height := by
        dsimp [ratio];field_simp [ne_of_gt m.positive];ring
      have nonnegative : 0≤1+ratio m := add_nonneg zero_le_one (div_nonneg m.length.coe_nonneg m.positive.le)
      have atNode : fee C e.height≤4*(C:ℝ)*(1+ratio m) := by
        apply (div_le_iff₀ pos).mpr
        calc
          2*(C:ℝ)*(m.height+m.length)=2*(C:ℝ)*((1+ratio m)*m.height) := by rw [add_comm m.height,seen]
          _≤2*(C:ℝ)*((1+ratio m)*(e.height.now.tape.unit+e.height.now.tape.unit)) := by gcongr
          _=_ := by ring
      change fee C e.height+primitive C l+primitive C r≤_
      simp only [Tree.links,List.map_cons,List.sum_cons,List.map_append,List.sum_append,List.length_cons,List.length_append,Nat.cast_add,Nat.cast_one]
      dsimp [m] at atNode
      nlinarith only [a,b,atNode]
  have safe_ := safe C positive t order
  have charge := (telescopes C none _ safe_)
  simp only [border,Option.elim_none,add_zero] at charge
  have bill := charge.trans (bound none _ safe_)
  have kept := metric_kept C positive none t
  have amt := congrArg (fun es => (es.map ratio).sum) kept
  simp only [List.map_map,Function.comp_def] at amt
  have count := congrArg List.length kept
  simp only [List.length_map] at count
  rw [count,amt] at bill
  exact bill

end UndirectedSSSP.NativeScaleMass
