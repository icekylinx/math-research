import NativeScaleSetup
import CompleteNativeGrid
import OrderedCuts

/-! Expose the scale tree to the actual clock interpreter. Each normalized
join keeps its concrete merge witness and both physical endpoints. A join
with the same unit as its parent uses that parent's cell. The total initial
credit of the remaining local cursors is linear in the original tree. -/

noncomputable section
namespace UndirectedSSSP.NativeScaleClocks

open NativeMergeHierarchy (Tree Link)
open NativeScaleRoots (Metric Header Level prepare assign)
open NativeScaleMass (Safe Ordered native billed bill)
open MarkTree (Site)

def clocks : Tree n I Level → Tree n I ℝ
  | .leaf x => .leaf x
  | .join l e r => .join (clocks l) ⟨e.tail,e.head,e.id,e.height.now.tape.unit⟩ (clocks r)

/-- A structural correspondence retains every internal witness as well as
each position of a marked or unmarked leaf. -/
inductive Same {n : Nat} {I X Y : Type*} : Tree n I X → Tree n I Y → Type _ where
  | leaf (x : Fin n) : Same (.leaf x) (.leaf x)
  | join {l r L R} (e : Link n I X) (new : Y) (left : Same l L) (right : Same r R) :
      Same (.join l e r) (.join L ⟨e.tail,e.head,e.id,new⟩ R)

def Same.forward {x : Tree n I X} {y : Tree n I Y} (h : Same x y) (mark : Fin n → Bool) :
    Site (x.erase mark) → Site (y.erase mark) := by
  induction h with
  | leaf k => exact fun _ => .vertex _
  | join e w a b ia ib =>
    intro p
    cases p with
    | left q => exact .left (ia q)
    | right q => exact .right (ib q)

theorem Same.named {x : Tree n I X} {y : Tree n I Y} (h : Same x y) (mark : Fin n → Bool)
    (q : Site (x.erase mark)) : y.name mark (h.forward mark q)=x.name mark q := by
  induction h with
  | leaf => cases q;rfl
  | join e w a b ia ib => cases q with
    | left p => exact ia p
    | right p => exact ib p

theorem Same.leaves {x : Tree n I X} {y : Tree n I Y} (h : Same x y) : y.leaves=x.leaves := by
  induction h with
  | leaf => rfl
  | join e w a b ia ib => simp [Tree.leaves,ia,ib]

theorem Same.links {x : Tree n I X} {y : Tree n I Y} (h : Same x y) :
    y.links.map (fun e => (e.tail,e.head,e.id))=x.links.map (fun e => (e.tail,e.head,e.id)) := by
  induction h with
  | leaf => rfl
  | join e w a b ia ib => simp only [Tree.links,List.map_cons,List.map_append,ia,ib]

def routed (C : Nat) (positive : 0<C) (p : Option Header) (t : Tree n I Metric) :
    Same t (clocks (assign p (prepare C positive t))) := by
  induction t generalizing p with
  | leaf x => exact .leaf x
  | join l e r il ir => exact .join e _ (il _) (ir _)

def owns (p : Option Header) (e : Level) :=
  !(p.any (fun parent => decide (parent.tape.unit=e.now.tape.unit)))

theorem inherited (p : Header) (e : Level) :
    owns (some p) e=false ↔ p.tape.unit=e.now.tape.unit := by simp [owns]

/-- Include flat per-opening work as well as the lifetime ratio. Equal-unit
joins forward the inherited phase and create no cursor or calendar span. -/
def allowance : Option Header → Tree n I Level → ℝ
  | _,.leaf _ => 0
  | p,.join l e r => (if owns p e.height then 3+e.height.node.span/e.height.now.tape.unit else 0)+
    allowance (some e.height.now) l+allowance (some e.height.now) r

private theorem priced (p : Option Header) (t : Tree n I Level) :
    allowance p t≤3*t.links.length+billed p t := by
  induction t generalizing p with
  | leaf => simp [allowance,billed,Tree.links]
  | join l e r il ir =>
    have a := il (some e.height.now)
    have b := ir (some e.height.now)
    simp only [allowance,billed,Tree.links,List.length_cons,List.length_append,Nat.cast_add,Nat.cast_one,owns,bill]
    by_cases h : p.any (fun parent => decide (parent.tape.unit=e.height.now.tape.unit))=true
    · simp [h];linarith
    · have off := Bool.eq_false_iff.mpr h
      simp [off];linarith

private theorem volume (t : Tree n I Level) : (clocks t).links.length=t.links.length := by
  induction t with
  | leaf => rfl
  | join l e r il ir => simp [clocks,Tree.links,il,ir]

/-- A simultaneous width, heap-order and immediate parent bound on the
actual normalized tree. -/
theorem geometry (C : Nat) (p : Option Header) (t : Tree n I Level) (valid : Safe C p t) (mark : Fin n → Bool) :
    let g := (clocks t).erase mark
    CompleteNativeGrid.PositiveWidths g ∧ OrderedCuts.Hierarchy g ∧
      (∀ h,p=some h → OrderedCuts.Below h.tape.unit g) := by
  induction t generalizing p with
  | leaf => exact ⟨trivial,trivial,fun _ _ => trivial⟩
  | join l e r il ir =>
    obtain ⟨good,_,_,rel,_,ls,rs⟩ := valid
    obtain ⟨lw,lh,lb⟩ := il _ ls
    obtain ⟨rw_,rh,rb⟩ := ir _ rs
    have positive := good.positive.trans_le (good.ladder.at_least good.positive)
    have lhi := lb _ rfl
    have rhi := rb _ rfl
    refine ⟨⟨positive,lw,rw_⟩,⟨lhi,rhi,lh,rh⟩,?_⟩
    intro h eq
    have smaller : e.height.now.tape.unit≤h.tape.unit := by
      rcases (rel h eq).spacing with same|gap
      · exact same.le
      · linarith
    exact ⟨smaller,OrderedCuts.below_mono smaller _ lhi,OrderedCuts.below_mono smaller _ rhi⟩

/-- Initialization and the total permanent cursor credit are paid on the
calibrated source tree, including the constant term for singleton caps. -/
theorem reserve (C : Nat) (positive : 0<C) (K : ℝ) (Kpos : 0≤K) (t : Tree n I Metric)
    (order : Ordered t) (certificate : ∀ e∈t.links,(e.height.length:ℝ)≤K*e.height.height) :
    allowance none (native C positive t)≤(3+4*(C:ℝ)*(1+K))*t.links.length := by
  let built := native C positive t
  have size := congrArg List.length (routed C positive none t).links
  simp only [List.length_map,volume] at size
  have first := priced none built
  change built.links.length=t.links.length at size
  rw [size] at first
  have sum := NativeScaleMass.global C positive K Kpos t order certificate
  change billed none built≤_ at sum
  linarith

/-- Local caps and gaps with individually charged, nonuniform physical link prices. -/
theorem measured_allowance (C : Nat) (positive : 0<C) (t : Tree n I Metric) (order : Ordered t) :
    allowance none (native C positive t)≤3*t.links.length+
      4*(C:ℝ)*(t.links.length+(t.links.map (fun e => (e.height.length:ℝ)/e.height.height)).sum) := by
  have count := congrArg List.length (routed C positive none t).links
  simp only [List.length_map,volume] at count
  have bound := priced none (native C positive t)
  rw [show (native C positive t).links.length=t.links.length from count] at bound
  exact bound.trans (add_le_add_right (NativeScaleMass.measured_bills C positive t order) _)

end UndirectedSSSP.NativeScaleClocks
