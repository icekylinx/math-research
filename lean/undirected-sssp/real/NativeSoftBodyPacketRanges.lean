import NativeColdFrontier

/-! Disjoint original preorder ranges of the physical multiway children.
The emitting pass skips quiet subtrees and fuses equal-unit wrappers. -/
namespace UndirectedSSSP.NativeSoftBodyPacketRanges
open NativeColdFrontier (Child emit children)
open NativeColdGeometry (Tree View)
open NativeColdRegistration (Valid)
open NativeColdTerminal (Route)
open NativeClockBlueprint (size)

def Before (a b : Child A w t) := a.head.id+size a.tree≤b.head.id

structure Inside (lo hi : Nat) (xs : List (Child A w t)) : Prop where
  bounds : ∀c∈xs,lo≤c.head.id ∧ c.head.id+size c.tree≤hi
  ordered : xs.Pairwise Before

theorem widen (h : Inside lo hi xs) (l : lo'≤lo) (r : hi≤hi') : Inside lo' hi' xs :=
  ⟨fun x hx => ⟨l.trans (h.bounds x hx).1,(h.bounds x hx).2.trans r⟩,h.ordered⟩

theorem join (a : Inside lo mid xs) (b : Inside mid hi ys) (l : lo≤mid) (r : mid≤hi) :
    Inside lo hi (xs++ys) := by
  constructor
  · intro c hc
    exact (List.mem_append.mp hc).elim (fun h => (widen a le_rfl r).bounds c h) (fun h => (widen b l le_rfl).bounds c h)
  · exact List.pairwise_append.mpr ⟨a.ordered,b.ordered,fun c hc d hd => (a.bounds c hc).2.trans (b.bounds d hd).1⟩

variable {id pos : Nat} {read : Nat → Option A} {reserve : Nat → ℝ}

theorem emitted (v : View A (some w) t) (route : Route w home t)
    (valid : Valid read reserve id pos v) : Inside id (id+size t) (emit v route []) := by
  induction t generalizing id pos with
  | vertex b =>
    cases v with
    | quiet => exact ⟨by simp [emit],by simp [emit]⟩
    | real b j row x =>
      rw [emit]
      refine ⟨?_,by simp⟩
      intro c hc;obtain rfl := List.mem_singleton.mp hc
      exact ⟨valid.1.ge,Nat.add_le_add_right valid.1.le _⟩
  | join l u r il ir =>
    cases v with
    | quiet => exact ⟨by simp [emit],by simp [emit]⟩
    | clock v positive span j band a b =>
      rw [emit]
      refine ⟨?_,by simp⟩
      intro c hc;obtain rfl := List.mem_singleton.mp hc
      exact ⟨valid.1.ge,Nat.add_le_add_right valid.1.le _⟩
    | share w j band a b =>
      rw [emit,←List.nil_append (emit b (.right route) []),NativeColdFrontier.suffix]
      exact widen (join (il a (.left route) valid.2.2.1) (ir b (.right route) valid.2.2.2) (Nat.le_add_right ..) (Nat.le_add_right ..))
        (by omega) (by simp only [size];omega)

theorem direct {l r : Tree} (a : View A (some w) l) (b : View A (some w) r)
    (left : Valid read reserve (id+1) pos a) (right : Valid read reserve (id+1+size l) (pos+OrderedCuts.rank.lpack l) b) :
    Inside (id+1) (id+size (.join l w r)) (children a b) := by
  let base := Route.here (w:=w) (.join l w r)
  change Inside _ _ (emit a (.left base) (emit b (.right base) []))
  rw [←List.nil_append (emit b (.right base) []),NativeColdFrontier.suffix]
  exact widen (join (emitted a (.left base) left) (emitted b (.right base) right) (Nat.le_add_right ..) (Nat.le_add_right ..))
    le_rfl (by simp only [size];omega)

end UndirectedSSSP.NativeSoftBodyPacketRanges
