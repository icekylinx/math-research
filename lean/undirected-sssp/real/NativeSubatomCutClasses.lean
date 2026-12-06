import NativeSubatomCutOrder

/-! The topological key descends to the actual threshold partition.
Two closed states with the same name are joined by cheap reversible
ordinary rows. An open name fixes both macro-reachability bits. -/
noncomputable section
namespace UndirectedSSSP.NativeSubatomCutClasses
open scoped NNReal
open OriginalSSSP (Edges)
open TruncatedPrim (Connected)
open NativeLocalGatePass (Price)
open NativeSubatomCutOrder (Status states key name inside ground)
open NativeBareComponents (block connected Step)
open NativeSubatomGateRows (edges ranks originals)
open NativeWideBlocks (index decode price)
variable {n m : Nat} (es : Edges n m) (conn : Connected (OriginalLocal.tagged es)) (s : Fin n) (j : Nat)
variable (allow : Price→Bool) (down : ∀{a b},a≤b → allow b=true → allow a=true) (finite : allow ⊤=false)
set_option quotPrecheck false
local notation "net" => edges es conn s j
local notation "rank" => ranks es conn s j
local notation "mark" => inside es conn s j allow
local notation "state" => states es conn s j allow
local notation "order" => key es conn s j allow
local notation "owner" => name es conn s j allow

include down finite in
theorem inner {x y : Fin (4*n)} (edge : Step net mark x y) :
    order x=order y ∧ owner x=owner y ∧ state x=state y ∧ (rank).get x=(rank).get y := by
  obtain ⟨i,⟨e,read,_,ways⟩,kept⟩ := edge
  obtain rfl := Option.some.inj read
  rw [show (mark).get i=_ from Vector.getElem_map _ i.isLt] at kept
  change (allow (((net).get i).weight:Price) && decide ((rank).get ((net).get i).left=(rank).get ((net).get i).right))=true at kept
  obtain ⟨cheap,same⟩ := Bool.and_eq_true_iff.mp kept
  have equal_ := of_decide_eq_true same
  obtain ⟨k,back⟩ := NativeSubatomGateRows.bidirectional es conn s j i equal_
  let a := (originals es conn s j).get i
  let b := (originals es conn s j).get k
  have inside (t : Fin (NativeSubatomGateRows.E es conn s j)) :
      (originals es conn s j).get t∈NativeSubatomProgram.rows es conn s j :=
    (List.mem_filter.mp (show (originals es conn s j).get t∈NativeSubatomGateRows.ordinary es conn s j from List.get_mem _ t)).1
  have cost : allow (price es a)=true := by rw [NativeSubatomGateRows.get] at cheap;exact cheap
  have reverse : b=NativeWideOrder.reverse a := back
  have costB : allow (price es b)=true := by rw [reverse];exact cost
  have f := NativeSubatomCutOrder.row es conn s j allow down finite a (inside i) cost
  have g := NativeSubatomCutOrder.row es conn s j allow down finite b (inside k) costB
  rw [reverse] at g
  change order (index a.head)≤order (index a.tail) ∧ _ at g
  have fixed := le_antisymm f.1 g.1
  have stepBits (rev : Bool) :
      allow ((NativeSubatomGateThreshold.values es conn s j rev).get (index a.tail))=
        allow ((NativeSubatomGateThreshold.values es conn s j rev).get (index a.head)) := by
    have first := NativeSubatomCutOrder.advance es conn s j allow down finite a (inside i) cost rev
    have last_ := NativeSubatomCutOrder.advance es conn s j allow down finite b (inside k) costB rev
    rw [reverse] at last_
    apply Bool.eq_iff_iff.mpr
    cases rev
    · exact ⟨fun h => first (.inr h),fun h => last_ (.inr h)⟩
    · exact ⟨fun h => last_ (.inr h),fun h => first (.inr h)⟩
  have st : state (index a.tail)=state (index a.head) := by
    change Status.mk _ _=Status.mk _ _
    exact congrArg₂ Status.mk (stepBits false) (stepBits true)
  rw [NativeSubatomGateRows.get] at ways equal_
  change (index a.tail=x ∧ index a.head=y) ∨ (index a.tail=y ∧ index a.head=x) at ways
  rcases ways with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨fixed,f.2 fixed,st,equal_⟩
  · exact ⟨fixed.symm,(f.2 fixed).symm,st.symm,equal_.symm⟩

include down finite in
theorem component {x y : Fin (4*n)} (eq : block net mark x=block net mark y) :
    order x=order y ∧ owner x=owner y ∧ state x=state y := by
  have path := (connected ..).mp eq
  clear eq
  induction path with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons leg _ ih =>
    have adj := inner es conn s j allow down finite leg
    exact ⟨adj.1.trans ih.1,adj.2.1.trans ih.2.1,adj.2.2.1.trans ih.2.2⟩

theorem active {x : Fin (4*n)} (on_ : (state x).opened=true) :
    order x=NativeSubatomGateRows.groups es conn s j := by
  obtain ⟨f,b⟩ := Bool.and_eq_true_iff.mp on_
  change (state x).key _ _=_
  simp [Status.key,on_,f,b]

include down finite in
theorem identified {x y : Fin (4*n)} (same : owner x=owner y) : order x=order y := by
  change (if (state x).opened then Sum.inl (block es (ground es allow) (decode x).site) else Sum.inr (block net mark x))=
    (if (state y).opened then Sum.inl (block es (ground es allow) (decode y).site) else Sum.inr (block net mark y)) at same
  cases hx : (state x).opened <;> cases hy : (state y).opened <;> simp only [hx,hy,Bool.false_eq_true,↓reduceIte,Sum.inl.injEq,Sum.inr.injEq,reduceCtorEq] at same
  · exact (component es conn s j allow down finite same).1
  · exact (active es conn s j allow hx).trans (active es conn s j allow hy).symm

abbrev Class := Sum (NativeBareComponents.Block es (ground es allow)) (NativeBareComponents.Block (edges es conn s j) (inside es conn s j allow))

def Row (a b : Class es conn s j allow) := ∃e∈NativeSubatomProgram.rows es conn s j,
  allow (price es e)=true ∧ owner (index e.tail)=a ∧ owner (index e.head)=b

include down finite in
theorem forward {a b : Class es conn s j allow} (p : Bottleneck.Path (Row es conn s j allow) a b)
    (x y : Fin (4*n)) (start : owner x=a) (stop : owner y=b) : order x≤order y := by
  induction p generalizing x y with
  | nil => exact (identified es conn s j allow down finite (start.trans stop.symm)).le
  | cons e _ ih =>
    obtain ⟨r,mem,cheap,src,dst⟩ := e
    have same := identified es conn s j allow down finite (start.trans src.symm)
    exact same.le.trans ((NativeSubatomCutOrder.row es conn s j allow down finite r mem cheap).1.trans (ih _ _ dst stop))

include down finite in
theorem acyclic {a b : Class es conn s j allow} (step : Row es conn s j allow a b)
    (back : Bottleneck.Path (Row es conn s j allow) b a) : a=b := by
  obtain ⟨r,mem,cheap,ha,hb⟩ := step
  have ahead := NativeSubatomCutOrder.row es conn s j allow down finite r mem cheap
  have rev := forward es conn s j allow down finite back _ _ hb ha
  exact ha.symm.trans ((ahead.2 (le_antisymm ahead.1 rev)).trans hb)

end UndirectedSSSP.NativeSubatomCutClasses
