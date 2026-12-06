import NativeSubatomPositiveCertificate

/-! Reuse the input ordinal of the top event of each connected
equal-price band. Its original stream slot recovers the price. One
top-down pass suffices even when different independent pieces have
incomparable private grids. The integer order is suitable for the
sparse LCA and union-find request compiler. -/
noncomputable section
namespace UndirectedSSSP.NativeSubatomOrdinalBands
open scoped NNReal
open NativeMergeHierarchy (Tree Link)
open NativeScaleRoots (Metric)
variable {n b : Nat} (price : Fin b→ℝ≥0)

def stamp : Option (Fin b)→Fin b→Fin b
  | none,i => i
  | some p,i => if price p=price i then p else i

def record (prior : Option (Fin b)) : Tree n (Fin b) Metric→Tree n (Fin b) (Fin b)
  | .leaf x => .leaf x
  | .join l e r =>
    let k := stamp price prior e.id
    .join (record (some k) l) ⟨e.tail,e.head,e.id,k⟩ (record (some k) r)

theorem price_at (p : Option (Fin b)) (i : Fin b) : price (stamp price p i)=price i := by
  cases p with
  | none => rfl
  | some p => rw [stamp];split <;> first | assumption | rfl

theorem within (p : Option (Fin b)) (i k : Fin b) (atI : i≤k) (atP : ∀j,p=some j → j≤k) :
    stamp price p i≤k := by
  cases p with
  | none => exact atI
  | some j => rw [stamp];split <;> first | exact atP j rfl | exact atI

theorem above (p : Option (Fin b)) (i : Fin b) (atP : ∀j,p=some j → i≤j) : i≤stamp price p i := by
  cases p with
  | none => exact le_rfl
  | some j => rw [stamp];split <;> first | exact atP j rfl | exact le_rfl

theorem inherits (p i j : Fin b) (atP : price p=price i) (equal : price i=price j) :
    stamp price (some p) j=p := ite_eq_left (atP.trans equal)

def Sorted : Tree n (Fin b) Metric→Prop
  | .leaf _ => True
  | .join l e r => Sorted l ∧ Sorted r ∧ ∀a∈l.links++r.links,a.id≤e.id

theorem link (p : Option (Fin b)) (t : Tree n (Fin b) Metric) (e : Link n (Fin b) (Fin b))
    (seen : e∈(record price p t).links) :
    ∃a∈t.links,e.tail=a.tail ∧ e.head=a.head ∧ e.id=a.id ∧ price e.height=price a.id := by
  induction t generalizing p with
  | leaf => contradiction
  | join l a r il ir =>
    rcases List.mem_cons.mp seen with rfl|sub
    · exact ⟨a,List.mem_cons_self,rfl,rfl,rfl,price_at price p a.id⟩
    · rcases List.mem_append.mp sub with x|y
      · obtain ⟨v,inside,ok⟩ := il _ x
        exact ⟨v,List.mem_cons_of_mem _ (List.mem_append_left _ inside),ok⟩
      · obtain ⟨v,inside,ok⟩ := ir _ y
        exact ⟨v,List.mem_cons_of_mem _ (List.mem_append_right _ inside),ok⟩

theorem below (p : Option (Fin b)) (t : Tree n (Fin b) Metric) (k : Fin b)
    (atP : ∀i,p=some i → i≤k) (ids : ∀a∈t.links,a.id≤k) :
    ∀a∈(record price p t).links,a.height≤k := by
  induction t generalizing p with
  | leaf => exact fun _ h => (List.not_mem_nil h).elim
  | join l e r il ir =>
    let h := stamp price p e.id
    have le : h≤k := within price p e.id k (ids e List.mem_cons_self) atP
    have bound : ∀i,some h=some i → i≤k := fun _ eq => Option.some.inj eq ▸ le
    intro a present
    rcases List.mem_cons.mp present with rfl|child
    · exact le
    · rcases List.mem_append.mp child with left|right
      · exact il (some h) bound (fun v mem => ids v (List.mem_cons_of_mem _ (List.mem_append_left _ mem))) _ left
      · exact ir (some h) bound (fun v mem => ids v (List.mem_cons_of_mem _ (List.mem_append_right _ mem))) _ right

theorem ordered (p : Option (Fin b)) (t : Tree n (Fin b) Metric) (sort : Sorted t)
    (atP : ∀i,p=some i → ∀a∈t.links,a.id≤i) : (record price p t).Ordered := by
  induction t generalizing p with
  | leaf => trivial
  | join l e r il ir =>
    let h := stamp price p e.id
    have grow : e.id≤h := above price p e.id (fun i eq => atP i eq e List.mem_cons_self)
    have lower (a : Link n (Fin b) Metric) (mem : a∈l.links++r.links) : a.id≤h := (sort.2.2 a mem).trans grow
    have left := fun a (mem : a∈l.links) => lower a (List.mem_append_left _ mem)
    have right := fun a (mem : a∈r.links) => lower a (List.mem_append_right _ mem)
    refine ⟨il (some h) sort.1 (fun i eq => Option.some.inj eq ▸ left),ir (some h) sort.2.1 (fun i eq => Option.some.inj eq ▸ right),?_⟩
    intro a child
    have bound : ∀i,some h=some i → i≤h := fun _ eq => (Option.some.inj eq).ge
    exact (List.mem_append.mp child).elim (below price (some h) l h bound left a) (below price (some h) r h bound right a)

theorem leaves (p : Option (Fin b)) (t : Tree n (Fin b) Metric) : (record price p t).leaves=t.leaves := by
  induction t generalizing p with
  | leaf => rfl
  | join l e r il ir => simp only [record,Tree.leaves,il,ir]

theorem joined (p : Option (Fin b)) (t : Tree n (Fin b) Metric) (orig : t.Joined) : (record price p t).Joined := by
  induction t generalizing p with
  | leaf => trivial
  | join l e r il ir => exact ⟨(leaves price _ l).symm ▸ orig.1,(leaves price _ r).symm ▸ orig.2.1,il _ orig.2.2.1,ir _ orig.2.2.2⟩

end UndirectedSSSP.NativeSubatomOrdinalBands
