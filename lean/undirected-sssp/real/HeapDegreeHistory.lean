import HeapReadiness

/-! Chronological child links and cascading losses in the handled heap.
The history is a proof witness for the existing pointer operations. -/

namespace UndirectedSSSP.HeapDegreeHistory

open HandledHeap (Site Forest ChildRows cut linkRoots setMark cascade cutCascade liveSet)
open HeapReadiness (Rows)
open scoped List

variable {n : Nat}

private theorem prefix_of_sublist {α : Type*} {new old : List α} (smaller : new <+ old)
    {i : Nat} (fits : i < new.length) :
    ∃ (j : Nat) (oldFits : j < old.length), new[i] = old[j] ∧ new.take i <+ old.take j := by
  induction smaller generalizing i with
  | slnil => simp at fits
  | cons x rest ih =>
    obtain ⟨j,hj,read,pre⟩ := ih fits
    exact ⟨j+1,by simpa,by simpa using read,by simpa using pre.cons x⟩
  | cons_cons x rest ih =>
    cases i with
    | zero => exact ⟨0,by simp,rfl,by simp⟩
    | succ i =>
      obtain ⟨j,hj,read,pre⟩ := ih (by simpa using fits)
      exact ⟨j+1,by simpa,by simpa using read,by simpa using pre.cons_cons x⟩

def children {h : Forest n} (r : Rows h) (p : Site n) : List (Site n) :=
  (r.row (some p)).reverse

private theorem children_mem {h : Forest n} (r : Rows h) (p x : Site n) :
    x ∈ children r p ↔ h.live.get x = true ∧ h.parent.get x = some p := by
  simpa [children] using r.owns (some p) x

private theorem children_length {h : Forest n} (r : Rows h) (p : Site n) :
    (children r p).length = h.degree.get p := by
  simpa [children] using (r.degree p).symm

private def markCost {h : Forest n} (x : Site n) : Nat := if h.marked.get x then 1 else 0

private def pendingCost (pending : Option (Site n)) (x : Site n) : Nat := if pending = some x then 1 else 0

/-- At a link, remember the entire older child row of the winner. Present
older siblings still form a sublist of that row. A mark accounts for one
loss. During a cascade the former parent can owe one additional loss. -/
structure History {h : Forest n} (r : Rows h) (pending : Option (Site n)) where
  earlier : Site n → List (Site n)
  preceding : ∀ p (i : Nat) (fits : i < (children r p).length),
    (children r p).take i <+ earlier (children r p)[i]
  lost : ∀ x p, h.live.get x = true → h.parent.get x = some p →
    (earlier x).length ≤ h.degree.get x + markCost (h := h) x + pendingCost pending x

/-- The empty forest has no child histories or losses. -/
def emptyHistory (n : Nat) : History (HeapReadiness.empty_rows n) none := by
  refine ⟨fun _ => [],?_,?_⟩
  · intro p i fits
    simp [children,HeapReadiness.empty_rows] at fits
  · simp

theorem History.linkOrder {h : Forest n} {r : Rows h} (history : History r none)
    (p : Site n) (i : Fin (children r p).length) :
    i.val ≤ h.degree.get ((children r p).get i) + 1 := by
  have earlier := (history.preceding p i.val i.isLt).length_le
  have atI := (children_mem r p _).mp (List.get_mem _ i)
  have loss := history.lost _ p atI.1 atI.2
  have prefixLength : ((children r p).take i.val).length = i.val := by simp
  rw [prefixLength] at earlier
  change i.val ≤ (history.earlier ((children r p).get i)).length at earlier
  unfold pendingCost markCost at loss
  simp only [reduceCtorEq,ite_false,Nat.add_zero] at loss
  split at loss <;> omega

/-- A completed cascade supplies the exact pointer rows and degree-order
hypothesis required by batched Fibonacci-heap traversal. -/
def History.childRows {h : Forest n} {r : Rows h} (history : History r none) : ChildRows h where
  chronological := children r
  follows p _ := by simpa [children,HeapReadiness.rowHead] using r.follows (some p)
  counted p _ := (children_length r p).symm
  inside p _ x occurs := by simpa [liveSet] using ((children_mem r p x).mp occurs).1
  owned p _ x occurs := ((children_mem r p x).mp occurs).2
  distinct p _ := by simpa [children] using r.unique (some p)
  losses p _ i := history.linkOrder p i

private def root_absorbs {h : Forest n} {r : Rows h} {x : Site n}
    (root : h.parent.get x = none) (history : History r (some x)) : History r none := by
  refine ⟨history.earlier,history.preceding,?_⟩
  intro y p live parent
  have different : x ≠ y := fun eq => by subst y; rw [root] at parent; contradiction
  simpa [pendingCost,different] using history.lost y p live parent

private def markRows {h : Forest n} (r : Rows h) (x : Site n) : Rows (setMark h x) :=
  ⟨r.row,r.unique,r.owns,r.reads,r.degree⟩

private def mark_absorbs {h : Forest n} {r : Rows h} {x : Site n}
    (before : h.marked.get x = false) (history : History r (some x)) : History (markRows r x) none := by
  refine ⟨history.earlier,history.preceding,?_⟩
  intro y p live parent
  have old := history.lost y p live parent
  change (history.earlier y).length ≤ h.degree.get y + markCost (h := setMark h x) y + pendingCost none y
  by_cases eq : y = x
  · subst y
    simpa [markCost,pendingCost,before] using old
  · simpa [markCost,pendingCost,eq,Ne.symm eq] using old

/-- Cutting a child removes it from its old sibling row. The next pending
loss belongs to its former parent, even when the cut was a cascading cut. -/
theorem cut_history {h : Forest n} {r : Rows h} {pending : Option (Site n)}
    (history : History r pending) (x p : Site n) (live : h.live.get x = true)
    (owner : h.parent.get x = some p) (pendingAt : pending = none ∨ pending = some x) :
    ∃ r' : Rows (cut h x p), Nonempty (History r' (some p)) := by
  obtain ⟨r',erased,_,retains⟩ := HeapReadiness.cut_rows r x p live owner
  have sub (q : Site n) : children r' q <+ children r q := by
    by_cases same : q = p
    · subst q
      unfold children
      rw [erased]
      exact List.erase_sublist.reverse
    · unfold children
      rw [retains (some q) (fun eq => same (Option.some.inj eq)) (by simp)]
  refine ⟨r',⟨⟨history.earlier,?_,?_⟩⟩⟩
  · intro q i fits
    obtain ⟨j,hj,read,pre⟩ := prefix_of_sublist (sub q) fits
    rw [read]
    exact pre.trans (history.preceding q j hj)
  · intro y q alive parent
    have other : y ≠ x := by
      intro eq
      subst y
      simp at parent
    have previous : h.parent.get y = some q := by simpa [other] using parent
    have noDebt : pendingCost pending y = 0 := by
      rcases pendingAt with rfl | rfl <;> simp [pendingCost,Ne.symm other]
    have old := history.lost y q alive previous
    rw [noDebt,Nat.add_zero] at old
    have degree := (HandledHeap.cut_links h x p y).2.2.2
    change (history.earlier y).length ≤ (cut h x p).degree.get y +
      markCost (h := cut h x p) y + pendingCost (some p) y
    simp only [degree,markCost,HandledHeap.cut_mark,ite_eq_right other,pendingCost]
    by_cases former : y = p
    · subst y
      simp [markCost] at old ⊢
      omega
    · simpa [markCost,former,Ne.symm former] using old

/-- The equal-degree link installs the winner's actual current row as the
loser's older siblings. The mark resets and no child loss is pending. -/
theorem link_history {h : Forest n} {r : Rows h} (history : History r none)
    (x p : Site n) (different : x ≠ p) (live : h.live.get x = true) (root : h.parent.get x = none)
    (sameDegree : h.degree.get x = h.degree.get p) :
    ∃ r' : Rows (linkRoots h x p), Nonempty (History r' none) := by
  obtain ⟨r',_,attached,retains⟩ := HeapReadiness.link_rows r x p live root
  let earlier := fun y => if y = x then children r p else history.earlier y
  have unchanged (q : Site n) (other : q ≠ p) : children r' q = children r q := by
    unfold children
    rw [retains (some q) (by simp) (fun eq => other (Option.some.inj eq))]
  have grew : children r' p = children r p ++ [x] := by simp [children,attached]
  have noBefore (q : Site n) : x ∉ children r q := by
    intro previously
    have edge := ((children_mem r q x).mp previously).2
    rw [root] at edge
    contradiction
  refine ⟨r',⟨⟨earlier,?_,?_⟩⟩⟩
  · intro q i fits
    have keep (j : Nat) (old : j < (children r q).length) :
        (children r q).take j <+ earlier (children r q)[j] := by
      have other : (children r q)[j] ≠ x := fun eq => noBefore q (eq ▸ List.getElem_mem old)
      simpa [earlier,other] using history.preceding q j old
    by_cases same : q = p
    · subst q
      by_cases old : i < (children r p).length
      · simp only [grew,List.take_append_of_le_length old.le,List.getElem_append_left old]
        exact keep i old
      · have last : i = (children r p).length := by simp [grew] at fits; omega
        subst i
        simp [grew,earlier,List.getElem_append_right]
    · simpa only [unchanged q same] using keep i (by simpa only [unchanged q same] using fits)
  · intro y q alive parent
    have degree := (HandledHeap.linkRoots_links h x p y).2.2.2
    simp only [pendingCost,reduceCtorEq,ite_false,Nat.add_zero]
    by_cases added : y = x
    · subst y
      simp [earlier,children_length,degree,different,sameDegree]
    · have previous : h.parent.get y = some q := by simpa [added] using parent
      have old := history.lost y q alive previous
      have keepMark : (linkRoots h x p).marked.get y = h.marked.get y := by simp [linkRoots,added]
      simp only [earlier,ite_eq_right added,degree,markCost,keepMark]
      simp only [pendingCost,reduceCtorEq,ite_false,Nat.add_zero,markCost] at old
      by_cases grows : y = p
      · subst y
        simp
        omega
      · simpa [grows] using old

private theorem cascade_history {h : Forest n} {r : Rows h} {x : Site n} (fuel : Nat)
    (history : History r (some x)) (parents : HandledHeap.Parents h) (live : h.live.get x = true)
    (finished : (cascade h x fuel).finished = true) :
    ∃ r' : Rows (cascade h x fuel).forest, Nonempty (History r' none) := by
  induction fuel generalizing h x with
  | zero => simp [cascade] at finished
  | succ fuel ih =>
    cases owner : h.parent.get x with
    | none =>
      rw [show (cascade h x (fuel+1)).forest = h by simp [cascade,owner]]
      exact ⟨r,⟨root_absorbs owner history⟩⟩
    | some p =>
      cases marked : h.marked.get x with
      | false =>
        rw [show (cascade h x (fuel+1)).forest = setMark h x by simp [cascade,owner,marked]]
        exact ⟨markRows r x,⟨mark_absorbs marked history⟩⟩
      | true =>
        obtain ⟨next,⟨pending⟩⟩ := cut_history history x p live owner (.inr rfl)
        have done : (cascade (cut h x p) p fuel).finished = true := by
          simpa only [cascade,owner,marked,ite_true] using finished
        have liveP : (cut h x p).live.get p = true := parents.liveParent x p live owner
        rw [show (cascade h x (fuel+1)).forest = (cascade (cut h x p) p fuel).forest by
          simp [cascade,owner,marked]]
        exact ih pending (HandledHeap.cut_parents parents x p) liveP done

/-- A physical cut followed by its actual bounded cascade re-establishes
the clean one-loss certificate. Parent acyclicity proves termination. -/
theorem cutCascade_history {h : Forest n} {r : Rows h} (history : History r none)
    (x p : Site n) (parents : HandledHeap.Parents h) (live : h.live.get x = true) (owner : h.parent.get x = some p) :
    ∃ r' : Rows (cutCascade h x p).forest, Nonempty (History r' none) := by
  obtain ⟨next,⟨pending⟩⟩ := cut_history history x p live owner (.inl rfl)
  exact cascade_history n pending (HandledHeap.cut_parents parents x p) (parents.liveParent x p live owner)
    (HandledHeap.cutCascade_finished h x p parents)

/-- Exact physical rows and the clean chronological certificate. -/
def Certified (h : Forest n) : Prop := ∃ r : Rows h, Nonempty (History r none)

theorem empty_certified (n : Nat) : Certified (HandledHeap.empty n) :=
  ⟨_,⟨emptyHistory n⟩⟩

theorem Certified.childRows {h : Forest n} (cert : Certified h) : Nonempty (ChildRows h) := by
  obtain ⟨r,⟨history⟩⟩ := cert
  exact ⟨history.childRows⟩

/-- The sum counts traversed physical pointers for the given live handles. -/
theorem Certified.batch_reads {h : Forest n} (cert : Certified h) (batch : Finset (Site n))
    (live : batch ⊆ liveSet h) (positive : 0 < batch.card) :
    batch.sum (fun x => (HandledHeap.readChildren h x).length) ≤
      (3*((liveSet h).card/batch.card).log2+9)*batch.card := by
  obtain ⟨proof⟩ := cert.childRows
  exact proof.batch_reads batch live positive

/-- One bucket per possible live degree suffices with this logarithmic
capacity. This bound is computed from the handle count alone. -/
def bucketCapacity (n : Nat) : Nat := 3*(n.log2+1)

theorem Certified.degree_lt_capacity_of_live_le {h : Forest n} (cert : Certified h) (x : Site n)
    (live : h.live.get x = true) {B : Nat} (bounded : (liveSet h).card ≤ B) :
    h.degree.get x < bucketCapacity B := by
  obtain ⟨rows⟩ := cert.childRows
  let view := rows.tailView
  let j := B.log2+1
  have inView : x ∈ view.live := by simpa [view,ChildRows.tailView,liveSet] using live
  have equal : HeapTail.degree view x = h.degree.get x := (rows.counted x inView).symm
  by_contra! large
  have high : x ∈ HeapTail.high view (3*j) := Finset.mem_filter.mpr ⟨inView,by simpa [equal,bucketCapacity,j] using large⟩
  have positive : 1 ≤ HeapTail.h view (3*j) := Finset.card_pos.mpr ⟨x,high⟩
  have count : view.live.card ≤ B := bounded
  have power : B < 2^j := Nat.lt_log2_self
  have lower := Nat.mul_le_mul_left (2^j) positive
  have upper := HeapTail.exponential view j
  omega

theorem Certified.degree_lt_capacity {h : Forest n} (cert : Certified h) (x : Site n)
    (live : h.live.get x = true) : h.degree.get x < bucketCapacity n :=
  cert.degree_lt_capacity_of_live_le x live (by simpa using Finset.card_le_univ (liveSet h))

theorem Certified.insert {h : Forest n} (cert : Certified h) (x : Site n)
    (parents : HandledHeap.Parents h) (fresh : h.live.get x = false) :
    Certified (HandledHeap.insertRoot h x) := by
  obtain ⟨r,⟨history⟩⟩ := cert
  obtain ⟨r',_,unchanged⟩ := HeapReadiness.insert_rows r x parents fresh
  have same (p : Site n) : children r' p = children r p := by simp [children,unchanged]
  refine ⟨r',⟨⟨history.earlier,?_,?_⟩⟩⟩
  · intro p i fits
    simpa only [same p] using history.preceding p i (by simpa only [same p] using fits)
  · intro y p live parent
    have different : y ≠ x := by
      intro eq
      subst y
      simp [HandledHeap.insertRoot] at parent
    have alive : h.live.get y = true := by simpa [HandledHeap.insertRoot,different] using live
    have edge : h.parent.get y = some p := by simpa [HandledHeap.insertRoot,different] using parent
    simpa [HandledHeap.insertRoot,markCost,different] using history.lost y p alive edge

theorem Certified.decrease {W : Type*} [LinearOrder W] {q : HandledHeap.Queue n W}
    (cert : Certified q.forest) (x : Site n) (key : W) (parents : HandledHeap.Parents q.forest)
    (live : q.forest.live.get x = true) : Certified (HandledHeap.decrease q x key).1.forest := by
  obtain ⟨r,⟨history⟩⟩ := cert
  change Certified (HandledHeap.decreaseTopology q x key).forest
  unfold HandledHeap.decreaseTopology
  split
  · exact ⟨r,⟨history⟩⟩
  · rename_i p parent
    split
    · exact ⟨r,⟨history⟩⟩
    · split
      · exact cutCascade_history history x p parents live parent
      · exact ⟨r,⟨history⟩⟩

section Consolidation

open HeapConsolidation

variable {b : Nat} {W : Type*} [LinearOrder W]

/-- Each actual collision has equal recorded degrees by the bucket index.
The winner can recurse into the next bucket with the updated history. -/
theorem place_history (keys : Vector (Option W) n) (s : State n b) (x : Site n) (fuel : Nat)
    (history : Certified s.forest) (valid : ValidBuckets s) (root : Root s.forest x)
    (fresh : ¬ Present s.buckets x) : Certified (place keys s x fuel).state.forest := by
  induction fuel generalizing s x with
  | zero => exact history
  | succ fuel ih =>
    by_cases fits : s.forest.degree.get x < b
    · let i : Fin b := ⟨s.forest.degree.get x,fits⟩
      cases row : s.buckets.get i with
      | none => simpa [place,fits,show (⟨s.forest.degree.get x,fits⟩ : Fin b) = i from rfl,row] using history
      | some y =>
        let both := pair keys x y
        let next : State n b := ⟨linkRoots s.forest both.2 both.1,slot s.buckets i none⟩
        have faces : (both.1=x ∧ both.2=y) ∨ (both.1=y ∧ both.2=x) := by
          unfold both pair
          split
          · split <;> simp
          · simp
          · simp
        obtain ⟨rootY,degreeY⟩ := valid i y row
        have apart : x ≠ y := fun eq => fresh ⟨i,eq.symm ▸ row⟩
        have equal : s.forest.degree.get y = s.forest.degree.get x := degreeY
        have data : both.2 ≠ both.1 ∧ Root s.forest both.2 ∧
            s.forest.degree.get both.2 = s.forest.degree.get both.1 := by
          rcases faces with ⟨win,lose⟩ | ⟨win,lose⟩
          · simpa only [win,lose] using And.intro apart.symm (And.intro rootY equal)
          · simpa only [win,lose] using And.intro apart (And.intro root equal.symm)
        have once : (place keys s x 1).state = next ∧ (place keys s x 1).extra = some both.1 := by
          simp [place,fits,show (⟨s.forest.degree.get x,fits⟩ : Fin b) = i from rfl,row,next,both]
        have stage := place_roots keys s x 1 valid root fresh
        have nextValid : ValidBuckets next := once.1 ▸ stage.1
        have nextReady : Root next.forest both.1 ∧ ¬ Present next.buckets both.1 :=
          once.1 ▸ stage.2 both.1 once.2
        obtain ⟨r,⟨witness⟩⟩ := history
        have nextHistory : Certified next.forest := link_history witness both.2 both.1 data.1 data.2.1.1 data.2.1.2 data.2.2
        simpa [place,fits,show (⟨s.forest.degree.get x,fits⟩ : Fin b) = i from rfl,row,next,both] using
          ih next both.1 nextHistory nextValid nextReady.1 nextReady.2
    · simpa [place,fits] using history

theorem place_no_extra_of_live_le (keys : Vector (Option W) n) (s : State n b) (x : Site n)
    (history : Certified s.forest) (valid : ValidBuckets s) (root : Root s.forest x)
    (fresh : ¬ Present s.buckets x) {B : Nat} (bounded : (liveSet s.forest).card ≤ B)
    (capacity : bucketCapacity B ≤ b) :
    (place keys s x (b+1)).extra = none := by
  cases output : (place keys s x (b+1)).extra with
  | none => rfl
  | some y =>
    have enough : occupied s.buckets < b+1 := Nat.lt_succ_of_le (occupied_le _)
    have tooLarge := extra_degree keys s x y (b+1) enough output
    have live := ((place_roots keys s x (b+1) valid root fresh).2 y output).1.1
    have after := place_history keys s x (b+1) history valid root fresh
    have stillBounded : (liveSet (place keys s x (b+1)).state.forest).card ≤ B := by
      simpa only [liveSet,HeapDeleteMin.place_live] using bounded
    have bound := after.degree_lt_capacity_of_live_le y live stillBounded
    omega

theorem place_no_extra (keys : Vector (Option W) n) (s : State n b) (x : Site n)
    (history : Certified s.forest) (valid : ValidBuckets s) (root : Root s.forest x)
    (fresh : ¬ Present s.buckets x) (capacity : bucketCapacity n ≤ b) :
    (place keys s x (b+1)).extra = none :=
  place_no_extra_of_live_le keys s x history valid root fresh
    (by simpa using Finset.card_le_univ (liveSet s.forest)) capacity

private theorem collect_properties (keys : Vector (Option W) n) (s : State n b) (roots : List (Site n))
    (history : Certified s.forest) (valid : ValidBuckets s) (unique : roots.Nodup)
    (ready : ∀ x∈roots, Root s.forest x ∧ ¬ Present s.buckets x) :
    Certified (collect keys s roots).state.forest ∧
      (∀ B, (liveSet s.forest).card ≤ B → bucketCapacity B ≤ b → (collect keys s roots).extra = []) := by
  induction roots generalizing s with
  | nil => exact ⟨history,fun _ _ _ => rfl⟩
  | cons x xs ih =>
    obtain ⟨different,tailUnique⟩ := List.nodup_cons.mp unique
    obtain ⟨root,unused⟩ := ready x (by simp)
    let first := place keys s x (b+1)
    have advanced : Certified first.state.forest := place_history keys s x (b+1) history valid root unused
    have buckets := (place_roots keys s x (b+1) valid root unused).1
    have remaining : ∀ y∈xs, Root first.state.forest y ∧ ¬ Present first.state.buckets y := by
      intro y mem
      have apart : y ≠ x := fun eq => different (eq ▸ mem)
      obtain ⟨was,absent⟩ := ready y (List.mem_cons_of_mem x mem)
      have reads := place_untouched keys s x y (b+1) apart absent
      refine ⟨⟨reads.1.trans was.1,reads.2.trans was.2⟩,?_⟩
      intro found
      exact (place_origin keys s x y (b+1) (.inr found)).elim apart absent
    obtain ⟨complete,noOverflow⟩ := ih first.state advanced buckets tailUnique remaining
    refine ⟨complete,?_⟩
    intro B bounded capacity
    have firstFits : first.extra = none := place_no_extra_of_live_le keys s x history valid root unused bounded capacity
    have stillBounded : (liveSet first.state.forest).card ≤ B := by
      simpa only [first,liveSet,HeapDeleteMin.place_live] using bounded
    change first.extra.toList ++ (collect keys first.state xs).extra = []
    rw [firstFits]
    exact noOverflow B stillBounded capacity

theorem collect_history (keys : Vector (Option W) n) (s : State n b) (roots : List (Site n))
    (history : Certified s.forest) (valid : ValidBuckets s) (unique : roots.Nodup)
    (ready : ∀ x∈roots, Root s.forest x ∧ ¬ Present s.buckets x) :
    Certified (collect keys s roots).state.forest :=
  (collect_properties keys s roots history valid unique ready).1

theorem collect_no_extra (keys : Vector (Option W) n) (s : State n b) (roots : List (Site n))
    (history : Certified s.forest) (valid : ValidBuckets s) (unique : roots.Nodup)
    (ready : ∀ x∈roots, Root s.forest x ∧ ¬ Present s.buckets x) (capacity : bucketCapacity n ≤ b) :
    (collect keys s roots).extra = [] :=
  (collect_properties keys s roots history valid unique ready).2 n
    (by simpa using Finset.card_le_univ (liveSet s.forest)) capacity

theorem consolidate_history (keys : Vector (Option W) n) (h : Forest n) (capacity : Nat)
    (history : Certified h) : Certified (consolidate keys h capacity).state.forest := by
  obtain ⟨r,witness⟩ := history
  have read := r.read_roots
  apply collect_history keys ⟨h,Vector.replicate capacity none⟩ _ ⟨r,witness⟩
  · intro i x row
    simp [Vector.get] at row
  · simpa only [read] using r.unique none
  · intro x mem
    refine ⟨(r.owns none x).mp (read ▸ mem),?_⟩
    rintro ⟨i,seen⟩
    simp [Vector.get] at seen

end Consolidation

section Extraction

open HeapDeleteMin (removeRoot promote afterPromotion finish plan Ready inputs)

theorem Certified.removeRoot {h : Forest n} (cert : Certified h) (x : Site n)
    (root : HeapConsolidation.Root h x) : Certified (removeRoot h x) := by
  obtain ⟨r,⟨history⟩⟩ := cert
  obtain ⟨r',_,unchanged⟩ := HeapReadiness.remove_rows r x root
  have same (p : Site n) : children r' p = children r p := by simp [children,unchanged]
  refine ⟨r',⟨⟨history.earlier,?_,?_⟩⟩⟩
  · intro p i fits
    simpa only [same p] using history.preceding p i (by simpa only [same p] using fits)
  · intro y p live parent
    have different : y ≠ x := by
      intro eq
      subst y
      simp [HeapDeleteMin.removeRoot] at live
    have alive : h.live.get y = true := by simpa [HeapDeleteMin.removeRoot,different] using live
    simpa [HeapDeleteMin.removeRoot,markCost,different] using history.lost y p alive parent

private theorem promote_history {h : Forest n} (cert : Certified h) (p : Site n)
    (root : h.parent.get p = none) (sites : List (Site n)) (unique : sites.Nodup)
    (ready : ∀ x∈sites, h.live.get x = true ∧ h.parent.get x = some p) :
    Certified (promote h p sites) := by
  induction sites generalizing h with
  | nil => exact cert
  | cons x xs ih =>
    obtain ⟨absent,tailUnique⟩ := List.nodup_cons.mp unique
    obtain ⟨live,owner⟩ := ready x (by simp)
    obtain ⟨r,⟨history⟩⟩ := cert
    obtain ⟨next,⟨pending⟩⟩ := cut_history history x p live owner (.inl rfl)
    have top : (cut h x p).parent.get p = none := by simp [root]
    apply ih ⟨next,⟨root_absorbs top pending⟩⟩ top tailUnique
    intro y mem
    have different : y ≠ x := fun eq => absent (eq ▸ mem)
    obtain ⟨alive,edge⟩ := ready y (List.mem_cons_of_mem x mem)
    exact ⟨alive,by simpa only [HandledHeap.cut_parent,ite_eq_right different] using edge⟩

theorem Certified.afterPromotion {h : Forest n} (cert : Certified h) (x : Site n)
    (root : HeapConsolidation.Root h x) : Certified (afterPromotion h x) := by
  have removed := cert.removeRoot x root
  obtain ⟨r,_⟩ := cert
  apply promote_history removed x root.2 (HandledHeap.readChildren h x)
  · rw [r.read_children]
    exact r.unique (some x)
  · intro y mem
    have old := (r.owns (some x) y).mp (r.read_children x ▸ mem)
    have different : y ≠ x := by
      intro eq
      subst y
      rw [root.2] at old
      simp at old
    exact ⟨by simpa [HeapDeleteMin.removeRoot,different] using old.1,old.2⟩

variable {W : Type*} [LinearOrder W]

/-- The exact pointer obligations for a selected root follow from the
chronological certificate. -/
theorem Certified.ready {q : HandledHeap.Queue n W} (cert : Certified q.forest) (x : Site n)
    (root : HeapConsolidation.Root q.forest x) (parents : HandledHeap.Parents q.forest)
    (ordered : HandledHeap.HeapOrdered q)
    (keys : ∀ v, q.forest.live.get v = true ↔ ∃ k, q.key.get v = some k) : Ready q x := by
  obtain ⟨r,_⟩ := cert
  exact r.delete_ready x root parents ordered keys

private theorem Certified.plan_properties {q : HandledHeap.Queue n W} (cert : Certified q.forest) (x : Site n)
    (capacity : Nat) (root : HeapConsolidation.Root q.forest x)
    (parents : HandledHeap.Parents q.forest) (ordered : HandledHeap.HeapOrdered q)
    (keys : ∀ v, q.forest.live.get v = true ↔ ∃ k, q.key.get v = some k) :
    Certified (plan q x capacity).state.forest ∧
      (∀ B, (liveSet q.forest).card ≤ B → bucketCapacity B ≤ capacity → (plan q x capacity).extra = []) := by
  have promoted := cert.afterPromotion x root
  have ready := cert.ready x root parents ordered keys
  have subset : liveSet (HeapDeleteMin.afterPromotion q.forest x) ⊆ liveSet q.forest := by
    intro v present
    have on := (Finset.mem_filter.mp present).2
    rw [HeapDeleteMin.promotionLive] at on
    split at on
    · contradiction
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,on⟩
  let state : HeapConsolidation.State n capacity :=
    ⟨HeapDeleteMin.afterPromotion q.forest x,Vector.replicate capacity none⟩
  have empty : HeapConsolidation.ValidBuckets state := by
    intro i y row
    simp [state,Vector.get] at row
  have allReady : ∀ y∈inputs q.forest x, HeapConsolidation.Root state.forest y ∧
      ¬ HeapConsolidation.Present state.buckets y := by
    intro y mem
    refine ⟨(HeapDeleteMin.input_iff ready y).mp mem,?_⟩
    rintro ⟨i,row⟩
    simp [state,Vector.get] at row
  have checked := collect_properties (HeapDeleteMin.remainingKeys q x) state (inputs q.forest x)
    promoted empty (HeapDeleteMin.inputs_unique ready) allReady
  exact ⟨checked.1,fun B bounded enough => checked.2 B ((Finset.card_le_card subset).trans bounded) enough⟩

/-- The actual extraction and consolidation preserve chronological order
and the child-loss bound. The prepared row obligations come from history. -/
theorem Certified.finish {q : HandledHeap.Queue n W} (cert : Certified q.forest) (x : Site n)
    (capacity : Nat) (root : HeapConsolidation.Root q.forest x)
    (parents : HandledHeap.Parents q.forest) (ordered : HandledHeap.HeapOrdered q)
    (keys : ∀ v, q.forest.live.get v = true ↔ ∃ k, q.key.get v = some k) :
    Certified (finish q x capacity).forest :=
  (cert.plan_properties x capacity root parents ordered keys).1

theorem Certified.plan_no_extra {q : HandledHeap.Queue n W} (cert : Certified q.forest) (x : Site n)
    (capacity : Nat) (root : HeapConsolidation.Root q.forest x)
    (parents : HandledHeap.Parents q.forest) (ordered : HandledHeap.HeapOrdered q)
    (keys : ∀ v, q.forest.live.get v = true ↔ ∃ k, q.key.get v = some k)
    (enough : bucketCapacity n ≤ capacity) : (plan q x capacity).extra = [] :=
  (cert.plan_properties x capacity root parents ordered keys).2 n
    (by simpa using Finset.card_le_univ (liveSet q.forest)) enough

/-- A batch can allocate from an upper bound on the number of live
handles, independent of the size of the underlying dense handle arrays. -/
theorem Certified.plan_no_extra_of_live_le {q : HandledHeap.Queue n W} (cert : Certified q.forest) (x : Site n)
    (capacity : Nat) (root : HeapConsolidation.Root q.forest x)
    (parents : HandledHeap.Parents q.forest) (ordered : HandledHeap.HeapOrdered q)
    (keys : ∀ v, q.forest.live.get v = true ↔ ∃ k, q.key.get v = some k)
    {B : Nat} (bounded : (liveSet q.forest).card ≤ B)
    (enough : bucketCapacity B ≤ capacity) : (plan q x capacity).extra = [] :=
  (cert.plan_properties x capacity root parents ordered keys).2 B bounded enough

theorem Certified.deleteMin {q : HandledHeap.Queue n W} (cert : Certified q.forest) (capacity : Nat)
    (root : ∀ x, q.minimum = some x → HeapConsolidation.Root q.forest x)
    (parents : HandledHeap.Parents q.forest) (ordered : HandledHeap.HeapOrdered q)
    (keys : ∀ v, q.forest.live.get v = true ↔ ∃ k, q.key.get v = some k)
    {result : HeapDeleteMin.Deleted n W} (removed : HeapDeleteMin.deleteMin q capacity = some result) :
    Certified result.remaining.forest := by
  cases selected : q.minimum with
  | none => simp [HeapDeleteMin.deleteMin,selected] at removed
  | some x =>
    cases weight : q.key.get x with
    | none => simp [HeapDeleteMin.deleteMin,selected,weight] at removed
    | some k =>
      have same : (⟨x,k,HeapDeleteMin.finish q x capacity⟩ : HeapDeleteMin.Deleted n W) = result := by
        simpa [HeapDeleteMin.deleteMin,selected,weight] using removed
      cases same
      exact cert.finish x capacity (root x selected) parents ordered keys

end Extraction

end UndirectedSSSP.HeapDegreeHistory
