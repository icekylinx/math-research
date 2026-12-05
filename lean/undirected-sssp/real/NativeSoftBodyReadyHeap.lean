import NativeWarmMaster
import NativeSoftBodyFrontier

/-! Physical callback priorities with the original roster's deterministic tie
order. Each numbered position is a heap handle. Point updates use the same
handled assignment and amortized accounting as the warm master. -/
noncomputable section
namespace UndirectedSSSP.NativeSoftBodyReadyHeap
open scoped NNReal
open IndexedPassiveRetirement (TicketOrder)
open HandledHeap (Queue Site liveSet)
open NativeWarmMaster (Valid assign)
open HeapDeleteCost (workPotential)

abbrev Key := ℝ≥0 ×ₗ Nat
def rankKey (z : ℝ≥0) (i : Nat) : Key := toLex (z,i)

private theorem ranked {z w : ℝ≥0} {i j : Nat} :
    rankKey z i≤rankKey w j ↔ z<w ∨ (z=w ∧ i≤j) := Prod.Lex.toLex_le_toLex

private theorem least_rank (price : T→Option ℝ≥0) (xs : List T) {i : Nat} {t : T} {p : ℝ≥0}
    (selected : xs[i]?=some t) (finite : price t=some p)
    (least : ∀j u w,xs[j]?=some u → price u=some w → rankKey p i≤rankKey w j) :
    RawRetirement.minimum price xs=some (t,p) := by
  induction xs generalizing i with
  | nil => simp at selected
  | cons a xs ih =>
    cases i with
    | zero =>
      have eq : a=t := Option.some.inj selected
      subst t
      cases best : RawRetirement.minimum price xs with
      | none => simp [RawRetirement.minimum,best,finite]
      | some pair =>
        obtain ⟨u,w⟩ := pair
        have law := RawRetirement.minimum_spec price xs
        rw [best] at law
        obtain ⟨j,here⟩ := List.mem_iff_getElem?.mp law.1
        have le := ranked.mp (least (j+1) u w (by simpa using here) law.2.1)
        have cheap : p≤w := le.elim LT.lt.le (fun h => h.1.le)
        simp [RawRetirement.minimum,best,finite,cheap]
    | succ i =>
      have rest := ih (i:=i) (by simpa using selected) (fun j u w here known => by
        have ord := ranked.mp (least (j+1) u w (by simpa using here) known)
        exact ranked.mpr (ord.imp_right fun h => ⟨h.1,Nat.le_of_succ_le_succ h.2⟩))
      cases head : price a with
      | none => simp [RawRetirement.minimum,head,rest]
      | some z =>
        have ord := ranked.mp (least 0 a z rfl head)
        have cheap : ¬z≤p := not_le.mpr (ord.resolve_right fun h => Nat.not_succ_le_zero _ h.2)
        simp [RawRetirement.minimum,head,rest,cheap]

variable (order : TicketOrder T)
abbrev Heap (order : TicketOrder T) := Queue order.entries.size Key

def item (i : Fin order.entries.size) := order.entries[i.val]
def Atlas (price : T→Option ℝ≥0) (q : Heap order) : Prop :=
  Valid q ∧ ∀i,q.key.get i=(price (item order i)).map (rankKey · i.val)

def winner (q : Heap order) := q.minimum.bind fun i =>
  (q.key.get i).map fun z => (item order i,(ofLex z).1)

theorem winner_exact {price : T→Option ℝ≥0} {q : Heap order} (fits : Atlas order price q) :
    winner order q=RawRetirement.minimum price order.entries.toList := by
  have best := fits.1.heap.minimum
  cases seen : q.minimum with
  | none =>
    rw [seen] at best
    have missing (x) (listed : x∈order.entries.toList) : price x=none := by
      obtain ⟨j,read⟩ := List.mem_iff_getElem?.mp listed
      rw [Array.getElem?_toList] at read
      obtain ⟨ok,stored⟩ := Array.getElem?_eq_some_iff.mp read
      let i : Fin order.entries.size := ⟨j,ok⟩
      have same : item order i=x := stored
      have k := (fits.2 i).symm.trans (best i)
      rw [same] at k
      cases hx : price x <;> simp_all
    cases result : RawRetirement.minimum price order.entries.toList with
    | none => simp [winner,seen]
    | some pair =>
      have law := RawRetirement.minimum_spec price order.entries.toList
      rw [result] at law
      have impossible := missing pair.1 law.1
      rw [law.2.1] at impossible
      contradiction
  | some i =>
    rw [seen] at best
    obtain ⟨k,key,small⟩ := best
    have get := (fits.2 i).symm.trans key
    obtain ⟨p,finite,rfl⟩ := Option.map_eq_some_iff.mp get
    have stored : order.entries.toList[i.val]?=some (item order i) := by simp [item,i.isLt]
    have main := least_rank price order.entries.toList stored finite (fun j t w atJ priced => by
      rw [Array.getElem?_toList] at atJ
      obtain ⟨ok,equal⟩ := Array.getElem?_eq_some_iff.mp atJ
      let h : Fin order.entries.size := ⟨j,ok⟩
      have target : item order h=t := equal
      exact small h (rankKey w j) (by rw [fits.2,target,priced];rfl))
    simp only [winner,seen,Option.bind_some,key,Option.map_some,main,rankKey,ofLex_toLex]

structure Report (order : TicketOrder T) where
  heap : Heap order
  work : Nat
  rebuilds : Nat

def write (order : TicketOrder T) (i : Nat) (v : Option ℝ≥0) (s : Report order) : Report order :=
  if ok : i<order.entries.size then
    let out := assign order.entries.size s.heap ⟨i,ok⟩ (v.map (rankKey · i))
    ⟨out.queue,s.work+out.work+1,s.rebuilds+out.rebuild.toNat⟩
  else {s with work:=s.work+1}

def edit (q : Heap order) (xs : List Nat) (v : Option ℝ≥0) :=
  xs.foldl (fun s i => write order i v s) ⟨q,0,0⟩

private theorem edits (xs : List Nat) (v : Option ℝ≥0) (s : Report order) (start : Valid s.heap) :
    let o := xs.foldl (fun s i => write order i v s) s
    Valid o.heap ∧ (∀j,o.heap.key.get j=if j.val∈xs then v.map (rankKey · j.val) else s.heap.key.get j) ∧
      o.work+workPotential o.heap.forest+257*(order.entries.size.log2+1)*s.rebuilds≤
      s.work+workPotential s.heap.forest+31*xs.length+257*(order.entries.size.log2+1)*o.rebuilds := by
  induction xs generalizing s with
  | nil => exact ⟨start,by simp,by simp⟩
  | cons x xs ih =>
    let head := write order x v s
    have one : Valid head.heap ∧
        (∀j,head.heap.key.get j=if j.val=x then v.map (rankKey · j.val) else s.heap.key.get j) ∧
        head.work+workPotential head.heap.forest+257*(order.entries.size.log2+1)*s.rebuilds≤
          s.work+workPotential s.heap.forest+31+257*(order.entries.size.log2+1)*head.rebuilds := by
      by_cases fit : x<order.entries.size
      · let i : Fin order.entries.size := ⟨x,fit⟩
        let out := assign order.entries.size s.heap i (v.map (rankKey · x))
        have bound : (liveSet s.heap.forest).card≤order.entries.size := by simpa using Finset.card_le_univ (liveSet s.heap.forest)
        obtain ⟨ok,key,cost⟩ := NativeWarmMaster.assign_spec start order.entries.size bound i (v.map (rankKey · x))
        simp only [head,write,fit,↓reduceDIte]
        refine ⟨ok,?_,?_⟩
        · intro j; rw [key]; by_cases eq : j=i
          · subst j;simp [i]
          · simp [eq,show j.val≠x from fun h=>eq (Fin.ext h)]
        · change out.work+workPotential out.queue.forest≤workPotential s.heap.forest+30+
            (if out.rebuild then 257*(order.entries.size.log2+1) else 0) at cost
          change s.work+out.work+1+workPotential out.queue.forest+_≤_+_*(s.rebuilds+out.rebuild.toNat)
          cases tag : out.rebuild <;> simp only [tag,Bool.false_eq_true,↓reduceIte,Nat.add_zero,Bool.toNat_false,
            Bool.toNat_true,Nat.mul_add,Nat.mul_one] at cost ⊢ <;> omega
      · simp only [head,write,fit,↓reduceDIte]
        exact ⟨start,fun j => by rw [ite_eq_right (show j.val≠x by have := j.isLt;omega)],by omega⟩
    obtain ⟨ok,keys,work⟩ := ih head one.1
    let out := xs.foldl (fun s i=>write order i v s) head
    refine ⟨ok,?_,?_⟩
    · intro j
      rw [List.foldl_cons,keys,one.2.1]
      by_cases rest : j.val∈xs <;> by_cases eq : j.val=x <;> simp [rest,eq]
    · change out.work+workPotential out.heap.forest+257*(order.entries.size.log2+1)*head.rebuilds≤
          head.work+workPotential head.heap.forest+31*xs.length+257*(order.entries.size.log2+1)*out.rebuilds at work
      have paid := one.2.2
      change out.work+workPotential out.heap.forest+_≤_+31*(xs.length+1)+257*(order.entries.size.log2+1)*out.rebuilds
      omega

theorem refresh {old next : T→Option ℝ≥0} {q : Heap order} (prior : Atlas order old q) (t : T)
    (away : ∀x,x≠t → old x=next x) :
    let out := edit order q (order.positions t) (next t)
    Atlas order next out.heap ∧ out.work+workPotential out.heap.forest≤
      workPotential q.forest+31*(order.positions t).length+257*(order.entries.size.log2+1)*out.rebuilds := by
  obtain ⟨valid,keys,work⟩ := edits order (order.positions t) (next t) ⟨q,0,0⟩ prior.1
  refine ⟨⟨valid,?_,⟩,by simpa only [Nat.mul_zero,Nat.add_zero,Nat.zero_add,edit] using work⟩
  intro i
  unfold edit
  rw [keys]
  have read : order.entries[i.val]?=some (item order i) := Array.getElem?_eq_getElem i.isLt
  by_cases eq : item order i=t
  · rw [ite_eq_left ((order.positions_exact t i.val).mpr (read.trans (congrArg some eq))),eq]
  · rw [ite_eq_right (fun h => eq (Option.some.inj (read.symm.trans ((order.positions_exact t i.val).mp h)))),prior.2,away _ eq]

theorem edit_rebuilds (q : Heap order) (xs : List Nat) (v : Option ℝ≥0) :
    (edit order q xs v).rebuilds≤xs.length := by
  have go (s : Report order) (cs : List Nat) :
      (cs.foldl (fun st i => write order i v st) s).rebuilds≤s.rebuilds+cs.length := by
    induction cs generalizing s with
    | nil => rfl
    | cons j tail ih =>
      let now := write order j v s
      have first : now.rebuilds≤s.rebuilds+1 := by
        by_cases fit : j<order.entries.size
        · simp only [now,write,fit,↓reduceDIte]
          exact Nat.add_le_add_left (Bool.toNat_le _) _
        · simp [now,write,fit]
      have next := ih now
      change (tail.foldl _ now).rebuilds≤s.rebuilds+(tail.length+1)
      omega
  simpa only [edit,Nat.zero_add] using go ⟨q,0,0⟩ xs

def Decreases (old next : Option ℝ≥0) :=
  ∀v,old=some v → ∃z,next=some z ∧ z≤v

private theorem cheaply (xs : List Nat) (v : Option ℝ≥0) (s : Report order) (good : Valid s.heap)
    (low : ∀(i : Fin order.entries.size),i.val∈xs → ∀k,s.heap.key.get i=some k →
      ∃u,v.map (rankKey · i.val)=some u ∧ u≤k) :
    (xs.foldl (fun state i => write order i v state) s).rebuilds=s.rebuilds := by
  induction xs generalizing s with
  | nil => rfl
  | cons j rest ih =>
    let head := write order j v s
    have spec := edits order [j] v s good
    have zero : head.rebuilds=s.rebuilds := by
      by_cases ok : j<order.entries.size
      · let i : Fin order.entries.size := ⟨j,ok⟩
        cases seen : s.heap.key.get i with
        | none =>
          cases key : v.map (rankKey · j) <;>
            simp [head,write,ok,assign,show s.heap.key.get ⟨j,ok⟩=none from seen,key]
        | some k =>
          obtain ⟨u,same,le⟩ := low i List.mem_cons_self k seen
          change v.map (rankKey · j)=some u at same
          simp [head,write,ok,assign,show s.heap.key.get ⟨j,ok⟩=some k from seen,same,le]
      · simp [head,write,ok]
    have next (i : Fin order.entries.size) (mem : i.val∈rest) (k) (key : head.heap.key.get i=some k) :
        ∃u,v.map (rankKey · i.val)=some u ∧ u≤k := by
      have read := spec.2.1 i
      change head.heap.key.get i=_ at read
      rw [read] at key
      by_cases eq : i.val=j
      · exact ⟨k,by simpa only [List.mem_singleton,eq,↓reduceIte] using key,le_rfl⟩
      · exact low i (List.mem_cons_of_mem _ mem) k (by simpa only [List.mem_singleton,eq,↓reduceIte] using key)
    exact (ih head spec.1 next).trans zero

theorem decrease_cost {old next : T→Option ℝ≥0} {q : Heap order} (prior : Atlas order old q) (t : T)
    (low : Decreases (old t) (next t)) :
    (edit order q (order.positions t) (next t)).rebuilds=0 := by
  apply cheaply order (order.positions t) (next t) ⟨q,0,0⟩ prior.1
  intro i mem k key
  have same : item order i=t := Option.some.inj ((Array.getElem?_eq_getElem i.isLt).symm.trans ((order.positions_exact t i.val).mp mem))
  change q.key.get i=some k at key
  rw [prior.2,same] at key
  obtain ⟨p,oldKey,rfl⟩ := Option.map_eq_some_iff.mp key
  obtain ⟨z,newKey,lower⟩ := low p oldKey
  exact ⟨rankKey z i.val,by simp [newKey],ranked.mpr (lower.lt_or_eq.imp_right fun h=>⟨h,le_rfl⟩)⟩

end UndirectedSSSP.NativeSoftBodyReadyHeap
