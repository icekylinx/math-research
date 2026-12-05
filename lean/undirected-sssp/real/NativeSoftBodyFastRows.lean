import NativeSoftBodyPositions
import NativeSoftBodyRosterUnique

/-! An actual physical row that improves a live ticket performs one ordinary
handled update. Only retirement can rebuild the ready heap. The real position
buckets are singletons or empty because compiled memory-copy tickets are
distinct and a ticket belongs to exactly one body. -/
noncomputable section
namespace UndirectedSSSP.NativeSoftBodyFastRows
open scoped NNReal
open IndexedPassiveRetirement (Addressing Storage TicketOrder)
open NativeSoftBodyHeapClosure (Meter State Good Empty Paid install seed price update write pop relax run close)
open NativeSoftBodyReadyHeap (Atlas Heap edit Decreases)
open NativeSoftBodyPositions (Directory)
open HeapDeleteCost (workPotential)

variable {T : Type} [DecidableEq T]

private theorem finite_rotations (order : TicketOrder T) (before target : T→Option ℝ≥0) (s : Meter order)
    (good : Atlas order before s.heap) (low : ∀x,Decreases (before x) (target x))
    (narrow : ∀t,(order.positions t).length≤1) (xs : List T) :
    let out := seed order target s xs
    out.rebuilds=s.rebuilds ∧ out.positions≤s.positions+xs.length := by
  induction xs generalizing before s with
  | nil => exact ⟨rfl,le_rfl⟩
  | cons t xs ih =>
    let middle := fun x => if x=t then target x else before x
    let next := install order s t (target t)
    have center : middle t=target t := ite_eq_left rfl
    have ok := NativeSoftBodyReadyHeap.refresh order (next:=middle) good t (fun x ne => (ite_eq_right ne).symm)
    rw [center] at ok
    have ordinary := NativeSoftBodyReadyHeap.decrease_cost order good t (low t)
    have paid : next.rebuilds=s.rebuilds := by simp [next,install,ordinary]
    have updated (x) : Decreases (middle x) (target x) := by
      by_cases hit : x=t
      · intro v seen
        exact ⟨v,by simpa only [middle,ite_eq_left hit] using seen,le_rfl⟩
      · simpa only [middle,ite_eq_right hit] using low x
    obtain ⟨no,work⟩ := ih middle next ok.1 updated
    refine ⟨no.trans paid,?_⟩
    change (seed order target next xs).positions≤s.positions+(xs.length+1)
    change (seed order target next xs).positions≤s.positions+(order.positions t).length+xs.length at work
    have one := narrow t;omega

variable (addr : Addressing T n) (order : TicketOrder T) (admit : T → ℝ≥0 → Prop) [∀t z,Decidable (admit t z)]
def Down := ∀t p z,p≤z → admit t z → admit t p

def Counts (s out : State order n) :=
  out.meter.positions+s.pops+s.writes≤s.meter.positions+out.pops+out.writes ∧
  out.meter.rebuilds+s.pops≤s.meter.rebuilds+out.pops

omit [DecidableEq T] in
private theorem transitive {s mid out : State order n} (a : Counts order s mid) (b : Counts order mid out) :
    Counts order s out := by obtain ⟨_,_⟩ := a;obtain ⟨_,_⟩ := b;constructor <;> omega

private theorem offer_at (s : Storage n ℝ≥0) (t : T) (p : ℝ≥0) (down : Down admit) :
    Decreases (price addr admit s t) (price addr admit (s.write addr t p) t) := by
  intro v seen
  obtain ⟨held,raw,due⟩ := RawRetirement.eligible_some.mp seen
  obtain ⟨q,after,smaller⟩ := RawRetirement.improved_old p (⟨v,raw,le_rfl⟩ : RawRetirement.Covers ((s.view addr).raw t) v)
  refine ⟨q,RawRetirement.eligible_some.mpr ?_,smaller⟩
  rw [Storage.write_view]
  exact ⟨held,by simpa only [RawRetirement.write,↓reduceIte] using after,down t q v smaller due⟩

private theorem receive (s : State order n) (good : Good addr order admit s) (t : T) (p : ℝ≥0)
    (one : (order.positions t).length≤1) (down : Down admit) :
    Good addr order admit (write addr order admit s t p) ∧ Counts order s (write addr order admit s t p) := by
  let after := price addr admit (s.store.write addr t p)
  have away (x : T) (ne : x≠t) : price addr admit s.store x=after x := by
    simp only [after,price,Storage.write_view,RawRetirement.eligible,RawRetirement.write,ite_eq_right ne]
  have valid := NativeSoftBodyReadyHeap.refresh order good t away
  have no := NativeSoftBodyReadyHeap.decrease_cost order good t (offer_at addr admit s.store t p down)
  refine ⟨valid.1,?_,?_⟩
  · change s.meter.positions+(order.positions t).length+s.pops+s.writes≤s.meter.positions+s.pops+(s.writes+1)
    omega
  · change s.meter.rebuilds+(edit order s.meter.heap (order.positions t) (after t)).rebuilds+s.pops≤s.meter.rebuilds+s.pops
    rw [no];omega

private theorem removed (s : State order n) (good : Good addr order admit s) (t : T) (p : ℝ≥0)
    (one : (order.positions t).length≤1) :
    Good addr order admit (pop addr order admit s t p) ∧ Counts order s (pop addr order admit s t p) := by
  let after := price addr admit (s.store.mark addr t p)
  have away (x : T) (ne : x≠t) : price addr admit s.store x=after x := by
    simp only [after,price,Storage.mark_view,RawRetirement.eligible,RawRetirement.mark,ite_eq_right ne]
  have valid := NativeSoftBodyReadyHeap.refresh order good t away
  have erased := NativeSoftBodyReadyHeap.edit_rebuilds order s.meter.heap (order.positions t) (after t)
  refine ⟨valid.1,?_,?_⟩
  · change s.meter.positions+(order.positions t).length+s.pops+s.writes≤s.meter.positions+(s.pops+1)+s.writes
    omega
  · change s.meter.rebuilds+(edit order s.meter.heap (order.positions t) (after t)).rebuilds+s.pops≤s.meter.rebuilds+(s.pops+1)
    omega

private theorem scanned (down : Down admit) (narrow : ∀t,(order.positions t).length≤1)
    (p : ℝ≥0) (xs : List (T×ℝ≥0)) (s : State order n) (good : Good addr order admit s) :
    let out := relax addr order admit p xs s
    Good addr order admit out ∧ Counts order s out := by
  induction xs generalizing s with
  | nil => exact ⟨good,le_rfl,le_rfl⟩
  | cons tw xs ih =>
    obtain ⟨t,w⟩ := tw
    obtain ⟨ok,one⟩ := receive addr order admit s good t (p+w) (narrow t) down
    obtain ⟨valid,later⟩ := ih _ ok
    exact ⟨valid,transitive order one later⟩

private theorem service (down : Down admit) (narrow : ∀t,(order.positions t).length≤1) (rows : T→List (T×ℝ≥0))
    (fuel : Nat) (s : State order n) (good : Good addr order admit s) : Counts order s (run addr order admit rows fuel s) := by
  induction fuel generalizing s with
  | zero => exact ⟨le_rfl,le_rfl⟩
  | succ fuel ih =>
    cases chosen : NativeSoftBodyReadyHeap.winner order s.meter.heap with
    | none => simpa only [run,chosen] using (show Counts order s s from ⟨le_rfl,le_rfl⟩)
    | some pair =>
      obtain ⟨t,z⟩ := pair
      obtain ⟨ok,one⟩ := removed addr order admit s good t z (narrow t)
      obtain ⟨valid,two⟩ := scanned addr order admit down narrow z (rows t) _ ok
      simpa only [run,chosen] using transitive order one (transitive order two (ih _ valid))

/-- One linear term for finite candidates, row writes and pops, and one
logarithmic term per popped ticket. Internal decreases never pay that term. -/
theorem work_ready (down : Down admit) (narrow : ∀t,(order.positions t).length≤1) (q : Heap order)
    (empty : Empty order q) (rows : T→List (T×ℝ≥0)) (store : Storage n ℝ≥0) (xs : List T)
    (found : NativeSoftBodyFrontier.ReadyFrontier addr order admit store xs) :
    let out := close addr order admit q rows store xs
    out.meter.work≤32*(xs.length+out.pops+out.writes)+257*(order.entries.size.log2+1)*out.pops := by
  let s := NativeSoftBodyHeapClosure.start addr order admit q store xs
  let out := close addr order admit q rows store xs
  have start := finite_rotations order (fun _ => none) (price addr admit store) ⟨q,0,0,0⟩ empty
    (fun _ _ h=>by contradiction) narrow xs
  have ready := NativeSoftBodyHeapClosure.started_ready addr order admit q empty store xs found
  obtain ⟨tests,pops⟩ := service addr order admit down narrow rows order.entries.size s ready.1
  change s.meter.rebuilds=0 ∧ s.meter.positions≤0+xs.length at start
  change out.meter.positions+0+0≤s.meter.positions+out.pops+out.writes at tests
  change out.meter.rebuilds+0≤s.meter.rebuilds+out.pops at pops
  have bound : out.meter.rebuilds≤out.pops := by omega
  have log_ := Nat.mul_le_mul_left (257*(order.entries.size.log2+1)) bound
  have bill := (NativeSoftBodyHeapClosure.actual_ready addr order admit q empty rows store xs found).2.2
  change out.meter.work+workPotential out.meter.heap.forest+31*0+257*(order.entries.size.log2+1)*0≤
    0+workPotential q.forest+31*out.meter.positions+257*(order.entries.size.log2+1)*out.meter.rebuilds+
      (xs.length+out.pops+out.writes) at bill
  rw [NativeSoftBodyHeapClosure.empty_credit order q empty] at bill
  change out.meter.work≤32*(xs.length+out.pops+out.writes)+257*(order.entries.size.log2+1)*out.pops
  omega

theorem work (down : Down admit) (narrow : ∀t,(order.positions t).length≤1) (q : Heap order)
    (empty : Empty order q) (rows : T→List (T×ℝ≥0)) (store : Storage n ℝ≥0) (xs : List T)
    (found : NativeSoftBodyFrontier.Frontier addr order store xs) :
    let out := close addr order admit q rows store xs
    out.meter.work≤32*(xs.length+out.pops+out.writes)+257*(order.entries.size.log2+1)*out.pops :=
  work_ready addr order admit down narrow q empty rows store xs
    (NativeSoftBodyFrontier.ready_of_finite addr order admit store xs found)

local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock

omit [DecidableEq T] in
theorem gate_down {A : Type} (ports : ClosedPhysicalRoot.Ports A T) (cuts : A→NativeCuts.Cut ℝ)
    (f : ProxyCalendar.Fire) (mono : ∀t,Monotone (ports.adjust t)) :
    Down (RawRetirement.InCut (⟨[],ClosedPhysicalRoot.gate ports cuts f⟩ : RawRetirement.Event T ℝ≥0)) := by
  intro t a z le hit
  change ClosedPhysicalRoot.gate ports cuts f t z=true at hit
  change ClosedPhysicalRoot.gate ports cuts f t a=true
  classical
  unfold ClosedPhysicalRoot.gate at hit ⊢
  obtain earlier | ⟨same,inside⟩ := of_decide_eq_true hit
  · exact decide_eq_true (.inl earlier)
  · exact decide_eq_true (.inr ⟨same,(cuts (ports.ticket t)).downward (mono t le) inside⟩)

section Source
open OriginalOutput (Graph)
open PhysicalBusiness (GraphRows)
open NativeSoftBodyBusiness (Index)
open NativeSoftBodyPositions (entries positions build)

variable {V I : Type} {G : Graph V ℝ≥0 I} {pt : T→V} {rows : GraphRows G pt} {owner : T→Option (Fin b)}

omit [DecidableEq T] in
private theorem numbered_nodup (idx : Index rows owner) (unique : rows.tickets.Nodup) :
    ((entries idx).map Prod.fst).Nodup := by
  simp only [entries,List.map_flatMap,List.zipIdx_map_fst]
  apply List.nodup_flatMap.mpr
  refine ⟨fun i _ => ?_,(List.nodup_finRange _).imp ?_⟩
  · rw [idx.order]
    exact unique.filter _
  · intro i j apart t one two
    change t∈idx.bank.get i at one
    change t∈idx.bank.get j at two
    rw [idx.order] at one two
    have a := of_decide_eq_true (List.mem_filter.mp one).2
    have b := of_decide_eq_true (List.mem_filter.mp two).2
    exact apart (Option.some.inj (a.symm.trans b))

private theorem selected_count (x : T) (xs : List (T×Nat)) (unique : (xs.map Prod.fst).Nodup) :
    (xs.filter (fun s => decide (s.1=x))).length≤1 := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have first := List.nodup_cons.mp unique
    by_cases hit : a.1=x
    · have empty : xs.filter (fun s => decide (s.1=x))=[] := by
        apply List.filter_eq_nil_iff.mpr
        intro t mem
        by_cases same : t.1=x
        · exact (first.1 (List.mem_map.mpr ⟨t,mem,same.trans hit.symm⟩)).elim
        · simp [same]
      simp [hit,empty]
    · simpa [List.filter_cons,hit] using ih first.2

theorem width (idx : Index rows owner) (j : Fin b) (unique : rows.tickets.Nodup) (t : T) :
    (positions (owner:=owner) addr (build addr idx) j t).length≤1 := by
  classical
  by_cases belongs : owner t=some j
  · let key := fun s : T×Nat => some (addr.slot s.1)
    simp only [positions,belongs,↓reduceIte,build,List.length_map]
    rw [BusinessIndex.bucketed_at key (entries idx) (addr.slot t)]
    have same (s : T×Nat) : decide (key s=some (addr.slot t))=decide (s.1=t) := by
      simp only [key,Option.some.injEq,addr.slot_injective.eq_iff]
    simp only [same]
    exact selected_count t (entries idx) (numbered_nodup idx unique)
  · simp only [positions,belongs,↓reduceIte,List.length_nil];omega

theorem narrow (idx : Index rows owner) (dir : Directory addr idx) (unique : rows.tickets.Nodup)
    (body : Option (Fin b)) (t : T) : ((dir.menu body).positions t).length≤1 := by
  cases body with
  | none => exact Nat.zero_le _
  | some j =>
    change (positions (owner:=owner) addr dir.tab j t).length≤1
    rw [dir.built]
    exact width addr idx j unique t

open NativeCopiedRows (Copy Placement)
theorem physical (data : NativeRoles.Table N B) (layout : Placement N c) :
    (NativeCopiedRows.roster data layout).Nodup := by
  apply List.Nodup.filter
  apply List.nodup_flatMap.mpr
  refine ⟨fun x _ => ?_,(NativeSoftBodyRosterUnique.roles data).imp ?_⟩
  · exact (List.nodup_finRange c).map (fun _ _ h => congrArg Copy.slot h)
  · intro x y ne a fromX fromY
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp fromX
    obtain ⟨j,_,eq⟩ := List.mem_map.mp fromY
    exact ne (congrArg Copy.role eq.symm)

end Source

end UndirectedSSSP.NativeSoftBodyFastRows
