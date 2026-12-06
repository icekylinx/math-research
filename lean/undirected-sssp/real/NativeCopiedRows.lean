import NativeRoles
import BusinessIndex

/-! Physical registration on finite clock copies. Original edge IDs and
physical sites survive every copy. The raw, direct and terminal stores
use the whole copy address, including its retained old-base slot. -/

noncomputable section

namespace UndirectedSSSP.NativeCopiedRows

open scoped NNReal
open NativeRoles (Address Edges Operation Table Wake)
open PhysicalBusiness (Batch Donor GraphRows Row)
open OriginalOutput (Incident)

variable {n m b c : Nat}

structure Copy (n c : Nat) where
  role : Address n
  slot : Fin c
  deriving DecidableEq

def Copy.site (a : Copy n c) : Fin n := a.role.site

def Copy.index (a : Copy n c) : Fin (8*n*c) :=
  ⟨a.role.index.val*c+a.slot.val, by
    have prev := Nat.mul_le_mul_right c (show a.role.index.val+1≤8*n from a.role.index.isLt)
    rw [Nat.add_mul,Nat.one_mul] at prev
    exact (Nat.add_lt_add_left a.slot.isLt _).trans_le prev⟩

theorem Copy.index_injective : Function.Injective (@Copy.index n c) := by
  rintro ⟨a,i⟩ ⟨b,j⟩ same
  have e : a.index.val*c+i.val=b.index.val*c+j.val := congrArg Fin.val same
  have role : a=b := by
    apply NativeRoles.Address.index_injective
    apply Fin.ext
    rcases lt_trichotomy a.index.val b.index.val with below | equal | above
    · have step := Nat.mul_le_mul_right c (show a.index.val+1≤b.index.val from below)
      rw [Nat.add_mul,Nat.one_mul] at step
      omega
    · exact equal
    · have step := Nat.mul_le_mul_right c (show b.index.val+1≤a.index.val from above)
      rw [Nat.add_mul,Nat.one_mul] at step
      omega
  subst b
  have slot : i=j := Fin.ext (by omega)
  subst j
  rfl

def Copy.decode (fallback : Copy n c) (i : Nat) : Copy n c :=
  ⟨Address.decode fallback.site (i/c),⟨i%c,Nat.mod_lt _ (Nat.zero_lt_of_lt fallback.slot.isLt)⟩⟩

theorem Copy.logical_index (a : Copy n c) : a.index.val/c=a.role.index.val := by
  change (a.role.index.val*c+a.slot.val)/c=a.role.index.val
  rw [Nat.add_comm,Nat.add_mul_div_right _ _ (Nat.zero_lt_of_lt a.slot.isLt),
    Nat.div_eq_of_lt a.slot.isLt,Nat.zero_add]

@[simp] theorem Copy.decode_index (fallback a : Copy n c) : Copy.decode fallback a.index = a := by
  have div := a.logical_index
  have rem : (a.role.index.val*c+a.slot.val)%c=a.slot.val := by
    rw [Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt a.slot.isLt]
  cases a with
  | mk address slot =>
    unfold Copy.decode
    simp only [Copy.index] at div rem ⊢
    rw [div,Address.decode_index,show (⟨_,_⟩ : Fin c)=slot from Fin.ext rem]

structure Placement (n c : Nat) where
  live : Copy n c → Bool
  root : Copy n c → Nat
  container : Copy n c → Nat

def fire (cache : Table n b) (layout : Placement n c) (a : Copy n c) : ProxyCalendar.Fire :=
  ⟨0,a.index.val,layout.root a,((cache.get a.site).body.map Fin.val).getD 0,
    layout.container a,a.role.role.kind,0⟩

structure Registered (edges : Edges n m) (c : Nat) where
  ordinal : Nat
  op : Operation edges
  fromSlot : Fin c
  toSlot : Fin c
  launchSlot : Fin c

def Registered.tail {edges : Edges n m} (row : Registered edges c) : Copy n c :=
  ⟨row.op.tail,row.fromSlot⟩

def Registered.head {edges : Edges n m} (row : Registered edges c) : Copy n c :=
  ⟨row.op.head,row.toSlot⟩

def Registered.item {edges : Edges n m} (row : Registered edges c) : Nat :=
  ((row.ordinal*c+row.fromSlot.val)*c+row.toSlot.val)*c+row.launchSlot.val

def Registered.business {edges : Edges n m} (cache : Table n b) (layout : Placement n c)
    (row : Registered edges c) : Row (OriginalRows.graph edges) Copy.site row.tail :=
  match row.op.effect with
  | .write kind => .physical row.head row.op.id (edges.get row.op.id).weight row.op.original kind
  | .scalar _ => .scalar row.head row.op.id (edges.get row.op.id).weight row.op.original
      (fire cache layout row.head) (NativeRoles.phase cache row.op.head)

def Registered.batch {edges : Edges n m} (cache : Table n b) (layout : Placement n c)
    (row : Registered edges c) : Option (Batch (OriginalRows.graph edges) (@Copy.site n c)) :=
  let launch (donor : Donor) := some ⟨row.tail,donor,[row.business cache layout]⟩
  match row.op.dispatch with
  | .passive => none
  | .direct addr =>
    let source : Copy n c := ⟨addr,row.fromSlot⟩
    if layout.live source then launch (.direct source.index.val) else none
  | .terminal addr =>
    let source : Copy n c := ⟨addr,row.launchSlot⟩
    if layout.live source then launch (.terminal source.index.val) else none
  | .ready =>
    let source : Copy n c := ⟨⟨row.tail.site,.sentinel⟩,row.launchSlot⟩
    let stamp := fire cache layout source
    if layout.live source then launch (.ready row.item stamp.root stamp.body stamp.container) else none

def Registered.launchFits {edges : Edges n m} (row : Registered edges c) : Bool :=
  match row.op.dispatch with
  | .passive | .direct _ => decide (row.launchSlot=row.fromSlot)
  | .terminal _ | .ready => true

def allowed {edges : Edges n m} (layout : Placement n c)
    (permits : Registered edges c → Bool) (row : Registered edges c) :=
  layout.live row.tail && layout.live row.head && row.launchFits && permits row

def candidates {edges : Edges n m} (ops : List (Operation edges)) (c : Nat) : List (Registered edges c) :=
  ops.zipIdx.flatMap fun pair =>
    (List.finRange c).flatMap fun x =>
      (List.finRange c).flatMap fun y =>
        (List.finRange c).map fun launch => ⟨pair.2,pair.1,x,y,launch⟩

/-- Direct and passive rows use their donor slot as their only launch.
Ready and terminal rows retain all independent launch slots. -/
def launchSlots (dispatch : NativeRoles.Dispatch n) (fromSlot : Fin c) : List (Fin c) :=
  match dispatch with
  | .direct _ | .passive => [fromSlot]
  | .ready | .terminal _ => List.finRange c

private theorem launchSlots_exact {edges : Edges n m} (op : Operation edges) (ordinal : Nat) (x y : Fin c) :
    launchSlots op.dispatch x = (List.finRange c).filter
      (fun k => (Registered.mk ordinal op x y k).launchFits) := by
  cases dispatch : op.dispatch <;>
    simp [launchSlots,Registered.launchFits,dispatch,List.filter_eq]

def liveSlots (layout : Placement n c) (a : Address n) : List (Fin c) :=
  (List.finRange c).filter fun i => layout.live ⟨a,i⟩

/-- Expand only occupied endpoints and valid launch slots, in their original
order. The numbered rows in this list receive one permission test each. -/
def physicalCandidates {edges : Edges n m} (layout : Placement n c) (op : Operation edges)
    (ordinal : Nat) : List (Registered edges c) :=
  let sources := liveSlots layout op.tail
  let targets := liveSlots layout op.head
  sources.flatMap fun x => targets.flatMap fun y =>
    (launchSlots op.dispatch x).map fun k => ⟨ordinal,op,x,y,k⟩

def register {edges : Edges n m} (ops : List (Operation edges)) (layout : Placement n c)
    (permits : Registered edges c → Bool) : List (Registered edges c) :=
  ops.zipIdx.flatMap fun pair => (physicalCandidates layout pair.1 pair.2).filter permits

private theorem flatMap_filtered (xs : List α) (p : α → Bool) (f : α → List β) :
    (xs.filter p).flatMap f = xs.flatMap (fun x => if p x then f x else []) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases h : p x <;> simp [h,ih]

/-- Exact list equality preserves original operation numbers, copy addresses,
dispatch order and duplicates, for every permission predicate. -/
theorem register_eq_filter {edges : Edges n m} (ops : List (Operation edges)) (layout : Placement n c)
    (permits : Registered edges c → Bool) :
    register ops layout permits = (candidates ops c).filter (allowed layout permits) := by
  unfold register candidates physicalCandidates liveSlots
  simp only [List.filter_flatMap,flatMap_filtered]
  apply List.flatMap_congr
  intro pair _
  apply List.flatMap_congr
  intro x _
  cases hx : layout.live ⟨pair.1.tail,x⟩ with
  | false =>
    simp [hx,allowed,Registered.tail,Registered.head,List.filter_map,Function.comp_def]
  | true =>
    simp only [ite_true,List.filter_flatMap]
    apply List.flatMap_congr
    intro y _
    cases hy : layout.live ⟨pair.1.head,y⟩ with
    | false =>
      simp [hx,hy,allowed,Registered.tail,Registered.head,List.filter_map,Function.comp_def]
    | true =>
      simp only [hy,ite_true,launchSlots_exact pair.1 pair.2 x y,List.filter_map,
        List.filter_filter,Function.comp_def,allowed,Registered.tail,Registered.head,hx,Bool.true_and]
      simp [Bool.and_comm]

theorem candidates_exact {edges : Edges n m} (ops : List (Operation edges)) (row : Registered edges c) :
    row ∈ candidates ops c ↔ (row.op,row.ordinal) ∈ ops.zipIdx := by
  constructor
  · intro h
    obtain ⟨pair,occurs,slotRows⟩ := List.mem_flatMap.mp h
    obtain ⟨fromSlot,_,targetRows⟩ := List.mem_flatMap.mp slotRows
    obtain ⟨toSlot,_,launchRows⟩ := List.mem_flatMap.mp targetRows
    obtain ⟨launchSlot,_,rfl⟩ := List.mem_map.mp launchRows
    exact occurs
  · intro h
    exact List.mem_flatMap.mpr ⟨_,h,List.mem_flatMap.mpr ⟨row.fromSlot,List.mem_finRange _,
      List.mem_flatMap.mpr ⟨row.toSlot,List.mem_finRange _,
        List.mem_map.mpr ⟨row.launchSlot,List.mem_finRange _,by cases row; rfl⟩⟩⟩⟩

theorem register_exact {edges : Edges n m} (ops : List (Operation edges))
    (layout : Placement n c) (permits : Registered edges c → Bool) (row : Registered edges c) :
    row ∈ register ops layout permits ↔ (row.op,row.ordinal) ∈ ops.zipIdx ∧
      layout.live row.tail=true ∧ layout.live row.head=true ∧ row.launchFits=true ∧ permits row=true := by
  simp only [register_eq_filter,List.mem_filter,candidates_exact,allowed,Bool.and_eq_true,and_assoc]

private theorem flatLength {α β : Type*} (xs : List α) (f : α → List β) (k : Nat)
    (sizes : ∀ x∈xs, (f x).length=k) : (xs.flatMap f).length=xs.length*k := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
    simp only [List.flatMap_cons,List.length_append,sizes x List.mem_cons_self,
      List.length_cons,Nat.succ_mul,ih (fun y h => sizes y (List.mem_cons_of_mem _ h))]
    omega

/-- The physical register pays one launch candidate for direct and passive
dispatch and all clock slots for ready and terminal dispatch. Empty endpoint
fibers eliminate the operation before permission tests. -/
theorem physicalCandidates_count {edges : Edges n m} (layout : Placement n c)
    (op : Operation edges) (ordinal : Nat) :
    (physicalCandidates layout op ordinal).length =
      (liveSlots layout op.tail).length * (liveSlots layout op.head).length *
        (match op.dispatch with | .direct _ | .passive => 1 | .terminal _ | .ready => c) := by
  let launches := match op.dispatch with | .direct _ | .passive => 1 | .terminal _ | .ready => c
  have choices (x : Fin c) : (launchSlots op.dispatch x).length = launches := by
    cases eq : op.dispatch <;> simp [launchSlots,launches,eq]
  unfold physicalCandidates
  rw [flatLength _ _ ((liveSlots layout op.head).length * launches),Nat.mul_assoc]
  intro x _
  apply flatLength
  intro y _
  simpa only [List.length_map] using choices x

/-- Size of the exhaustive three-slot enumeration used as the register specification. -/
theorem candidates_count {edges : Edges n m} (ops : List (Operation edges)) (c : Nat) :
    (candidates ops c).length = ops.length*c*c*c := by
  unfold candidates
  rw [flatLength ops.zipIdx _ (c*(c*c)),List.length_zipIdx,Nat.mul_assoc,Nat.mul_assoc]
  intro pair _
  rw [flatLength (List.finRange c) _ (c*c),List.length_finRange]
  intro x _
  rw [flatLength (List.finRange c) _ c,List.length_finRange]
  simp

theorem register_count {edges : Edges n m} (ops : List (Operation edges))
    (layout : Placement n c) (permits : Registered edges c → Bool) :
    (register ops layout permits).length ≤ ops.length*c*c*c := by
  rw [register_eq_filter]
  exact (List.length_filter_le ..).trans_eq (candidates_count ops c)

private theorem digits {x y : Nat} (a b : Fin c) (same : x*c+a.val=y*c+b.val) : x=y ∧ a=b := by
  have address_eq : x=y := by
    rcases lt_trichotomy x y with below | equal | above
    · have step := Nat.mul_le_mul_right c (show x+1≤y from below)
      rw [Nat.add_mul,Nat.one_mul] at step
      omega
    · exact equal
    · have step := Nat.mul_le_mul_right c (show y+1≤x from above)
      rw [Nat.add_mul,Nat.one_mul] at step
      omega
  subst y
  exact ⟨rfl,Fin.ext (by omega)⟩

theorem unique_item {edges : Edges n m} {ops : List (Operation edges)}
    {layout : Placement n c} {permits : Registered edges c → Bool} {x y : Registered edges c}
    (left : x ∈ register ops layout permits) (right : y ∈ register ops layout permits)
    (same : x.item=y.item) : x=y := by
  obtain ⟨first,launch⟩ := digits x.launchSlot y.launchSlot same
  obtain ⟨second,tgt⟩ := digits x.toSlot y.toSlot first
  obtain ⟨ord,src⟩ := digits x.fromSlot y.fromSlot second
  have xin := List.mk_mem_zipIdx_iff_getElem?.mp ((register_exact ops layout permits x).mp left).1
  have yin := List.mk_mem_zipIdx_iff_getElem?.mp ((register_exact ops layout permits y).mp right).1
  have op : x.op=y.op := Option.some.inj (xin.symm.trans (ord.symm ▸ yin))
  cases x
  cases y
  simp_all

def roster (cache : Table n b) (layout : Placement n c) : List (Copy n c) :=
  ((NativeRoles.tickets cache).flatMap fun role => (List.finRange c).map (Copy.mk role)).filter layout.live

def rawTable {edges : Edges n m} (records : List (Registered edges c)) :
    Vector (List (Registered edges c)) (8*n*c) :=
  BusinessIndex.bucketed (fun row => if row.op.passive then some row.tail.index else none) records

def raw {edges : Edges n m} (records : List (Registered edges c)) (x : Copy n c) : List (Copy n c × ℝ≥0) :=
  ((rawTable records).get x.index).map fun row => (row.head,(edges.get row.op.id).weight)

theorem raw_exact {edges : Edges n m} (records : List (Registered edges c))
    (x y : Copy n c) (w : ℝ≥0) : (y,w) ∈ raw records x ↔
      ∃ row ∈ records, row.op.passive=true ∧ row.tail=x ∧ row.head=y ∧ (edges.get row.op.id).weight=w := by
  unfold raw rawTable
  rw [BusinessIndex.bucketed_at]
  constructor
  · rintro h
    obtain ⟨row,find,equal⟩ := List.mem_map.mp h
    obtain ⟨mem,atTail⟩ := List.mem_filter.mp find
    have proof := of_decide_eq_true atTail
    by_cases pass : row.op.passive=true
    · have loc : row.tail.index=x.index := by simpa only [ite_eq_left pass,Option.some.injEq] using proof
      exact ⟨row,mem,pass,Copy.index_injective loc,(Prod.mk.inj equal).1,(Prod.mk.inj equal).2⟩
    · simp [pass] at proof
  · rintro ⟨row,mem,pass,equal,head,price⟩
    exact List.mem_map.mpr ⟨row,List.mem_filter.mpr ⟨mem,by simp [pass,equal]⟩,Prod.ext head price⟩

theorem raw_actual {edges : Edges n m} (records : List (Registered edges c))
    (x y : Copy n c) (w : ℝ≥0) (h : (y,w) ∈ raw records x) :
    ∃ i, Incident (OriginalRows.graph edges) i x.site w y.site := by
  obtain ⟨row,_,_,rfl,rfl,rfl⟩ := (raw_exact records x y w).mp h
  exact ⟨row.op.id,row.op.original⟩

private def wakeBatch {edges : Edges n m} (cache : Table n b) (layout : Placement n c)
    (wake : Wake n) (i j : Fin c) : Option (Batch (OriginalRows.graph edges) (@Copy.site n c)) :=
  let source : Copy n c := ⟨⟨wake.host,.hard⟩,i⟩
  let goal : Copy n c := ⟨⟨wake.guest,.late⟩,j⟩
  if layout.live source && layout.live goal then
    some ⟨source,.direct source.index.val,[.hostWake (fire cache layout goal) wake.beta]⟩
  else none

def compiled {edges : Edges n m} (cache : Table n b) (factor : ℝ≥0) (layout : Placement n c)
    (permits : Registered edges c → Bool) : GraphRows (OriginalRows.graph edges) (@Copy.site n c) :=
  let rows := register (NativeRoles.operations edges cache factor) layout permits
  let table : Vector (List (Registered edges c)) (8*n*c) := rawTable rows
  let readRaw : Copy n c → List (Copy n c × ℝ≥0) := fun x => (table.get x.index).map
    (fun row : Registered edges c => (Registered.head row,(edges.get row.op.id).weight))
  let wakes := (NativeRoles.wakes cache).flatMap fun w => (List.finRange c).flatMap fun i =>
    (List.finRange c).filterMap (wakeBatch (edges := edges) cache layout w i)
  { tickets := roster cache layout
    internal := readRaw
    actual := fun x y w h => raw_actual rows x y w h
    batches := rows.filterMap (Registered.batch cache layout) ++ wakes }

/-- A live host copy posts its scalar to the specified live late copy.
The two copy indices refer to different physical endpoints. -/
theorem compiled_wake {edges : Edges n m} (cache : Table n b) (factor : ℝ≥0) (layout : Placement n c)
    (permits : Registered edges c → Bool) {w : Wake n} (present : w ∈ NativeRoles.wakes cache)
    (i j : Fin c) (source : layout.live ⟨⟨w.host,.hard⟩,i⟩ = true)
    (target : layout.live ⟨⟨w.guest,.late⟩,j⟩ = true) :
    let x : Copy n c := ⟨⟨w.host,.hard⟩,i⟩
    let y : Copy n c := ⟨⟨w.guest,.late⟩,j⟩
    ⟨x,.direct x.index.val,[.hostWake (fire cache layout y) w.beta]⟩ ∈
      (compiled (edges := edges) cache factor layout permits).batches := by
  apply List.mem_append_right
  exact List.mem_flatMap.mpr ⟨w,present,List.mem_flatMap.mpr ⟨i,List.mem_finRange i,
    List.mem_filterMap.mpr ⟨j,List.mem_finRange j,by simp [wakeBatch,source,target]⟩⟩⟩

theorem compiled_local {edges : Edges n m} (cache : Table n b) (factor : ℝ≥0) (layout : Placement n c)
    (permits : Registered edges c → Bool) (x y : Copy n c) (w : ℝ≥0)
    (h : (y,w) ∈ (compiled cache factor layout permits).internal x) :
    ∃ j, (cache.get x.site).body=some j ∧ (cache.get y.site).body=some j := by
  obtain ⟨row,mem,pass,rfl,rfl,_⟩ := (raw_exact (register (NativeRoles.operations edges cache factor) layout permits)
    x y w).mp h
  have inOriginal := List.fst_mem_of_mem_zipIdx ((register_exact _ _ _ _).mp mem).1
  exact NativeRoles.passive_body cache factor inOriginal pass

theorem compiled_emit {edges : Edges n m} (cache : Table n b) (factor : ℝ≥0) (layout : Placement n c)
    (permits : Registered edges c → Bool) {row : Registered edges c}
    (registered : row ∈ register (NativeRoles.operations edges cache factor) layout permits)
    {batch} (read : row.batch cache layout=some batch) : batch ∈ (compiled cache factor layout permits).batches :=
  List.mem_append_left _ (List.mem_filterMap.mpr ⟨row,registered,read⟩)

def adjust (cache : Table n b) (bottom : Copy n c → ℝ) (a : Copy n c) (z : ℝ≥0) : ℝ :=
  NativeRoles.adjusted cache (fun _ => bottom a) a.role z

theorem adjust_order (cache : Table n b) (bottom : Copy n c → ℝ) (a : Copy n c) :
    Monotone (adjust cache bottom a) := NativeRoles.adjusted_mono _ _ _

def ports (cache : Table n b) (layout : Placement n c) (fallback : Copy n c) (root : Nat)
    (bottom : Copy n c → ℝ) : ClosedPhysicalRoot.Ports (Copy n c) (Copy n c) :=
  ⟨root,layout.root,id,fun f => Copy.decode fallback f.address,fire cache layout,adjust cache bottom⟩

private theorem batch_shape {edges : Edges n m} (cache : Table n b) (layout : Placement n c)
    (row : Registered edges c) {batch} (built : row.batch cache layout=some batch) :
    ∃ donor, batch=⟨row.tail,donor,[row.business cache layout]⟩ := by
  unfold Registered.batch at built
  cases kind : row.op.dispatch <;> simp only [kind] at built
  · contradiction
  all_goals split at built <;> first | exact ⟨_,(Option.some.inj built).symm⟩ | contradiction

theorem targets_actual {edges : Edges n m} (cache : Table n b) (factor : ℝ≥0)
    (layout : Placement n c) (permits : Registered edges c → Bool) :
    ∀ batch ∈ (compiled cache factor layout permits).batches, ∀ r ∈ batch.rows, ∀ y,
      NativePrices.destination r=some y → ∃ a, y=fire cache layout a := by
  intro batch inside r member y target
  rcases List.mem_append.mp inside with command | wake
  · obtain ⟨row,_,built⟩ := List.mem_filterMap.mp command
    obtain ⟨_,rfl⟩ := batch_shape cache layout row built
    obtain rfl := List.mem_singleton.mp member
    dsimp only at target
    unfold Registered.business at target
    split at target
    · contradiction
    · exact ⟨row.head,(Option.some.inj target).symm⟩
  · obtain ⟨w,_,copies⟩ := List.mem_flatMap.mp wake
    obtain ⟨i,_,rows⟩ := List.mem_flatMap.mp copies
    obtain ⟨j,_,built⟩ := List.mem_filterMap.mp rows
    unfold wakeBatch at built
    dsimp only at built
    split at built
    · cases Option.some.inj built
      obtain rfl := List.mem_singleton.mp member
      exact ⟨⟨⟨w.guest,.late⟩,j⟩,(Option.some.inj target).symm⟩
    · contradiction

theorem registered_targets {edges : Edges n m} (cache : Table n b) (factor : ℝ≥0)
    (layout : Placement n c) (permits : Registered edges c → Bool) (fallback : Copy n c) (root : Nat)
    (bottom : Copy n c → ℝ) :
    NativePrices.Registered (ports cache layout fallback root bottom) (compiled cache factor layout permits) := by
  intro batch inside r member y target _
  obtain ⟨a,rfl⟩ := targets_actual cache factor layout permits batch inside r member y target
  change (fire cache layout (Copy.decode fallback a.index)).address=(fire cache layout a).address
  rw [Copy.decode_index]

section PriceModel

variable {k : Nat} {s : Fin n} {es : OriginalMarks.Original n m}
  {p : OriginalMarks.Prepared es s k}

private def liftModel (model : RoleBaselines.Model (Fin n)) (copies : Nat) : RoleBaselines.Model (Fin n) :=
  ⟨fun i => model.vertex (i/copies),fun i => model.host (i/copies),fun i => model.kind (i/copies),
    fun i => model.radius (i/copies),fun i => model.beta (i/copies),fun i => model.envelope (i/copies),
    model.distance,fun i => model.betaNonnegative (i/copies),fun i => model.hostArm (i/copies)⟩

def baselines (g : HardeningPipeline.Geometry es p) (dist : Fin n → ℝ≥0)
    (metric : ∀ v, OriginalOutput.IsDistance (OriginalRows.graph (HardeningPipeline.edges es)) s v (dist v))
    (copies : Nat) : RoleBaselines.Model (Fin n) := liftModel (NativeRoles.baselines g dist metric) copies

theorem baseline_eq (g : HardeningPipeline.Geometry es p) (dist : Fin n → ℝ≥0)
    (metric : ∀ v, OriginalOutput.IsDistance (OriginalRows.graph (HardeningPipeline.edges es)) s v (dist v))
    (a : Copy n c) : (baselines g dist metric c).baseline a.index=(NativeRoles.baselines g dist metric).baseline a.role.index := by
  simp only [baselines,liftModel,RoleBaselines.Model.baseline,a.logical_index]

theorem typed (g : HardeningPipeline.Geometry es p) (factor : ℝ≥0) (layout : Placement n c)
    (permits : Registered (HardeningPipeline.edges es) c → Bool) (dist : Fin n → ℝ≥0)
    (metric : ∀ v, OriginalOutput.IsDistance (OriginalRows.graph (HardeningPipeline.edges es)) s v (dist v)) :
    ∀ batch ∈ (compiled (NativeRoles.table g) factor layout permits).batches, ∀ row ∈ batch.rows,
      (baselines g dist metric c).Typed row := by
  let cache := NativeRoles.table g
  let old : NativeRoles.Placement n := ⟨fun _ => 0,fun _ => 0⟩
  intro batch inside r member
  rcases List.mem_append.mp inside with command | wake
  · obtain ⟨row,_,built⟩ := List.mem_filterMap.mp command
    obtain ⟨_,rfl⟩ := batch_shape cache layout row built
    obtain rfl := List.mem_singleton.mp member
    have known := NativeRoles.Operation.typed g old dist metric row.op
    unfold Registered.business
    unfold NativeRoles.Operation.row at known
    cases effect : row.op.effect
    · trivial
    · simp only [effect] at known
      simp only [RoleBaselines.Model.Typed,baselines,liftModel,RoleBaselines.Model.phase,fire,NativeRoles.fire,
        row.head.logical_index] at known ⊢
      exact known
  · obtain ⟨w,live,copies⟩ := List.mem_flatMap.mp wake
    obtain ⟨i,_,rows⟩ := List.mem_flatMap.mp copies
    obtain ⟨j,_,built⟩ := List.mem_filterMap.mp rows
    unfold wakeBatch at built
    dsimp only at built
    split at built
    · cases Option.some.inj built
      obtain rfl := List.mem_singleton.mp member
      obtain ⟨v,_,found⟩ := List.mem_filterMap.mp live
      unfold NativeRoles.wakes at live
      dsimp only at found
      split at found
      · contradiction
      · cases Option.some.inj found
        let a : Copy n c := ⟨⟨v,.late⟩,j⟩
        have indexEq := a.logical_index
        change (NativeRoles.baselines g dist metric).kind (a.index.val/c)=.late ∧
          ProxyCalendar.Kind.late=ProxyCalendar.Kind.late ∧
          _= (NativeRoles.baselines g dist metric).host (a.index.val/c) ∧
          _= (NativeRoles.baselines g dist metric).beta (a.index.val/c)
        simp [indexEq,a,NativeRoles.baselines,NativeRoles.Role.kind,Copy.site]
    · contradiction

end PriceModel

end UndirectedSSSP.NativeCopiedRows
