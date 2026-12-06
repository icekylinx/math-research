import NativeRegularCommon
import NativeMemoryOrder

/-! Double the old copy index by a native/next memory lane. Each enabled
lane reads one entry of the actual geometry's band table. A frozen
early role, the final late callback and a hard station use a single real
lane. Passive tickets and active sentinels retain their selected memory. -/

noncomputable section
namespace UndirectedSSSP.NativeMemoryCopies
open scoped NNReal
open NativeRoles (Address Role Edges)
open NativeCopiedRows (Copy Registered Placement)
open NativeOldRegistration (Fibers)
open NativeCappedForest (ClockTree)
open NativeBodyMemory (choices native fromGeometry)
open MemoryBands (Band)

variable {n m c b : Nat} {trees : Nat → ClockTree} {es : Edges n m}

def pack (i : Fin c) (j : Fin 2) : Fin (2*c) := ⟨2*i.val+j.val,by omega⟩
def old (i : Fin (2*c)) : Fin c := ⟨i.val/2,by omega⟩
def lane (i : Fin (2*c)) : Fin 2 := ⟨i.val%2,Nat.mod_lt _ (by decide)⟩

@[simp] theorem old_pack (i : Fin c) (j : Fin 2) : old (pack i j)=i := Fin.ext (by change (2*i.val+j.val)/2=i.val; omega)
@[simp] theorem lane_pack (i : Fin c) (j : Fin 2) : lane (pack i j)=j := Fin.ext (by change (2*i.val+j.val)%2=j.val; omega)
@[simp] theorem pack_parts (i : Fin (2*c)) : pack (old i) (lane i)=i := Fin.ext (by change 2*(i.val/2)+i.val%2=i.val; omega)

def lift (a : Copy n c) (j : Fin 2) : Copy n (2*c) := ⟨a.role,pack a.slot j⟩
def drop (a : Copy n (2*c)) : Copy n c := ⟨a.role,old a.slot⟩

@[simp] theorem drop_lift (a : Copy n c) (j : Fin 2) : drop (lift a j)=a := by cases a; simp [lift,drop]

def fibers (F : Fibers n c trees) : Fibers n (2*c) trees where
  last := fun a => pack (F.last a) 1
  location := fun a i => F.location a (old i)
  ordered := fun a _ _ h => F.ordered a _ _ (Nat.div_le_div_right h)

def tracks : Role → Bool
  | .hard | .early | .late => false
  | _ => true

def visible (table : NativeBodyMemory.Table n ℝ) (a : Copy n (2*c)) : Bool :=
  decide ((lane a.slot).val < (choices table a.site).length) && (tracks a.role.role || decide (lane a.slot=0))

def read (table : NativeBodyMemory.Table n ℝ) (a : Copy n (2*c)) : Option (Option (Band ℝ)) :=
  (choices table a.site)[(lane a.slot).val]?

def bottom (table : NativeBodyMemory.Table n ℝ) (a : Copy n (2*c)) : ℝ :=
  ((read table a).join.map Band.bottom).getD 0

def placement (table : NativeBodyMemory.Table n ℝ) (base : Placement n c) (scope : Copy n (2*c) → Nat) :
    Placement n (2*c) where
  live a := base.live (drop a) && visible table a
  root a := base.root (drop a)
  container := scope

theorem live_iff (table : NativeBodyMemory.Table n ℝ) (base : Placement n c) (scope : Copy n (2*c) → Nat)
    (a : Copy n c) (j : Fin 2) :
    (placement table base scope).live (lift a j)=true ↔ base.live a=true ∧ j.val<(choices table a.site).length ∧
      (tracks a.role.role=true ∨ j=0) := by
  simp [placement,visible,lift,drop,Copy.site]

theorem read_at (table : NativeBodyMemory.Table n ℝ) (a : Copy n c) (j : Fin 2) :
    read table (lift a j)=(choices table a.site)[j.val]? := by simp [read,lift,Copy.site]

variable {N M K : Nat} {source : Fin N} {input : OriginalMarks.Original N M}
  {prepared : OriginalMarks.Prepared input source K} (g : HardeningPipeline.Geometry input prepared)

private theorem native_head (x : Fin N) : (choices (fromGeometry g) x)[0]? = some (native (fromGeometry g) x) := by
  cases body : g.owner.get x with
  | none => simp [native,choices,NativeBodyMemory.geometry_absent g x body]
  | some j =>
    obtain ⟨cell,atSite,_,_,generated⟩ := NativeBodyMemory.geometry_owned g x body
    obtain ⟨entry,_,eq⟩ := List.mem_map.mp generated
    cases eq
    simp [choices,native,atSite,MemoryBands.choices]

/-- Every real old coordinate has a native lane. Its numeric memory is
the actual native band, including the hard site's unbanded cell. -/
theorem native_live (base : Placement N c) (scope : Copy N (2*c) → Nat) (a : Copy N c) (on : base.live a=true) :
    (placement (fromGeometry g) base scope).live (lift a 0)=true ∧
      read (fromGeometry g) (lift a 0)=some (native (fromGeometry g) a.site) := by
  have count := (NativeBodyMemory.choices_count g a.site).1
  exact ⟨(live_iff ..).mpr ⟨on,count,.inr rfl⟩,(read_at ..).trans (native_head g _)⟩

/-- The search used only in this proof returns one of the two allocated
integer lanes. Generating the physical program needs no real-value
equality test to decode a memory. -/
theorem represented (base : Placement N c) (scope : Copy N (2*c) → Nat) (a : Copy N c) (on : base.live a=true)
    (band : Option (Band ℝ)) (available : band∈choices (fromGeometry g) a.site) :
    ∃ j : Fin 2, (placement (fromGeometry g) base scope).live (lift a j)=true ∧
      (tracks a.role.role=true → read (fromGeometry g) (lift a j)=some band) ∧
      (tracks a.role.role=false → j=0) := by
  cases yes : tracks a.role.role with
  | false => exact ⟨0,(native_live g base scope a on).1,fun impossible => (Bool.false_ne_true impossible).elim,fun _ => rfl⟩
  | true =>
    obtain ⟨i,inside,atBand⟩ := List.mem_iff_getElem.mp available
    let j : Fin 2 := ⟨i,inside.trans_le (NativeBodyMemory.choices_count g a.site).2⟩
    refine ⟨j,(live_iff ..).mpr ⟨on,inside,.inl yes⟩,fun _ => ?_,fun impossible => (Bool.noConfusion impossible)⟩
    exact (read_at ..).trans (List.getElem?_eq_some_iff.mpr ⟨inside,atBand⟩)

def row (original : Registered es c) (i j launch : Fin 2) : Registered es (2*c) :=
  ⟨original.ordinal,original.op,pack original.fromSlot i,pack original.toSlot j,pack original.launchSlot launch⟩

theorem same_fee (F : Fibers n c trees) (ε : ℝ) (factor : ℝ≥0) (data : NativeRoles.Table n b)
    (r : Registered es c) (i j k : Fin 2) :
    NativeOldRegistration.permits (fibers F) ε factor data (row r i j k)=NativeOldRegistration.permits F ε factor data r := by
  simp [NativeOldRegistration.permits,fibers,row]

private def launch (dispatch : NativeRoles.Dispatch n) (donor chosen : Fin 2) : Fin 2 :=
  match dispatch with
  | .direct _ | .passive => donor
  | .ready | .terminal _ => chosen

private theorem launch_fits (r : Registered es c) (ok : r.launchFits=true) (i j k : Fin 2) :
    (row r i j (launch r.op.dispatch i k)).launchFits=true := by
  cases how : r.op.dispatch <;> simp [Registered.launchFits,how,row,launch] at ok ⊢ <;> exact decide_eq_true (congrArg (fun x => pack x i) ok)

/-- Every generated forward and reverse memory transition of a registered
original row has an actual registered dense row. Terminal/ready launch
may use an independently chosen memory lane. -/
theorem compiled (F : Fibers N c trees) (base : Placement N c) (scope : Copy N (2*c) → Nat)
    (ε : ℝ) (factor : ℝ≥0) (r : Registered (HardeningPipeline.edges input) c)
    (registered : r∈NativeCopiedRows.register (NativeRoles.operations _ (NativeRoles.table g) factor) base
       (NativeOldRegistration.permits F ε factor (NativeRoles.table g)))
    (positive : ∀ v j, g.owner.get v=some j → 0<NativeBodyMemory.radius g v)
    (variant : NativeBodyMemory.Variant r.op)
    (generated : variant∈NativeBodyMemory.operationVariants g (fromGeometry g) r.op) (k : Fin 2) :
    ∃ i j : Fin 2, let physical := row r i j (launch r.op.dispatch i k)
      physical∈NativeCopiedRows.register (NativeRoles.operations _ (NativeRoles.table g) factor)
        (placement (fromGeometry g) base scope) (NativeOldRegistration.permits (fibers F) ε factor (NativeRoles.table g)) ∧
      (tracks r.op.tail.role=true → read (fromGeometry g) physical.tail=some variant.band.tail) ∧
      (tracks r.op.head.role=true → read (fromGeometry g) physical.head=some variant.band.head) ∧
      (tracks r.op.tail.role=false → i=0) ∧ (tracks r.op.head.role=false → j=0) := by
  obtain ⟨ordinal,tail,head,okay,accepted⟩ := (NativeCopiedRows.register_exact ..).mp registered
  obtain ⟨fromBand,toBand⟩ := NativeBodyMemory.operationVariants_available g positive r.op generated
  obtain ⟨i,tailLive,atTail,oneTail⟩ := represented g base scope r.tail tail _ fromBand
  obtain ⟨j,headLive,atHead,oneHead⟩ := represented g base scope r.head head _ toBand
  exact ⟨i,j,(NativeCopiedRows.register_exact ..).mpr
    ⟨ordinal,tailLive,headLive,launch_fits r okay i j k,(same_fee ..).trans accepted⟩,atTail,atHead,oneTail,oneHead⟩

end UndirectedSSSP.NativeMemoryCopies
