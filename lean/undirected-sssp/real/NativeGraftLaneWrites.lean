import NativeGraftPhysicalEmitter

/-! A retained original row can emit from any live direct or terminal
donor to a live copy of the specified old head. The emitted row's
permit still tests exactly the two selected old anchors. -/
noncomputable section
set_option maxHeartbeats 2100000
set_option quotPrecheck false
namespace UndirectedSSSP.NativeGraftLaneWrites
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (geometry)
open NativeGraftPassivePrices (delta epsilon positive)
open NativeRoles (Address)
open NativeCopiedRows (Copy Registered)
open NativeMemoryJobs (Handle capacity)
open NativeMemoryCopies (read old lane pack tracks)
open NativeOldRegistration (base)
open NativeFiberSelectedPaths (active path)
open NativeCopiedBoundary (label)
open NativeMemoryProgram (program)
open NativeCopiedAdmission (Seen)
open NativeCopiedReceipts (compiled Callback)
open NativeMemoryOperating (currentRow)
open NativeGraftLowClocks (Chosen actual)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s}
  (q : mask.Quotient) (limit : NativeGraftWords.ServiceForest)
local notation "N" => q.addresses.size
local notation "P" => NativeRadialCompiler.parameters N
local notation "G" => geometry q P
local notation "T" => NativeRoles.table G
local notation "M" => NativeBodyMemory.fromGeometry G
local notation "E" => HardeningPipeline.edges q.numerical
local notation "D" => NativeGraftWords.forest q limit delta positive
local notation "K" => capacity q D
local notation "F" => NativeMarkedFiberJobs.table (D).count (D).names (D).fallback
local notation "L" => program q P D delta epsilon 0
local notation "ops" => NativeRoles.operations E T (P).guard
local notation "kept" => NativeCopiedRows.register ops (L).placement (L).permits

open NativeGraftPhysicalEmitter (Reads)
open NativeBodyMemory (move sameBody longEdge native)
open NativeMemoryOperating (currentRow)

private theorem transfer {p : NativeGroupedSolve.Parameters} {f : NativeMemoryJobs.Forest N} {δ ε : ℝ}
    {slot : Fin (capacity q f)} {r v : currentRow q f} (op : v.op=r.op) (number : v.ordinal=r.ordinal)
    (from_ : old v.fromSlot=old r.fromSlot) (to_ : old v.toSlot=old r.toSlot)
    (stored : r∈NativeCopiedRows.register (NativeRoles.operations E (NativeRoles.table (geometry q p)) p.guard)
      (program q p f δ ε slot).placement (program q p f δ ε slot).permits)
    (tail : (program q p f δ ε slot).placement.live v.tail=true)
    (head : (program q p f δ ε slot).placement.live v.head=true) (fit : v.launchFits=true) :
    v∈NativeCopiedRows.register (NativeRoles.operations E (NativeRoles.table (geometry q p)) p.guard)
      (program q p f δ ε slot).placement (program q p f δ ε slot).permits := by
  obtain ⟨num,_,_,_,cost⟩ := (NativeCopiedRows.register_exact ..).mp stored
  apply (NativeCopiedRows.register_exact ..).mpr
  refine ⟨by rw [op,number];exact num,tail,head,fit,?_⟩
  let family := NativeMemoryJobs.firstFibers q p f δ
  change (NativeMemoryRegistration.raw q p f δ ε slot).permits v=true
  change (NativeMemoryRegistration.raw q p f δ ε slot).permits r=true at cost
  rw [NativeMemoryJobs.registered_price q p f δ ε (NativeMemoryRegistration.micro q) (NativeMemoryRegistration.micro_positive q) slot v]
  rw [NativeMemoryJobs.registered_price q p f δ ε (NativeMemoryRegistration.micro q) (NativeMemoryRegistration.micro_positive q) slot r] at cost
  change NativeOldRegistration.test (NativeDelays.operation δ p.guard (NativeRoles.table (geometry q p)) v.op).barrier
    (family.location (base v.op.tail) (old v.fromSlot)) (family.location (base v.op.head) (old v.toSlot))=true
  rw [op,from_,to_];exact cost

theorem placed {pick : Address N→Fin K} (chosen : Chosen q limit pick) (id : Nat) (op : NativeRoles.Operation E)
    (selected : active q P (.original id op)) (reach : Nonempty (path q P F delta (base op.tail)))
    (t a b : Handle q D) (donor : t.role=op.tail) (receiver : b.role=op.head)
    (from_ : old t.slot=pick (base op.tail)) (to_ : old b.slot=pick (base op.head))
    (liveT : (L).placement.live t=true) (liveB : (L).placement.live b=true)
    (fit : (⟨id,op,t.slot,b.slot,a.slot⟩ : currentRow q D).launchFits=true) :
    (⟨id,op,t.slot,b.slot,a.slot⟩ : currentRow q D)∈kept := by
  let n := native M op.tail.site
  let var : NativeBodyMemory.Variant op := ⟨⟨.passive,n,move M (sameBody (G).owner.get op.tail.site op.head.site) (longEdge G op) op.head.site n⟩⟩
  have valid := (NativeBodyMemory.operationVariants_exact G op var).mpr ⟨NativeBodyMemory.native_available G _,rfl⟩
  obtain ⟨i,k,l,stored,_⟩ := chosen.2.1 id op selected reach var valid 0
  let v : currentRow q D := ⟨id,op,t.slot,b.slot,a.slot⟩
  have tail : v.tail=t := by cases t with | mk ad slot => exact congrArg (fun name => Copy.mk name slot) donor.symm
  have head : v.head=b := by cases b with | mk ad slot => exact congrArg (fun name => Copy.mk name slot) receiver.symm
  let before : Registered E K := ⟨id,op,pick (base op.tail),pick (base op.head),pick (base op.tail)⟩
  exact transfer q (p:=P) (f:=D) (δ:=delta) (ε:=epsilon) (slot:=0) (v:=v) (r:=NativeMemoryCopies.row before i k l) rfl rfl
    (from_.trans (NativeMemoryCopies.old_pack ..).symm) (to_.trans (NativeMemoryCopies.old_pack ..).symm)
    stored (tail ▸ liveT) (head ▸ liveB) fit

theorem actual {pick : Address N→Fin K} (chosen : Chosen q limit pick) (id : Nat) (op : NativeRoles.Operation E)
    (selected : active q P (.original id op)) (reach : Nonempty (path q P F delta (base op.tail)))
    (t a b : Handle q D) (record : ProxyCalendar.Fire × PhysicalBusiness.Body (Handle q D)) (address : a.index.val=record.1.address)
    (donor : t.role=op.tail) (receiver : b.role=op.head) (from_ : old t.slot=pick (base op.tail)) (to_ : old b.slot=pick (base op.head))
    (liveT : (L).placement.live t=true) (liveA : (L).placement.live a=true) (liveB : (L).placement.live b=true)
    (z : ℝ≥0) (reads : Reads q limit op a record t z) :
    ∃r : currentRow q D,r∈kept ∧ r.op=op ∧ r.tail=t ∧ r.head=b ∧ Callback (L).placement r record z := by
  let v : currentRow q D := ⟨id,op,t.slot,b.slot,a.slot⟩
  have tail : v.tail=t := by cases t with | mk ad slot => exact congrArg (fun name => Copy.mk name slot) donor.symm
  have head : v.head=b := by cases b with | mk ad slot => exact congrArg (fun name => Copy.mk name slot) receiver.symm
  have fit : v.launchFits=true := by
    rcases reads with ⟨how,eq,_⟩|⟨how,_⟩
    · simp [v,Registered.launchFits,how,eq]
    · simp [v,Registered.launchFits,how]
  have keptV := placed q limit chosen id op selected reach t a b donor receiver from_ to_ liveT liveB fit
  refine ⟨v,keptV,rfl,tail,head,?_⟩
  rcases reads with ⟨how,eq,bank⟩|⟨how,bank⟩
  · have atSource : (⟨a.role,v.fromSlot⟩ : Handle q D)=a := by
      change (⟨a.role,t.slot⟩ : Handle q D)=a
      rw [eq]
    exact .direct a.role how (atSource ▸ liveA) ((congrArg (fun h : Handle q D => h.index.val) atSource).trans address) (tail ▸ bank)
  · exact .terminal a.role how liveA address (tail ▸ bank)

end UndirectedSSSP.NativeGraftLaneWrites
