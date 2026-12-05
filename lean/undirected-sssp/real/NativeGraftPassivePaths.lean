import NativeMemoryPassiveClosure
import NativeGraftGateReceipts
import NativeBodyPaths

/-! Lift every tight logical body prefix to actual passive rows using the
same old choice at every visit. Reading the remembered forward band uniquely
determines its doubled lane, including an exterior entry supplied by a writer. -/
noncomputable section
set_option maxHeartbeats 2400000
set_option quotPrecheck false
namespace UndirectedSSSP.NativeGraftPassivePaths
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (geometry)
open NativeGraftPassivePrices (delta epsilon positive prices)
open NativeRoles (Address)
open NativeCopiedRows (Copy Registered)
open NativeMemoryJobs (Handle capacity)
open NativeMemoryCopies (read old lane pack row)
open NativeOldRegistration (base)
open NativeFiberSelectedPaths (active path)
open NativeCopiedBoundary (label metric)
open NativeBodyPaths (Leg Seed)
open NativeMemoryPassiveSelection (Step Enabled)
open RawRetirement (Protected)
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
local notation "steps" => Step q P D delta epsilon 0

def Offered (pick : Address N→Fin K) := ∀ (id : Nat) (op : NativeRoles.Operation E),
  active q P (.original id op) → Nonempty (path q P F delta (base op.tail)) → prices q limit pick id op

theorem common : ∃ pick : Address N→Fin K,pick ⟨q.source,.hard⟩=0 ∧ Offered q limit pick := by
  obtain ⟨pick,source,registered⟩ := NativeGraftPassivePrices.common q limit
  exact ⟨pick,source,fun id op selected reached => (registered (.original id op) selected reached).2⟩

theorem lane_unique (a b : Handle q D) (role : a.role=b.role) (same : old a.slot=old b.slot)
    {band : Option (MemoryBands.Band ℝ)} (left : read M a=some band) (right : read M b=some band) : a=b := by
  obtain ⟨x,i⟩ := a
  obtain ⟨y,k⟩ := b
  change x=y at role
  subst y
  obtain ⟨hi,li⟩ := List.getElem?_eq_some_iff.mp left
  obtain ⟨hk,lk⟩ := List.getElem?_eq_some_iff.mp right
  have unique := NativeBodyMemory.choices_nodup G (NativeMemoryRegistration.soft q P) x.site
  have h : lane i=lane k := Fin.ext (unique.getElem_inj_iff.mp (li.trans lk.symm))
  change old i=old k at same
  have eq : i=k := by
    calc i = pack (old i) (lane i) := (NativeMemoryCopies.pack_parts _).symm
         _ = pack (old k) (lane k) := congrArg₂ pack same h
         _ = k := NativeMemoryCopies.pack_parts _
  subst k
  rfl

structure Witness (pick : Address N→Fin K) (address : Address N) (a : Handle q D) : Prop where
  role : a.role=address
  slot : old a.slot=pick (base address)
  readable : ∃band,read M a=some band
  reached : Nonempty (path q P F delta (base address))

theorem extend {pick : Address N→Fin K} (offered : Offered q limit pick)
    {j : Fin (G).bodyCount} {x y : Address N} {w : ℝ≥0} (leg : Leg G j x w y)
    {a : Handle q D} (previous : Witness q limit pick x a) :
    ∃b : Handle q D,Witness q limit pick y b ∧ steps a w b := by
  let placement : NativeRoles.Placement N := ⟨fun _ => 0,fun _ => 0⟩
  have actual := leg.registered (P).guard placement (fun _ => none)
  obtain ⟨op,stored,pass,tail,head,cost⟩ := (NativeRoles.raw_membership _ x y w).mp actual
  subst x
  subst y
  subst w
  obtain ⟨id,numbered⟩ := NativeBaseHardPaths.numbered stored
  obtain ⟨d,pre,post⟩ := leg.2.2.2.2.2
  have e1 := le_antisymm ((metric q _).2 _ pre.1) (pre.2 _ (metric q _).1)
  have e2 := le_antisymm ((metric q _).2 _ post.1) (post.2 _ (metric q _).1)
  have tight := (congrArg (· + ((E).get op.id).weight) e1).trans e2.symm
  let demand : NativeDemandWords.Request q.numerical := .original id op
  have selected : active q P demand := ⟨numbered,tight⟩
  have offer := offered id op selected previous.reached
  obtain ⟨band,readable⟩ := previous.readable
  have bandAt : band∈NativeBodyMemory.choices M op.tail.site := by
    obtain ⟨ii,hh⟩ := List.getElem?_eq_some_iff.mp readable
    have mem := List.getElem_mem ii
    rw [hh] at mem
    exact (congrArg NativeRoles.Address.site previous.role) ▸ mem
  let next := NativeBodyMemory.move M (NativeBodyMemory.sameBody (G).owner.get op.tail.site op.head.site)
    (NativeBodyMemory.longEdge G op) op.head.site band
  let v : NativeBodyMemory.Variant op := ⟨⟨.passive,band,next⟩⟩
  have gen : v∈NativeBodyMemory.operationVariants G M op := (NativeBodyMemory.operationVariants_exact G op v).mpr ⟨bandAt,rfl⟩
  have oa : (G).owner.get op.tail.site=some j := by simpa only [NativeRoles.table_read] using leg.1.2
  have ob : (G).owner.get op.head.site=some j := by simpa only [NativeRoles.table_read] using leg.2.1.2
  have vx : op.tail.role.real=false := by
    rcases leg.2.2.1 with h|h <;> rw [h] <;> rfl
  have vy : op.head.role.real=false := by
    rcases leg.2.2.2.1 with h|h|h <;> rw [h] <;> rfl
  obtain ⟨i,k,l,installed,left,right,_,_,_⟩ := offer j oa ob vx vy v gen rfl 0
  let before : Registered E K := ⟨id,op,pick (base op.tail),pick (base op.head),pick (base op.tail)⟩
  let r := row before i k l
  have same : a=r.tail := lane_unique q limit a r.tail previous.role
    (previous.slot.trans (NativeMemoryCopies.old_pack _ _).symm) readable left
  obtain ⟨walk⟩ := previous.reached
  have extended := walk.snoc (demand.row F delta (P).guard T) ⟨demand,selected,rfl⟩ rfl
  refine ⟨r.head,⟨rfl,NativeMemoryCopies.old_pack ..,⟨next,right⟩,⟨extended⟩⟩,?_⟩
  rw [same]
  exact .edge r ⟨installed,pass,vx,vy,⟨j,oa,ob⟩,⟨v,gen,rfl,left,right⟩,tight⟩

theorem lift {pick : Address N→Fin K} (offered : Offered q limit pick)
    {j : Fin (G).bodyCount} {start : Fin N} {a : Handle q D} (root : Witness q limit pick ⟨start,.entry⟩ a)
    {y : Address N} (walk : Protected (Seed start) (Leg G j) y) :
    ∃b : Handle q D,Witness q limit pick y b ∧ Protected (·=a) steps b := by
  induction walk with
  | entry first => exact ⟨a,first.symm ▸ root,.entry rfl⟩
  | step _ edge ih =>
    obtain ⟨u,valid,before⟩ := ih
    obtain ⟨v,final,one⟩ := extend q limit offered edge valid
    exact ⟨v,final,.step before one⟩

end UndirectedSSSP.NativeGraftPassivePaths
