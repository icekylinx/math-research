import NativeMountedMemoryCoverage
import Mathlib.Tactic.FinCases
import NativeMemoryCapacity
import NativeMountedCopyUniqueness

/-! The actual copy-refined ordinary forest shares one finite set of
wide-vertex/inner-digit names. A single projected role can use only
names of its own input site. This bounds the width of the actual
two-stage memory registration independently of the input size. -/
noncomputable section
namespace UndirectedSSSP.NativeMountedMemorySlotBounds
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeShadowSeeds (seed back)
open NativeVariableCenters (Prepared)
open NativeAtomBank (Bank)
open NativeGraftedClocks (Forest)
open NativeMemoryGraft (Fees)
open NativeWideDefining (Vertex role)
open NativeOldRegistration (base)
open NativeOldFibers (fiber)
open NativeMarkedFiberJobs (marks)
open NativeMountedCopyMemory (Piece atRoot pieces)
open OrderedCuts (Location rank)
open MarkTree (Site)
set_option quotPrecheck false
set_option maxHeartbeats 700000

variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s} {q : mask.Quotient}
  {limit : Nat} {p : Prepared q (seed q limit) (back q limit)} {index : NativeAtomCapIndex.Compiled q limit}
  {ε : ℝ≥0} {bank : Bank q limit p index ε}
variable (fees : Fees q ε) (f : Forest bank) (eps : 0<ε)
local notation "N" => q.addresses.size
local notation "D" => NativeMountedCopyMemory.forest fees f eps
local notation "Port" => Vertex q × Fin 4
local notation "roots" => atRoot (pieces fees f eps)
local notation "tapes" => NativeMountedExteriorInstall.install f eps
local notation "array_" => fiber (D).count (marks (D).names)
local notation "emits" => fun r => (NativeOrdinaryGraftedService.emit r).map Prod.fst

def label (z : Location (D).trees) : Option Port := (roots z.tree).mark (rank z.site)

theorem local_law (i : Fin f.roots.size) (port : Port) :
    (∀x : Site ((roots i.val).tree),(roots i.val).mark (rank x)=some port→port∈emits f.roots[i]) ∧
      ∀x y : Site ((roots i.val).tree),(roots i.val).mark (rank x)=some port→(roots i.val).mark (rank y)=some port→x=y := by
  let predicate := fun p : Piece q =>
    (∀x : Site p.tree,p.mark (rank x)=some port→port∈emits f.roots[i]) ∧
      ∀x y : Site p.tree,p.mark (rank x)=some port→p.mark (rank y)=some port→x=y
  change predicate (roots i.val)
  rw [NativeMountedCopyMemory.root fees f eps i]
  let r := f.roots[i]
  let t := tapes r
  let z := NativeMountedCopyMemory.piece fees f eps r (f.member i)
  let fits := NativeMountedCopyCalendar.payment fees f eps r (f.member i)
  let back := NativeRetimePayment.backward fits
  have source (u : Site z.tree) : z.mark (rank u)=NativeMountedCopyFibers.named fees t (back u) := by
    have num := NativeMountedCopyMemory.placed fees f eps r (f.member i) (back u)
    unfold NativeMountedCopyCalendar.normalize at num
    rw [show NativeRetimePayment.forward fits (back u)=u from NativeRetimePayment.onto fits u] at num
    exact num
  constructor
  · intro x marked
    obtain ⟨u,j,_,eq⟩ := NativeMountedCopyUniqueness.issued r fees t (back x) port ((source x).symm.trans marked)
    have stored : port∈(NativeMountedCopyFibers.cell fees t u).ports.toList := eq ▸ Array.getElem_mem_toList j.isLt
    have inside : port∈t.bins.get ⟨rank u,OrderedCuts.rank_lt u⟩ := by
      simpa only [NativeMountedCopyFibers.read,List.toList_toArray,NativeMountedCopyFibers.order_mem] using stored
    exact List.mem_map_of_mem (NativeMountedCopyUniqueness.binRow r t u port inside)
  · intro x y atX atY
    have eq := NativeMountedCopyUniqueness.sole r fees t (f.member i) (back x) (back y) port
      ((source x).symm.trans atX) ((source y).symm.trans atY)
    exact (NativeRetimePayment.onto fits x).symm.trans
      ((congrArg (NativeRetimePayment.forward fits) eq).trans (NativeRetimePayment.onto fits y))

theorem unique {x y : Location (D).trees} (one : x.tree<(D).count) (two : y.tree<(D).count) {port : Port}
    (a : label fees f eps x=some port) (b : label fees f eps y=some port) : x=y := by
  rcases x with ⟨i,x⟩
  rcases y with ⟨j,y⟩
  have atI := (local_law fees f eps ⟨i,one⟩ port).1 x a
  have atJ := (local_law fees f eps ⟨j,two⟩ port).1 y b
  have disjoint := (List.pairwise_flatMap.mp (NativeMountedCopyUniqueness.forest f)).2
  have split {i j : Fin f.roots.size} (before : i<j) (p : port∈emits f.roots[i]) (q : port∈emits f.roots[j]) : False := by
    have different := disjoint.rel_getElem_of_lt (by simpa using i.isLt) (by simpa using j.isLt) before
    exact different port p port q rfl
  obtain rfl : i=j := by
    by_contra bad
    rcases lt_or_gt_of_ne bad with prior|later
    · exact split (i:=⟨i,one⟩) (j:=⟨j,two⟩) prior atI atJ
    · exact split (i:=⟨j,two⟩) (j:=⟨i,one⟩) later atJ atI
  exact congrArg (fun u => (⟨i,u⟩ : Location (D).trees)) ((local_law fees f eps ⟨i,one⟩ port).2 x y a b)

theorem source (a : NativeRoles.Address N) (z : Location (D).trees) (found : z∈(array_ a).toList) :
    z.tree<(D).count ∧ ∃port : Port,label fees f eps z=some port ∧ base (role q port.1)=a := by
  obtain ⟨i,hi,x,b,mark,same,rfl⟩ := (NativeOldFibers.fiber_exact ..).mp found
  have read : ((roots i).mark (rank x)).map (fun v => role q v.1)=some b := Option.mem_toList.mp mark
  obtain ⟨port,hit,rfl⟩ := Option.map_eq_some_iff.mp read
  exact ⟨hi,port,hit,same⟩

private theorem address {k : Nat} (i : Fin (8*k)) : ∃a : NativeRoles.Address k,a.index=i := by
  have roles : ∀j : Fin 8,∃r : NativeRoles.Role,r.slot=j := by
    intro j
    fin_cases j
    exact ⟨.hard,rfl⟩
    exact ⟨.entry,rfl⟩
    exact ⟨.receipt,rfl⟩
    exact ⟨.sentinel,rfl⟩
    exact ⟨.early,rfl⟩
    exact ⟨.late,rfl⟩
    exact ⟨.earlyClone,rfl⟩
    exact ⟨.lateClone,rfl⟩
  obtain ⟨r,key⟩ := roles ⟨i.val%8,Nat.mod_lt _ (by decide)⟩
  let v : Fin k := ⟨i.val/8,by have := i.isLt;omega⟩
  refine ⟨⟨v,r⟩,Fin.ext ?_⟩
  change 8*(i.val/8)+r.slot.val=i.val
  have val := congrArg Fin.val key
  change r.slot.val=i.val%8 at val
  omega

private theorem logical (v : Vertex q) : (role q v).index.val=v.val/4 := by
  let id := (NativeWideBlocks.decode v).site
  obtain ⟨a,eq⟩ := address id
  change (NativeRoles.Address.decode q.source id.val).index.val=id.val
  rw [←eq,NativeRoles.Address.decode_index]

private theorem sameRole {a b : NativeRoles.Address n} (same : base a=base b)
    (kind : decide (a=base a)=decide (b=base b)) : a=b := by
  rcases a with ⟨x,r⟩
  rcases b with ⟨y,t⟩
  obtain rfl : x=y := congrArg NativeRoles.Address.site same
  cases r <;> cases t <;> simp_all [base]

def digit (port : Port) : Fin 32 :=
  let bank := if role q port.1=base (role q port.1) then 0 else 1
  ⟨16*bank+4*(port.1.val%4)+port.2.val,by have := Nat.mod_lt port.1.val (by decide : 0<4);have := port.2.isLt;dsimp [bank];split <;> omega⟩

theorem size (a : NativeRoles.Address N) : (array_ a).size≤32 := by
  let xs := (array_ a).toList
  let key := fun z => ((label fees f eps z).map digit).getD 0
  have clean : (xs.map key).Nodup := by
    apply List.Nodup.map_on
    · intro x hx y hy eq
      obtain ⟨one,u,atU,au⟩ := source fees f eps a x hx
      obtain ⟨two,v,atV,av⟩ := source fees f eps a y hy
      have same : (digit u).val=(digit v).val := congrArg Fin.val (by simpa only [key,atU,atV,Option.map_some,Option.getD_some] using eq)
      change 16*(if role q u.1=base (role q u.1) then 0 else 1)+4*(u.1.val%4)+u.2.val=
        16*(if role q v.1=base (role q v.1) then 0 else 1)+4*(v.1.val%4)+v.2.val at same
      have := u.2.isLt
      have := v.2.isLt
      have zone : (if role q u.1=base (role q u.1) then 0 else 1)=(if role q v.1=base (role q v.1) then 0 else 1) := by omega
      have classify (a b : Prop) [Decidable a] [Decidable b] (h : (if a then 0 else 1)=(if b then 0 else 1)) :
          decide a=decide b := by by_cases p : a <;> by_cases q : b <;> simp [p,q] at *
      have roles := sameRole (au.trans av.symm) (classify _ _ zone)
      have quot : (role q u.1).index.val=(role q v.1).index.val := congrArg (fun a : NativeRoles.Address N => a.index.val) roles
      rw [logical,logical] at quot
      have residue : 4*(u.1.val%4)+u.2.val=4*(v.1.val%4)+v.2.val := by omega
      obtain rfl : u=v := Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
      exact unique fees f eps one two atU atV
    · apply (NativeMarkedFiberJobs.leaf_keys (D).names (D).count a).imp
      intro x y sep eq
      exact sep (congrArg OrderedCuts.original eq)
  simpa only [xs,List.length_map,Array.length_toList,Fintype.card_fin] using clean.length_le_card

theorem capacity : NativeMemoryJobs.capacity q D≤32 := by
  apply NativeMemoryCapacity.slots_of_bucket_bound _ (by decide)
  intro i
  obtain ⟨a,rfl⟩ := address i
  exact size fees f eps a

theorem doubled : 2*NativeMemoryJobs.capacity q D≤64 := by have := capacity fees f eps;omega

end UndirectedSSSP.NativeMountedMemorySlotBounds
