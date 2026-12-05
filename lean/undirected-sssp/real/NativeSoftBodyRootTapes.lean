import NativeSoftBodySlotTape

/-! Generate the physical root roster from its numerical leaf tape.
The scanned binary tree retains the original left/right order of the
registered callbacks, including the exact shape used by the root extrema
routine. Unnamed roots produce no job. -/
noncomputable section
namespace UndirectedSSSP.NativeSoftBodyRootTapes
open scoped NNReal
open WindowExhaustion (Sites)
open NativeCappedForest (ClockTree)
open MarkTree (Site)
open OrderedCuts (rank)
open ExecutableFrontend (InputEdges SourceMask)
open NativeMemoryJobs (Forest capacity Handle)
open NativeGroupedSolve (Parameters geometry)

def join : Option (Sites A)→Option (Sites A)→Option (Sites A)
  | none,b => b
  | a,none => a
  | some a,some b => some (.children a b)

structure Scanned (A : Type) where
  next : Nat
  sites : Option (Sites A)
  reads : Nat

def scan (read : Nat→Option A) : ClockTree→Nat→Scanned A
  | .vertex _,i => ⟨i+1,(read i).map Sites.leaf,1⟩
  | .join l _ r,i =>
    let a := scan read l i
    let b := scan read r a.next
    ⟨b.next,join a.sites b.sites,a.reads+b.reads⟩

theorem actual (read : Nat→Option A) (t : ClockTree) (name : Site t→Option A) (i : Nat)
    (numbered : ∀x,read (i+rank x)=name x) :
    (scan read t i).next=i+rank.lpack t ∧ (scan read t i).sites=NativeFiberJobs.roster t name ∧
    (scan read t i).reads=rank.lpack t := by
  induction t generalizing i with
  | vertex b =>
    have at_ : read i=name (.vertex b) := by simpa [rank] using numbered (.vertex b)
    simp [scan,NativeFiberJobs.roster,rank.lpack,at_]
  | join l w r il ir =>
    obtain ⟨cursor,left,visits⟩ := il (name ∘ Site.left) i (fun x => numbered (.left x))
    have shifted (x : Site r) : read (i+rank.lpack l+rank x)=(name ∘ Site.right) x := by
      rw [Nat.add_assoc]
      exact numbered (.right x)
    obtain ⟨end_,right,rest⟩ := ir (name ∘ Site.right) (i+rank.lpack l) shifted
    simp only [scan,cursor,end_,left,right,visits,rest,rank.lpack,Nat.add_assoc,NativeFiberJobs.roster]
    simp only [Function.comp_def]
    cases NativeFiberJobs.roster l (fun x => name (.left x)) <;> cases NativeFiberJobs.roster r (fun x => name (.right x)) <;> exact ⟨trivial,rfl,trivial⟩

variable {n m : Nat} {src : Fin n} {es : InputEdges n m ℝ≥0} {mask : SourceMask es src}
variable (q : mask.Quotient) (p : Parameters) (D : Forest q.addresses.size) (δ ε : ℝ) (slot : Fin (capacity q D))
local notation "H" => Handle q D
local notation "T" => NativeRoles.table (geometry q p)
local notation "micro" => NativeMemoryRegistration.micro q
local notation "pos" => NativeMemoryRegistration.micro_positive q
local notation "family" => NativeMemoryJobs.family q p D δ ε (micro) (pos)
local notation "L" => NativeMemoryRegistration.raw q p D δ ε slot
local notation "J" => NativeCopiedForest.Job q.addresses.size (2*capacity q D) D.count
variable (words : Vector (List (NativeSoftBodySlotTape.Word (Handle q D))) D.count)
variable (built : words=NativeSoftBodySlotTape.bank q p D δ ε)

include built in
def root (i : Fin D.count) : {v : Option J // v=NativeFiberJobs.rootJob (family) (T) (L).source i} := by
  let t := (family).trees i.val
  let tape := NativeSoftBodySlotTape.fill (2^NativeColdLeaves.width t) (words.get i)
  let read := NativeColdGeometry.read tape.cells
  let sites := (scan read t 0).sites
  have named (x : Site t) : read (0+rank x)=NativeFiberJobs.handle (family) (T) i x := by
    rw [Nat.zero_add]
    change NativeColdGeometry.read (NativeSoftBodySlotTape.fill (2^NativeColdLeaves.width t) (words.get i)).cells _=_
    rw [built]
    exact NativeSoftBodySlotTape.root_read q p D δ ε i x
  have eq : sites=NativeFiberJobs.bank (family) (T) i :=
    (actual read t (NativeFiberJobs.handle (family) (T) i) 0 named).2.1
  cases available : sites with
  | none =>
    refine ⟨none,?_⟩
    cases found : NativeFiberJobs.rootJob (family) (T) (L).source i with
    | none => rfl
    | some j =>
      obtain ⟨xs,h,_⟩ := (NativeFiberJobs.shape ..).mp found
      exact False.elim (by have nope := available.symm.trans (eq.trans h);cases nope)
  | some xs =>
    let job := NativeFiberJobs.treeJob (family) (T) (L).source i xs (eq.symm.trans available)
    exact ⟨some job,((NativeFiberJobs.shape ..).mpr ⟨xs,eq.symm.trans available,rfl⟩).symm⟩

def jobs := (List.finRange D.count).filterMap fun i => (root q p D δ ε slot words built i).val

theorem listed : jobs q p D δ ε slot words built=(L).jobs := by
  unfold jobs
  simp only [(root q p D δ ε slot words built _).property]
  rfl

end UndirectedSSSP.NativeSoftBodyRootTapes
