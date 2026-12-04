import NativeSoftBodyPassivePorts
import NativeSoftBodyPortOrdinals

/-! Compute absolute ranks from a stream of numeric placement requests.
This pass uses a cursor per physical bank, a first-ordinal word per
old lane leaf, and a shared table of group starts. -/
noncomputable section
namespace UndirectedSSSP.NativeSoftBodyPhysicalRanks
open NativeCappedForest (ClockTree)
open NativePhysicalExtremes (Position site)
open NativeScopedPlacements (anchor)
open NativeSoftBodyPortKeys (group select)
open NativeSoftBodyPassivePorts (numbered value banked)
open NativePassiveFrames (assemble)
open OrderedCuts (rank)
open AffordablePlacement (span)
open MarkTree (Site)

structure Input (n width : Nat) where
  id : Fin n
  tick : Fin width
  rearReal : Bool
  banked : Bool

def key (tick : Fin width) (b : Bool) : Fin (2*width) :=
  ⟨2*tick.val+b.toNat,by have := tick.isLt;cases b <;> simp; omega⟩

theorem key_eq (x y : Fin width) (a b : Bool) : key x a=key y b ↔ x=y ∧ a=b := by
  constructor
  · intro eq
    have h := congrArg Fin.val eq
    simp only [key] at h
    cases a <;> cases b <;> simp_all [Fin.ext_iff] <;> omega
  · rintro ⟨rfl,rfl⟩;rfl

def row (input : Input n width) : NativeSoftBodyPortOrdinals.Row n (2*width) := (input.id,key input.tick input.rearReal)

structure Directory (n width : Nat) where
  bases : Array Nat
  bank : NativeSoftBodyPortOrdinals.State n (2*width)

def build (bases : Array Nat) (xs : List (Input n width)) : Directory n width :=
  ⟨bases,NativeSoftBodyPortOrdinals.build (xs.map row)⟩

def lookup (dir : Directory n width) (p : Input n width) : Nat :=
  let ordinal := (dir.bank.slots.get p.id).getD 0
  let virtuals := dir.bank.counts.get (key p.tick false)
  NativeSoftBodyFrameRanks.lookup dir.bases p.tick.val (value p.banked p.rearReal ordinal virtuals)

def reference {t : ClockTree} (virt : Site t→Bool) (p : Position t) : Input (rank.lpack t) (span t+1) where
  id := ⟨rank (anchor p),OrderedCuts.rank_lt _⟩
  tick := ⟨p.tick,Nat.lt_succ_of_le p.fits⟩
  rearReal := (group virt p).2
  banked := banked p

private theorem count {t : ClockTree} (virt : Site t→Bool) (xs : List (Position t)) (p : Position t) (b : Bool) :
    NativeSoftBodyPortOrdinals.localCount ((xs.map (reference virt)).map row) (key (reference virt p).tick b)=
      (select virt (p.tick,b) xs).length := by
  induction xs with
  | nil => rfl
  | cons q xs ih =>
    have matched : key (reference virt q).tick (reference virt q).rearReal=key (reference virt p).tick b ↔
        group virt q=(p.tick,b) := by rw [key_eq];simp [Fin.ext_iff,reference,group]
    by_cases same : group virt q=(p.tick,b) <;> simp [NativeSoftBodyPortOrdinals.localCount,row,select,matched,same] at ih ⊢ <;> exact ih

private theorem atFirst (ν : ℝ) (t : ClockTree) (virt : Site t→Bool) (pre tail : List (Position t)) (p : Position t)
    (fresh : anchor p∉pre.map anchor) :
    let xs := pre++p::tail
    let f := assemble ν t virt xs
    lookup (build (NativeSoftBodyFrameRanks.table f) (xs.map (reference virt))) (reference virt p)=rank (site f p) := by
  intro xs f
  let r := row (reference virt p)
  let prior := (pre.map (reference virt)).map row
  let after := (tail.map (reference virt)).map row
  let data := NativeSoftBodyPortOrdinals.build (prior++r::after)
  have miss : r.1∉prior.map Prod.fst := by
    intro mem
    obtain ⟨q,hq,eq⟩ := List.mem_map.mp (by simpa only [prior,List.map_map,Function.comp_def] using mem : r.1∈pre.map (fun q => (row (reference virt q)).1))
    exact fresh (List.mem_map.mpr ⟨q,hq,NativeFiberJobs.rank_injective _ (congrArg Fin.val eq)⟩)
  have got : data.slots.get r.1=some (NativeSoftBodyPortOrdinals.localCount prior r.2) :=
    NativeSoftBodyPortOrdinals.actual prior after r miss
  have realCount := count virt pre p (group virt p).2
  have allCount := count virt xs p false
  have split : ((xs.map (reference virt)).map row)=prior++r::after := by simp [xs,r,prior,after]
  have total := NativeSoftBodyPortOrdinals.total ((xs.map (reference virt)).map row) (key (reference virt p).tick false)
  rw [split] at total
  have want := NativeSoftBodyFrameRanks.actual f p
  rw [NativeSoftBodyPassivePorts.actual ν t virt pre tail p fresh] at want
  unfold lookup build
  simp only [split]
  change NativeSoftBodyFrameRanks.lookup _ _ (value _ _ ((data.slots.get r.1).getD 0) (data.counts.get _))=_
  rw [got,total,←split,allCount]
  simp only [Option.getD_some]
  change NativeSoftBodyFrameRanks.lookup _ _ (value _ _ (NativeSoftBodyPortOrdinals.localCount ((pre.map (reference virt)).map row) (key (reference virt p).tick (group virt p).2)) _)=_
  rw [realCount]
  exact want

private theorem earliest {t : ClockTree} (xs : List (Position t)) (p : Position t) (member : p∈xs)
    (unambiguous : ∀q∈xs,anchor q=anchor p→q=p) :
    ∃pre tail,xs=pre++p::tail ∧ anchor p∉pre.map anchor := by
  induction xs with
  | nil => contradiction
  | cons q xs ih =>
    by_cases head : anchor q=anchor p
    · exact ⟨[],xs,by rw [unambiguous q List.mem_cons_self head];rfl,by simp⟩
    · have inside : p∈xs := (List.mem_cons.mp member).resolve_left (fun eq => head (congrArg anchor eq.symm))
      obtain ⟨pre,tail,same,first⟩ := ih inside (fun _ h => unambiguous _ (List.mem_cons_of_mem _ h))
      exact ⟨q::pre,tail,by rw [same];rfl,by simp [Ne.symm head,first]⟩

theorem actual (ν : ℝ) (t : ClockTree) (virt : Site t→Bool) (xs : List (Position t)) (p : Position t)
    (listed : p∈xs) (unambiguous : ∀q∈xs,anchor q=anchor p→q=p) :
    let f := assemble ν t virt xs
    lookup (build (NativeSoftBodyFrameRanks.table f) (xs.map (reference virt))) (reference virt p)=rank (site f p) := by
  obtain ⟨pre,tail,rfl,fresh⟩ := earliest xs p listed unambiguous
  exact atFirst ν t virt pre tail p fresh

end UndirectedSSSP.NativeSoftBodyPhysicalRanks
