import NativeMountedMemoryRoutes

/-! Assemble consecutive selected occurrences in one recursive pocket before
choosing any of its physical inner copies. -/
noncomputable section
namespace UndirectedSSSP.NativeMountedMemorySegments
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeShadowSeeds (seed back)
open NativeVariableCenters (Prepared)
open NativeAtomBank (Bank Entry)
open NativeGraftedClocks (Root Forest)
open NativeMemoryGraft (Fees)
open NativeMountedMemoryDirectory (Paid)
open NativeMountedMemoryWriters (Record)
open NativeZeroGraft (plain item)
open NativeAtomCopyDispatch (digit)
open MarkTree (Site)
open OrderedCuts (permits)
set_option quotPrecheck false
set_option maxHeartbeats 1200000
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s} {q : mask.Quotient}
  {limit : Nat} {p : Prepared q (seed q limit) (back q limit)} {index : NativeAtomCapIndex.Compiled q limit}
  {ε : ℝ≥0} {bank : Bank q limit p index ε}
variable (fees : Fees q ε) (f : Forest bank) (eps : 0<ε) (η : ℝ)
local notation "G" => NativeGroupedSolve.geometry q (NativeRadialCompiler.parameters q.addresses.size)
local notation "P" => (NativeRadialCompiler.parameters q.addresses.size).guard
variable (e : Entry q limit p index ε)
local notation "cache" => e.out.base.cache
local notation "rows" => (cache).short
local notation "name" => e.out.piece.block.names.get


variable (dist : Fin q.addresses.size→ℝ≥0)
local notation "Port_" => Fin e.out.piece.block.size
local notation "Id" => Fin (rows).length
local notation "op" => fun k : Id => ((rows).get k).demand
local notation "Request_" => NativeOldRegistration.Demand (HardeningPipeline.edges q.numerical)
local notation "selected" => NativeDemandWords.Selected G dist P

structure Block (u v : NativeWideDefining.Vertex q) (ops : List Request_) where
  length : Nat
  positive : 0<length
  at_ : Nat→Port_
  ids : Nat→Id
  source : name (at_ 0)=u
  target : name (at_ length)=v
  chosen : ∀i<length,((rows).get (ids i)).fromPort=at_ i ∧ ((rows).get (ids i)).toPort=at_ (i+1) ∧ selected (op (ids i))
  spells : (LocalWords.slice ids 0 length).map op=ops

def single (k : Id) (good : selected (op k)) :
    Block e dist (name ((rows).get k).fromPort) (name ((rows).get k).toPort) [op k] where
  length := 1
  positive := by decide
  at_ := fun j => if j=0 then ((rows).get k).fromPort else ((rows).get k).toPort
  ids := fun _ => k
  source := rfl
  target := rfl
  chosen := by
    intro i small
    obtain rfl : i=0 := by omega
    exact ⟨rfl,rfl,good⟩
  spells := rfl

private theorem slice_eq {m : Nat} (a b : Nat→Fin m) (N : Nat) (agree : ∀j<N,a j=b j) :
    LocalWords.slice a 0 N=LocalWords.slice b 0 N := by
  induction N with
  | zero => rfl
  | succ n ih => simp only [LocalWords.slice,Nat.zero_add,ih (fun j less => agree j (by omega)),agree n (by omega)]

def snoc {u v ops} (before : Block e dist u v ops) (k : Id) (good : selected (op k)) (join : name ((rows).get k).fromPort=v) :
    Block e dist u (name ((rows).get k).toPort) (ops++[op k]) := by
  let N := before.length
  let next := fun i => if i≤N then before.at_ i else ((rows).get k).toPort
  let ids := fun i => if i<N then before.ids i else k
  have aligned : ((rows).get k).fromPort=before.at_ N := by
    have same := congrArg e.out.piece.block.index (join.trans before.target.symm)
    simpa only [e.out.piece.block.index_name] using same
  refine ⟨N+1,by omega,next,ids,?_,?_,?_,?_⟩
  · simpa only [next,ite_eq_left (Nat.zero_le _)] using before.source
  · simp [next]
  · intro i less
    by_cases prev : i<N
    · obtain ⟨a,b,c⟩ := before.chosen i prev
      simpa only [ids,next,ite_eq_left prev,ite_eq_left prev.le,ite_eq_left (show i+1≤N by omega)] using And.intro a (And.intro b c)
    · obtain rfl : i=N := by omega
      simp only [ids,next,lt_irrefl,ite_false,le_refl,ite_true,Nat.not_succ_le_self]
      exact ⟨aligned,trivial,good⟩
  · have same := slice_eq ids before.ids N (fun j less => by simp [ids,less])
    simp only [LocalWords.slice,Nat.zero_add,same,List.map_append,List.map_singleton,ids,lt_irrefl,ite_false,before.spells,N]

variable (metric : ∀x,OriginalOutput.IsDistance (NativeSelectedPaths.graph q.numerical) q.source x (dist x))

include metric in
theorem realize (i : Fin f.roots.size) (z : Site (plain f.roots[i].shell)) (hit : (item f.roots[i].shell z).cell=some e)
    (pos : 0<e.out.value)
    (mode : NativeLocalModes.mode (NativeAtomServiceGraph.block e.out.base.cache).size (NativeAtomOrdinaryWord.scale q).rank=.recursive)
    (nonnegative : 0≤η) {u v ops} (block : Block e dist u v ops) :
    ∃d,d∈(NativeOrdinaryGraftedService.field (item f.roots[i].shell z)).digits v ∧
      NativeMountedMemoryRoutes.Route fees f eps η (u,0) (v,d) ops := by
  obtain ⟨d,legal,walk⟩ := NativeMountedMemoryWord.selected_digit fees f eps η e i z hit pos mode nonnegative dist metric
    block.at_ block.ids block.length block.chosen block.positive
  have done_ := NativeMountedMemoryRoutes.local_word fees f eps η e walk
  rw [block.source,block.target,block.spells] at done_
  exact ⟨d,block.target ▸ legal,done_⟩

end UndirectedSSSP.NativeMountedMemorySegments
