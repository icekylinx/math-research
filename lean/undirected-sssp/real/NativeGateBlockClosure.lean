import NativeGateBlockFlow

/-! The actual forward or reverse sequence of component updates computes
every strict or inclusive bottleneck cut in one pass. Subsequent blocks
cannot deliver backwards to an already completed component. -/
noncomputable section
namespace UndirectedSSSP.NativeGateBlockClosure
open scoped NNReal
open NativeGateBlockFlow (tail head crossing boundary order priority offers install arrived)
open NativeGateBlockSweep (Block owner Inside close loc site)
open NativeLocalGatePass (Price)
open OriginalSSSP (Edges)
open Bottleneck (Path)
variable {n m b : Nat} (es : Edges n m) (rank : Vector (Fin b) n) (rev : Bool)
set_option quotPrecheck false
set_option maxHeartbeats 1600000
set_option maxRecDepth 1300
local notation "mark" => NativeGateBlockSweep.flags es rank
local notation "Ab" => Block es rank
local notation "own" => owner es rank
local notation "inputs" => offers es rank rev
local notation "key" => priority es rank rev

def run (xs : List Ab) (old : Vector Price n) := xs.foldl (fun t a => install t (inputs a t)) old

def Edge (allow : Price → Prop) (x y : Fin n) := Inside es rank (own x) allow x y ∨
    ∃i,tail es rev i=x ∧ head es rev i=y ∧ allow ((es.get i).weight:Price)

variable (allow : Price → Prop) (down : ∀{u v},u≤v → allow v → allow u) (finite : ¬allow ⊤)
include down finite

omit down finite in
private theorem admit_max {p q : Price} (both : allow p ∧ allow q) : allow (max p q) := by
  rcases le_total p q with l|r
  · rw [max_eq_right l];exact both.2
  · rw [max_eq_left r];exact both.1

private theorem live (seed : Vector Price n) (a : Ab) (v : Fin n) (where_ : own v=a) (start : allow (seed.get v)) :
    allow ((close es rank a seed).get (loc es rank a v)) :=
  (NativeGateBlockSweep.closed es rank a seed allow down finite _).mpr
    ⟨v,where_,start,by
      change Path _ v (NativeInducedParts.site es mark a (NativeInducedParts.index es mark a v))
      rw [NativeInducedParts.site_index es mark where_]
      exact .nil _⟩

omit finite in
private theorem forward (ls : List Ab) (seed : Vector Price n) (x : Fin n) (start : allow (seed.get x)) :
    allow ((run es rank rev ls seed).get x) := by
  induction ls generalizing seed with
  | nil => exact start
  | cons a more ih => exact ih _ ((arrived seed _ x allow down).mpr (Or.inl start))

private theorem sound (ls : List Ab) (seed old : Vector Price n)
    (seen : ∀x,allow (old.get x) → ∃u,allow (seed.get u) ∧ Path (Edge es rank rev allow) u x) :
    ∀x,allow ((run es rank rev ls old).get x) → ∃u,allow (seed.get u) ∧ Path (Edge es rank rev allow) u x := by
  induction ls generalizing old with
  | nil => exact seen
  | cons a more ih =>
    apply ih (install old (inputs a old))
    intro x yes
    rcases (arrived old _ x allow down).mp yes with prev|⟨d,mem,ok⟩
    · exact seen x prev
    have recv (v : Fin (NativeGateBlockSweep.count es rank a)) (h : allow ((close es rank a old).get v)) :
        ∃u,allow (seed.get u) ∧ Path (Edge es rank rev allow) u (site es rank a v) := by
      obtain ⟨t,_,yes,path⟩ := (NativeGateBlockSweep.closed es rank a old allow down finite v).mp h
      obtain ⟨u,start,past⟩ := seen t yes
      refine ⟨u,start,past.append (path.mono (fun {i j} edge => Or.inl ?_))⟩
      exact edge.1.symm ▸ edge
    rcases (NativeGateBlockFlow.offered es rank rev a old x d).mp mem with ⟨i,rfl,rfl⟩|⟨i,hi,rfl,rfl⟩
    · exact recv i ok
    · obtain ⟨u,start,path⟩ := recv _ (down (le_max_left ..) ok)
      have source := ((boundary es rank rev a i).mp hi).1
      change Path _ u (NativeInducedParts.site es mark a (NativeInducedParts.index es mark a _)) at path
      rw [NativeInducedParts.site_index es mark source] at path
      exact ⟨u,start,path.append (.cons (.inr ⟨i,rfl,rfl,down (le_max_right ..) ok⟩) (.nil _))⟩

def Increasing := ∀a : Block es rank,∀i∈(crossing es rank rev).get a,
  priority es rank rev a<priority es rank rev (owner es rank (head es rev i))

variable (increasing : Increasing es rank rev)
include increasing

omit finite in
private theorem unchanged (ls : List Ab) (seed : Vector Price n) (a : Ab) (x : Fin n) (here : own x=a)
    (later : ∀c∈ls,c≠a ∧ key a≤key c) : allow ((run es rank rev ls seed).get x) ↔ allow (seed.get x) := by
  induction ls generalizing seed with
  | nil => rfl
  | cons c more ih =>
    change allow ((run es rank rev more (install seed (inputs c seed))).get x) ↔ _
    rw [ih _ (fun t h => later t (List.mem_cons_of_mem _ h)),arrived _ _ _ allow down]
    refine ⟨?_,Or.inl⟩
    rintro (old|⟨d,mem,_⟩)
    · exact old
    have diff := later c List.mem_cons_self
    rcases (NativeGateBlockFlow.offered es rank rev c seed x d).mp mem with ⟨i,eq,_⟩|⟨i,hi,eq,_⟩
    · have actual : own (site es rank c i)=c := NativeInducedParts.site_owner es mark c i
      have placed : c=a := actual.symm.trans ((congrArg own eq).trans here)
      exact (diff.1 placed).elim
    · have strict : key c<key (own (head es rev i)) := increasing c i hi
      rw [eq,here] at strict
      exact False.elim (strict.not_ge diff.2)

theorem exact (seed : Vector Price n) (x : Fin n) :
    allow ((NativeGateBlockFlow.sweep es rank rev seed).get x) ↔
      ∃u,allow (seed.get u) ∧ Path (Edge es rank rev allow) u x := by
  let seq := order es rank rev
  let output := run es rank rev seq seed
  constructor
  · exact sound es rank rev allow down finite seq seed seed (fun u start => ⟨u,start,.nil _⟩) x
  have closed {v z : Fin n} (h : allow (output.get v)) (e : Edge es rank rev allow v z) : allow (output.get z) := by
    let a := own v
    have contains : a∈seq := (NativeIntegerBuckets.perm _ _).mem_iff.mpr (List.mem_finRange a)
    obtain ⟨left,right,split⟩ := List.mem_iff_append.mp contains
    have sorted := NativeIntegerBuckets.sorted (key) (List.finRange (NativeBareComponents.partition es mark).1)
    change seq.Pairwise (fun l r => key l≤key r) at sorted
    have unique : seq.Nodup := (NativeIntegerBuckets.perm _ _).nodup_iff.mpr (List.nodup_finRange _)
    rw [split] at sorted unique
    have after_ := (List.pairwise_cons.mp (List.pairwise_append.mp sorted).2.1).1
    have fresh := (List.nodup_cons.mp (List.nodup_append.mp unique).2.1).1
    let before := run es rank rev left seed
    let mid := install before (inputs a before)
    have final : output=run es rank rev right mid := by
      change (seq.foldl _ seed)=_
      rw [split,List.foldl_append,List.foldl_cons]
      rfl
    rw [final] at h ⊢
    have started := (unchanged es rank rev allow down increasing right mid a v rfl
      (fun c hc => ⟨fun eq => fresh (eq ▸ hc),after_ _ hc⟩)).mp h
    have settled : allow ((close es rank a before).get (loc es rank a v)) := by
      rcases (arrived before _ v allow down).mp started with original|⟨d,mem,ok⟩
      · exact live es rank allow down finite before a v rfl original
      rcases (NativeGateBlockFlow.offered es rank rev a before v d).mp mem with ⟨i,atI,paid⟩|⟨i,hi,atI,_⟩
      · have id : loc es rank a v=i := (congrArg (loc es rank a) atI.symm).trans (NativeInducedParts.index_site es mark a i)
        rw [id,paid];exact ok
      · exact False.elim (((boundary es rank rev a i).mp hi).2 (congrArg own atI))
    apply forward es rank rev allow down right mid z
    apply (arrived before _ z allow down).mpr
    right
    by_cases same : own z=a
    · have through : Inside es rank a allow v z := by
        rcases e with inner|⟨i,from_,to_,low⟩
        · exact inner
        · refine ⟨rfl,same,i,?_,low⟩
          cases rev <;> simp only [tail,head,Bool.false_eq_true,↓reduceIte] at from_ to_ <;>
            exact ⟨_,rfl,rfl,by first | exact .inl ⟨from_,to_⟩ | exact .inr ⟨to_,from_⟩⟩
      obtain ⟨u,cu,in_,path⟩ := (NativeGateBlockSweep.closed es rank a before allow down finite _).mp settled
      have inv := NativeInducedParts.site_index es mark (a:=a) (x:=v) rfl
      change Path _ u (NativeInducedParts.site es mark a (NativeInducedParts.index es mark a v)) at path
      rw [inv] at path
      have moved := path.append (.cons through (.nil _))
      have target := NativeInducedParts.site_index es mark same
      refine ⟨_,(NativeGateBlockFlow.offered es rank rev a before z _).mpr (.inl ⟨_,target,rfl⟩),?_⟩
      apply (NativeGateBlockSweep.closed es rank a before allow down finite _).mpr
      refine ⟨u,cu,in_,?_⟩
      change Path _ u (NativeInducedParts.site es mark a (NativeInducedParts.index es mark a z))
      rw [target]
      exact moved
    · rcases e with inner|⟨i,src,dst,small⟩
      · exact False.elim (same inner.2.1)
      have found : i∈(crossing es rank rev).get a := (boundary es rank rev a i).mpr ⟨congrArg own src,fun q => same ((congrArg own dst).symm.trans q)⟩
      refine ⟨_,(NativeGateBlockFlow.offered es rank rev a before z _).mpr (.inr ⟨i,found,dst,rfl⟩),?_⟩
      apply admit_max allow
      exact ⟨by rw [src];exact settled,small⟩
  rintro ⟨u,start,path⟩
  have first : allow (output.get u) := forward es rank rev allow down seq seed u start
  clear start
  induction path with
  | nil => exact first
  | cons hop _ ih => exact ih (closed first hop)

end UndirectedSSSP.NativeGateBlockClosure
