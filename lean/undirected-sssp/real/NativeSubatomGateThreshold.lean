import NativeGateBlockClosure
import NativeSubatomGateRows

/-! Compute the ordinary gate price θ from the actual macro edges and
the detour-filtered ordinary SCCs. Both sweeps include the costs along
the entire nonmacro suffix or prefix, including within each true block. -/
noncomputable section
namespace UndirectedSSSP.NativeSubatomGateThreshold
open scoped NNReal
open OriginalSSSP (Edges)
open TruncatedPrim (Connected)
open NativeLocalGatePass (Price)
open NativeGateBlockSweep (owner)
open NativeGateBlockFlow (tail head priority crossing)
open NativeSubatomGateRows (edges ranks)
open NativeWideBlocks (index reset price)
open Bottleneck (Path)
variable {n m : Nat} (es : Edges n m) (conn : Connected (OriginalLocal.tagged es)) (s : Fin n) (j : Nat)
set_option quotPrecheck false
local notation "net" => edges es conn s j
local notation "rank" => ranks es conn s j
local notation "mark" => NativeGateBlockSweep.flags net rank
local notation "own" => owner net rank
local notation "B" => NativeGateBlockSweep.Block net rank
local notation "rows" => NativeSubatomProgram.rows es conn s j
local notation "mac" => (NativeSubatomProgram.q es conn s j).macros.get

private theorem atRank (rev : Bool) (x : Fin (4*n)) :
    priority net rank rev (own x)=(if rev then ((rank).get x).rev else (rank).get x) := by
  let a := own x
  let p := NativeBareComponents.partition net mark
  let u := p.2.roots.get a
  have same : own u=a := (NativeRadialSCC.valid _).root a
  have eq := NativeGateBlockFlow.ranked net rank (x:=u) (y:=x) same
  change (if rev then ((rank).get u).rev else (rank).get u)=_
  rw [eq]

theorem increasing (rev : Bool) : NativeGateBlockClosure.Increasing net rank rev := by
  intro a i hi
  obtain ⟨src,cross⟩ := (NativeGateBlockFlow.boundary net rank rev a i).mp hi
  let e := (net).get i
  have different : (rank).get e.left≠(rank).get e.right := by
    intro same
    have marked : (mark).get i=true := (Vector.getElem_map _ i.isLt).trans (decide_eq_true same)
    have join := (NativeBareComponents.connected net mark e.left e.right).mpr (.cons ⟨i,⟨_,rfl,rfl,.inl ⟨rfl,rfl⟩⟩,marked⟩ (.nil _))
    cases rev
    · exact cross (join.symm.trans src)
    · exact cross (join.trans src)
  have ordered := (NativeSubatomGateRows.sorted es conn s j i).lt_of_ne different
  rw [←src,atRank,atRank]
  cases rev
  · exact ordered
  · exact Fin.rev_lt_rev.mpr ordered

def offers (rev : Bool) :=
  let classifier := mac
  (rows).filterMap (fun a => if reset classifier a then some (index (if rev then a.tail else a.head),(price es a:Price)) else none)

def seed (rev : Bool) := NativeGateBlockFlow.install (Vector.replicate (4*n) (⊤:Price)) (offers es conn s j rev)

def values (rev : Bool) := NativeGateBlockFlow.sweep net rank rev (seed es conn s j rev)
def theta := (values es conn s j false).zipWith max (values es conn s j true)

def Step (rev : Bool) (allow : Price→Prop) (x y : Fin (4*n)) :=
  ∃i,tail net rev i=x ∧ head net rev i=y ∧ allow (((net).get i).weight:Price)

private theorem turn (rev : Bool) (i : Fin (NativeSubatomGateRows.E es conn s j))
    (same : (rank).get ((net).get i).left=(rank).get ((net).get i).right) :
    ∃k,tail net rev k=head net rev i ∧ head net rev k=tail net rev i ∧ ((net).get k).weight=((net).get i).weight := by
  obtain ⟨k,back⟩ := NativeSubatomGateRows.bidirectional es conn s j i same
  refine ⟨k,?_⟩
  cases rev <;> simp only [tail,head,Bool.false_eq_true,↓reduceIte,NativeSubatomGateRows.get,back] <;> exact ⟨rfl,rfl,rfl⟩

theorem step (rev : Bool) (allow : Price→Prop) (x y : Fin (4*n)) :
    NativeGateBlockClosure.Edge net rank rev allow x y ↔ Step es conn s j rev allow x y := by
  refine ⟨?_,Or.inr⟩
  rintro (ins|edge)
  · obtain ⟨_,same,i,⟨e,read,_,ways⟩,low⟩ := ins
    obtain rfl := Option.some.inj read
    have eq := NativeGateBlockFlow.ranked net rank same
    have simple (same : (rank).get ((net).get i).left=(rank).get ((net).get i).right)
        (back : tail net rev i=y ∧ head net rev i=x) : Step es conn s j rev allow x y := by
      obtain ⟨k,a,b,c⟩ := turn es conn s j rev i same
      exact ⟨k,a.trans back.2,b.trans back.1,c ▸ low⟩
    rcases ways with ⟨l,r⟩|⟨r,l⟩
    · have tied := (congrArg (rank).get l).trans (eq.symm.trans (congrArg (rank).get r.symm))
      cases rev
      · exact ⟨i,l,r,low⟩
      · exact simple tied ⟨r,l⟩
    · have tied := (congrArg (rank).get r).trans (eq.trans (congrArg (rank).get l.symm))
      cases rev
      · exact simple tied ⟨r,l⟩
      · exact ⟨i,l,r,low⟩
  · exact edge

def Reached (rev : Bool) (allow : Price→Prop) (x : Fin (4*n)) := ∃a∈rows,
    reset mac a=true ∧ allow (price es a:Price) ∧
    Path (Step es conn s j rev allow) (index (if rev then a.tail else a.head)) x

theorem run (rev : Bool) (allow : Price→Prop) (down : ∀{u v},u≤v → allow v → allow u)
    (finite : ¬allow ⊤) (x : Fin (4*n)) :
    allow ((values es conn s j rev).get x) ↔ Reached es conn s j rev allow x := by
  let seeds := seed es conn s j rev
  have inlet (u : Fin (4*n)) : allow (seeds.get u) ↔ ∃a∈rows,reset mac a=true ∧
      index (if rev then a.tail else a.head)=u ∧ allow (price es a:Price) := by
    rw [show allow (seeds.get u) ↔ _ from NativeGateBlockFlow.arrived _ _ u allow down]
    have empty : (Vector.replicate (4*n) (⊤:Price)).get u=⊤ := Vector.getElem_replicate u.isLt
    rw [empty,or_iff_right finite]
    constructor
    · rintro ⟨p,inside,paid⟩
      obtain ⟨a,mem,emit⟩ := List.mem_filterMap.mp inside
      split at emit
      next isMacro =>
        have fields := Prod.mk.inj (Option.some.inj emit)
        exact ⟨a,mem,isMacro,fields.1,fields.2 ▸ paid⟩
      next => contradiction
    · rintro ⟨a,mem,reset_,at_,paid⟩
      exact ⟨_,List.mem_filterMap.mpr ⟨a,mem,by simp [reset_,at_]⟩,paid⟩
  rw [show allow ((values es conn s j rev).get x) ↔ _ from
    NativeGateBlockClosure.exact net rank rev allow down finite (increasing es conn s j rev) seeds x]
  constructor
  · rintro ⟨u,enabled,path⟩
    obtain ⟨a,mem,isMacro,at_,paid⟩ := (inlet u).mp enabled
    exact ⟨a,mem,isMacro,paid,at_.symm ▸ path.mono (fun h => (step es conn s j rev allow _ _).mp h)⟩
  · rintro ⟨a,mem,isMacro,paid,path⟩
    exact ⟨_,(inlet _).mpr ⟨a,mem,isMacro,rfl,paid⟩,path.mono (fun h => (step es conn s j rev allow _ _).mpr h)⟩

theorem exact (allow : Price→Prop) (down : ∀{u v},u≤v → allow v → allow u) (finite : ¬allow ⊤) (x : Fin (4*n)) :
    allow ((theta es conn s j).get x) ↔ Reached es conn s j false allow x ∧ Reached es conn s j true allow x := by
  let forward := (values es conn s j false).get x
  let backward := (values es conn s j true).get x
  have eq : (theta es conn s j).get x=max forward backward := Vector.getElem_zipWith (by omega : x.val<4*n)
  rw [eq,←run es conn s j false allow down finite,←run es conn s j true allow down finite]
  exact ⟨fun ok => ⟨down (le_max_left ..) ok,down (le_max_right ..) ok⟩,
    fun both => by rcases le_total forward backward with l|r <;>
      first | rw [max_eq_right l];exact both.2 | rw [max_eq_left r];exact both.1⟩

end UndirectedSSSP.NativeSubatomGateThreshold
