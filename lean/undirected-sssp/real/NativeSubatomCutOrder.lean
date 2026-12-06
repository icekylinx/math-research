import NativeSubatomGateGeometry

/-! Topological keys for both strict and inclusive local cuts. The two
macro-reachability bits move monotonically along every affordable row.
Once they stop changing, open states stay in one physical component
and a stationary closed rank is an actual cheap internal connection. -/
noncomputable section
namespace UndirectedSSSP.NativeSubatomCutOrder
open scoped NNReal
open OriginalSSSP (Edges)
open LocalCopies (Arc)
open TruncatedPrim (Connected)
open NativeLocalGatePass (Price)
open NativeWideBlocks (index decode price reset)
open NativeSubatomGateRows (edges ranks)
open NativeSubatomGateThreshold (Step Reached values)
open NativeBareComponents (block connected)
variable {n m : Nat} (es : Edges n m) (conn : Connected (OriginalLocal.tagged es)) (s : Fin n) (j : Nat)
set_option quotPrecheck false
local notation "net" => edges es conn s j
local notation "rank" => ranks es conn s j
local notation "mac" => (NativeSubatomProgram.q es conn s j).macros.get
local notation "rows" => NativeSubatomProgram.rows es conn s j
variable (allow : Price→Bool)
def inside :=
  let r := rank
  (net).map (fun e => allow e.weight && decide (r.get e.left=r.get e.right))
def ground := es.map (fun e => allow (e.weight:Price))

structure Status where
  incoming : Bool
  outgoing : Bool
  deriving DecidableEq

def Status.opened (q : Status) := q.incoming && q.outgoing

def Status.key (q : Status) (b r : Nat) :=
  (if q.incoming then b else 0)+(if q.outgoing then 0 else b)+(if q.opened then 0 else r)

theorem Status.sorted {x y : Status} {b r t : Nat} (rb : r<b) (tb : t<b)
    (fwd : x.incoming=true → y.incoming=true) (back : y.outgoing=true → x.outgoing=true)
    (normal : x=y → x.opened=false → r≤t) :
    x.key b r≤y.key b t ∧ (x.key b r=y.key b t → x=y ∧ (x.opened=true ∨ r=t)) := by
  obtain ⟨u,v⟩ := x
  obtain ⟨p,q⟩ := y
  cases u <;> cases v <;> cases p <;> cases q <;> simp_all [Status.key,Status.opened] <;> omega

def states : Fin (4*n)→Status :=
  let f := values es conn s j false
  let g := values es conn s j true
  fun x => ⟨allow (f.get x),allow (g.get x)⟩

def key :=
  let state := states es conn s j allow
  let r := rank
  fun (x : Fin (4*n)) => (state x).key (NativeSubatomGateRows.groups es conn s j) (r.get x).val

def name :=
  let state := states es conn s j allow
  let localNames := (NativeBareComponents.partition net (inside es conn s j allow)).2.owner
  let physical := (NativeBareComponents.partition es (ground es allow)).2.owner
  fun x => if (state x).opened then Sum.inl (physical.get (decode x).site) else Sum.inr (localNames.get x)

variable (down : ∀{a b},a≤b → allow b=true → allow a=true) (finite : allow ⊤=false)

include down finite in
theorem opened (x : Fin (4*n)) : (states es conn s j allow x).opened=true ↔
    allow ((NativeSubatomGateThreshold.theta es conn s j).get x)=true := by
  change (allow ((values es conn s j false).get x) && allow ((values es conn s j true).get x))=true ↔ _
  rw [Bool.and_eq_true]
  rw [NativeSubatomGateThreshold.exact es conn s j (fun w => allow w=true) down (by simp [finite])]
  exact and_congr (NativeSubatomGateThreshold.run es conn s j false _ down (by simp [finite]) x)
    (NativeSubatomGateThreshold.run es conn s j true _ down (by simp [finite]) x)

include down finite in
theorem advance (a : Arc n m) (mem : a∈rows) (cheap : allow (price es a)=true) (rev : Bool) :
    let src := index (if rev then a.head else a.tail)
    let dst := index (if rev then a.tail else a.head)
    (reset mac a=true ∨ allow ((values es conn s j rev).get src)=true) →
      allow ((values es conn s j rev).get dst)=true := by
  intro src dst active
  apply (NativeSubatomGateThreshold.run es conn s j rev (fun w => allow w=true) down (by simp [finite]) _).mpr
  cases tag : reset mac a with
  | true => exact ⟨a,mem,tag,cheap,.nil _⟩
  | false =>
    have old := (NativeSubatomGateThreshold.run es conn s j rev (fun w => allow w=true) down (by simp [finite]) src).mp
      (active.resolve_left (by simp [tag]))
    obtain ⟨w,stored,isMacro,paid,prior⟩ := old
    have ordinary : a∈NativeSubatomGateRows.ordinary es conn s j := List.mem_filter.mpr ⟨mem,by simp [tag]⟩
    obtain ⟨i,found⟩ := List.mem_iff_get.mp ordinary
    change (NativeSubatomGateRows.originals es conn s j).get i=a at found
    refine ⟨w,stored,isMacro,paid,prior.append (.cons ⟨i,?_,?_,?_⟩ (.nil _))⟩
    · cases rev <;> simp [src,NativeGateBlockFlow.tail,NativeSubatomGateRows.get,found]
    · cases rev <;> simp [dst,NativeGateBlockFlow.head,NativeSubatomGateRows.get,found]
    · simpa only [NativeSubatomGateRows.get,found] using cheap

private theorem namedPhysical (a : Arc n m) (mem : a∈rows) (cheap : allow (price es a)=true) :
    block es (ground es allow) a.tail.site=block es (ground es allow) a.head.site := by
  rcases NativeSubatomGateGeometry.physical es conn s j a mem with ⟨_,eq⟩|⟨i,id,inc⟩
  · rw [eq]
  · apply (connected ..).mpr
    refine .cons ⟨i,inc,?_⟩ (.nil _)
    rw [show (ground es allow).get i=allow ((es.get i).weight:Price) from Vector.getElem_map _ i.isLt]
    simpa only [price,id,Option.elim_some] using cheap

include down finite in
theorem row (a : Arc n m) (mem : a∈rows) (cheap : allow (price es a)=true) :
    key es conn s j allow (index a.tail)≤key es conn s j allow (index a.head) ∧
    (key es conn s j allow (index a.tail)=key es conn s j allow (index a.head) →
      name es conn s j allow (index a.tail)=name es conn s j allow (index a.head)) := by
  let x := index a.tail
  let y := index a.head
  let st := states es conn s j allow
  have f := advance es conn s j allow down finite a mem cheap false
  have g := advance es conn s j allow down finite a mem cheap true
  change (reset mac a=true ∨ (st x).incoming=true) → (st y).incoming=true at f
  change (reset mac a=true ∨ (st y).outgoing=true) → (st x).outgoing=true at g
  have orig (normal : reset mac a=false) : ∃i,(NativeSubatomGateRows.originals es conn s j).get i=a :=
    List.mem_iff_get.mp (show a∈NativeSubatomGateRows.ordinary es conn s j from List.mem_filter.mpr ⟨mem,by simp [normal]⟩)
  have standard (eq : st x=st y) (closed : (st x).opened=false) : reset mac a=false := by
    cases t : reset mac a with
    | false => rfl
    | true =>
      have one := f (.inl t)
      have two := g (.inl t)
      rw [←eq] at one
      simp [Status.opened,one,two] at closed
  have main := Status.sorted ((rank).get x).isLt ((rank).get y).isLt (fun h => f (.inr h)) (fun h => g (.inr h)) (by
    intro eq closed
    obtain ⟨i,found⟩ := orig (standard eq closed)
    change (rank).get (index a.tail)≤(rank).get (index a.head)
    simpa only [NativeSubatomGateRows.get,found] using NativeSubatomGateRows.sorted es conn s j i)
  refine ⟨main.1,?_⟩
  intro equal_
  obtain ⟨same,ord⟩ := main.2 equal_
  change (if (st x).opened then Sum.inl (block es (ground es allow) (decode x).site) else Sum.inr (block net (inside es conn s j allow) x))=
    (if (st y).opened then Sum.inl (block es (ground es allow) (decode y).site) else Sum.inr (block net (inside es conn s j allow) y))
  rw [←same]
  cases active : (st x).opened with
  | true =>
    simp only [↓reduceIte,Sum.inl.injEq,x,y,NativeWideBlocks.decode_index]
    exact namedPhysical es conn s j allow a mem cheap
  | false =>
    simp only [Bool.false_eq_true,↓reduceIte,Sum.inr.injEq]
    have ranksEq : (rank).get x=(rank).get y := Fin.ext (ord.resolve_left (by simp [active]))
    obtain ⟨i,found⟩ := orig (standard same active)
    apply (connected ..).mpr
    have l : ((net).get i).left=x := by rw [NativeSubatomGateRows.get,found]
    have r : ((net).get i).right=y := by rw [NativeSubatomGateRows.get,found]
    refine .cons ⟨i,⟨_,rfl,rfl,.inl ⟨l,r⟩⟩,?_⟩ (.nil _)
    rw [show (inside es conn s j allow).get i=_ from Vector.getElem_map _ i.isLt]
    apply Bool.and_eq_true_iff.mpr
    change allow (((net).get i).weight:Price)=true ∧ decide ((rank).get ((net).get i).left=(rank).get ((net).get i).right)=true
    rw [l,r,NativeSubatomGateRows.get,found]
    exact ⟨cheap,decide_eq_true ranksEq⟩

end UndirectedSSSP.NativeSubatomCutOrder
