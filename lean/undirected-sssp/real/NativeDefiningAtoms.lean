import NativeAtomPorts
import NativePlanningMetric

/-! Build one local atom from an actual retained threshold merge tree.
Only its own named leaves and spanning links enter its numbering. The
reverse rank table admits reusable storage and real row IDs survive
restriction to a local roster. -/

noncomputable section

namespace UndirectedSSSP.NativeDefiningAtoms

open scoped NNReal
open NativeMergeHierarchy (Tree Link)
open NativeLocalCenters (Occurrence Defining)
open NativeAtomPorts (Atom StubArc)
open NativeRoles (Address)
open NativeSelectedPaths (graph)
open OriginalOutput (OriginalWalk)
open Bottleneck (Path)

variable {N : Nat} {I W : Type*}

private theorem nonempty (t : Tree N I W) : 0<t.leaves.length := by
  induction t with
  | leaf x => exact Nat.zero_lt_one
  | join l e r il ir => simp only [Tree.leaves,List.length_append]; omega

private def record (names : Vector (Fin N) q) (ranks : Vector Nat N) (i : Fin q) :=
  ranks.set (names.get i).val i.val (names.get i).isLt

private theorem record_get (names : Vector (Fin N) q) (ranks : Vector Nat N) (i : Fin q) (x : Fin N) :
    (record names ranks i).get x = if names.get i=x then i.val else ranks.get x := by
  change (ranks.set (names.get i).val i.val (names.get i).isLt)[x.val]=_
  simp only [Vector.getElem_set,Fin.val_inj]
  rfl

structure Roster (N : Nat) where
  count : Nat
  positive : 0<count
  names : Vector (Fin N) count
  ranks : Vector Nat N
  inverse : ∀ i, ranks.get (names.get i)=i.val

def Roster.index (r : Roster N) (x : Fin N) : Fin r.count :=
  ⟨min (r.ranks.get x) (r.count-1),by have := r.positive; omega⟩

theorem Roster.index_name (r : Roster N) (i : Fin r.count) : r.index (r.names.get i)=i := by
  apply Fin.ext
  simp only [Roster.index,r.inverse]
  omega

private theorem filled (names : Vector (Fin N) q) (injective : Function.Injective names.get) (scratch : Vector Nat N)
    (i : Fin q) : ((List.finRange q).foldl (record names) scratch).get (names.get i)=i.val := by
  have go (xs : List (Fin q)) (start : Vector Nat N) (seen : i∈xs ∨ start.get (names.get i)=i.val) :
      (xs.foldl (record names) start).get (names.get i)=i.val := by
    induction xs generalizing start with
    | nil => simpa using seen
    | cons j rest ih =>
      apply ih
      by_cases same : names.get j=names.get i
      · exact .inr (by rw [record_get,ite_eq_left same,injective same])
      · rw [record_get,ite_eq_right same]
        rcases seen with h | eq
        · exact .inl ((List.mem_cons.mp h).resolve_left (fun e => same (congrArg names.get e.symm)))
        · exact .inr eq
  exact go _ _ (.inl (List.mem_finRange i))

/-- The scratch array need not be cleared between roots. Duplicate checks
on the finite input roster certify the overwrite at each real member. -/
def roster (t : Tree N I W) (unique : t.leaves.Nodup) (scratch : Vector Nat N) : Roster N :=
  let ns : Vector (Fin N) t.leaves.length := ⟨t.leaves.toArray,List.size_toArray⟩
  have read (i : Fin t.leaves.length) : ns.get i=t.leaves.get i := List.getElem_toArray _
  have inj : Function.Injective ns.get := fun i j eq =>
    unique.get_inj_iff.mp ((read i).symm.trans (eq.trans (read j)))
  ⟨_,nonempty t,ns,(List.finRange _).foldl (record ns) scratch,filled ns inj scratch⟩

theorem roster_read (t : Tree N I W) (unique : t.leaves.Nodup) (scratch : Vector Nat N) (i : Fin t.leaves.length) :
    ((roster t unique scratch).names.get i) = t.leaves.get i := List.getElem_toArray _

theorem of_mem (t : Tree N I W) (unique : t.leaves.Nodup) (scratch : Vector Nat N) {x : Fin N} (mem : x∈t.leaves) :
    let r := roster t unique scratch
    r.names.get (r.index x)=x := by
  obtain ⟨j,hit⟩ := List.mem_iff_get.1 mem
  have seen := (roster_read t unique scratch j).trans hit
  rw [← seen]
  exact congrArg (roster t unique scratch).names.get ((roster t unique scratch).index_name j)

def Roster.first (r : Roster N) : Fin N := r.names.get ⟨0,r.positive⟩

theorem first_mem (t : Tree N I W) (unique : t.leaves.Nodup) (scratch : Vector Nat N) :
    (roster t unique scratch).first ∈ t.leaves := by
  let i : Fin t.leaves.length := ⟨0,nonempty t⟩
  have read := roster_read t unique scratch i
  exact (List.mem_iff_get.2 ⟨i,read.symm⟩ : (roster t unique scratch).names.get i∈t.leaves)

def Arc (t : Tree N I W) (x y : Fin N) : Prop :=
  ∃ e∈t.links, (e.tail=x ∧ e.head=y) ∨ (e.tail=y ∧ e.head=x)

private theorem endpoints (t : Tree N I W) (joined : t.Joined) {e : Link N I W} (mem : e∈t.links) :
    e.tail∈t.leaves ∧ e.head∈t.leaves := by
  induction t with
  | leaf => contradiction
  | join l d r il ir =>
    obtain ⟨left,right,jl,jr⟩ := joined
    rcases List.mem_cons.1 mem with rfl | old
    · exact ⟨List.mem_append_left _ left,List.mem_append_right _ right⟩
    · rcases List.mem_append.1 old with ln | rn
      · obtain ⟨a,b⟩ := il jl ln
        exact ⟨List.mem_append_left _ a,List.mem_append_left _ b⟩
      · obtain ⟨a,b⟩ := ir jr rn
        exact ⟨List.mem_append_right _ a,List.mem_append_right _ b⟩

theorem connected (t : Tree N I W) (joined : t.Joined) {x y : Fin N} (a : x∈t.leaves) (b : y∈t.leaves) :
    Path (Arc t) x y := by
  induction t generalizing x y with
  | leaf z =>
    obtain rfl := List.mem_singleton.mp a
    obtain rfl := List.mem_singleton.mp b
    exact .nil _
  | join l e r il ir =>
    obtain ⟨left,right,jl,jr⟩ := joined
    have liftL {u v} (p : Path (Arc l) u v) : Path (Arc (l.join e r)) u v := by
      apply p.mono
      rintro u v ⟨f,inL,ends⟩
      exact ⟨f,List.mem_cons_of_mem _ (List.mem_append_left _ inL),ends⟩
    have liftR {u v} (p : Path (Arc r) u v) : Path (Arc (l.join e r)) u v := by
      apply p.mono
      rintro u v ⟨f,inR,ends⟩
      exact ⟨f,List.mem_cons_of_mem _ (List.mem_append_right _ inR),ends⟩
    rcases List.mem_append.1 a with xin | xin <;> rcases List.mem_append.1 b with yin | yin
    · exact liftL (il jl xin yin)
    · exact (liftL (il jl xin left)).append (.cons ⟨e,List.mem_cons_self,.inl ⟨rfl,rfl⟩⟩ (liftR (ir jr right yin)))
    · exact (liftR (ir jr xin right)).append (.cons ⟨e,List.mem_cons_self,.inr ⟨rfl,rfl⟩⟩ (liftL (il jl left yin)))
    · exact liftR (ir jr xin yin)

variable {n m k : Nat} {s : Fin n} {es : OriginalMarks.Original n m} {p : OriginalMarks.Prepared es s k}
    {g : HardeningPipeline.Geometry es p} {role : Fin N → Address n} {K factor : ℝ≥0}

/-- A sparse numbered batch is restricted by two round-trip array reads.
A stale workspace value from another atom cannot pass these tests. -/
def restrict (r : Roster N) (e : Occurrence g role factor) : Option (Occurrence g (role ∘ r.names.get) factor) :=
  let x := r.index e.fromPort
  let y := r.index e.toPort
  if inside : r.names.get x=e.fromPort ∧ r.names.get y=e.toPort then
    some ⟨x,y,e.demand,e.generated,(congrArg role inside.1).trans e.fromRole,(congrArg role inside.2).trans e.toRole⟩
  else none

theorem restrict_exact (r : Roster N) (e : Occurrence g role factor) :
    (restrict r e).isSome=true ↔ (∃ x, r.names.get x=e.fromPort) ∧ (∃ y, r.names.get y=e.toPort) := by
  unfold restrict
  dsimp only
  split
  · rename_i hit
    exact ⟨fun _ => ⟨⟨_,hit.1⟩,⟨_,hit.2⟩⟩,fun _ => rfl⟩
  · rename_i absent
    constructor
    · simp
    · rintro ⟨⟨x,xp⟩,⟨y,yp⟩⟩
      exact (absent ⟨by rw [← xp,r.index_name],by rw [←yp,r.index_name]⟩).elim

variable (t : Tree N I W) (joined : t.Joined) (unique : t.leaves.Nodup) (scratch : Vector Nat N)
variable (charge : Link N I W → ℝ≥0)
variable (cert : ∀ e∈t.links, ∃ w, OriginalWalk (graph es)
    ((NativeRoles.table g).get (role e.tail).site).host ((NativeRoles.table g).get (role e.head).site).host w ∧ w≤K*charge e)

include joined in
def stub (e : {e // e ∈ t.links}) : Defining g (role ∘ (roster t unique scratch).names.get) K := by
  obtain ⟨x,y⟩ := endpoints t joined e.property
  refine ⟨(roster t unique scratch).index e.val.tail,(roster t unique scratch).index e.val.head,charge e.val,?_⟩
  have a := of_mem t unique scratch x
  have b := of_mem t unique scratch y
  simpa only [NativeLocalCenters.site,NativeLocalCenters.stub,Function.comp_apply,a,b] using cert e.val e.property

def stubs := t.links.attach.map (stub t joined unique scratch charge cert)

private theorem spanning (i j : Fin t.leaves.length) :
    Path (StubArc (stubs t joined unique scratch charge cert)) i j := by
  let r := roster t unique scratch
  have inTree (v : Fin t.leaves.length) : r.names.get v∈t.leaves :=
    roster_read t unique scratch v ▸ List.get_mem t.leaves v
  have mapped {x y : Fin N} (path : Path (Arc t) x y) :
      Path (StubArc (stubs t joined unique scratch charge cert)) (r.index x) (r.index y) := by
    induction path with
    | nil => exact .nil _
    | cons edge _ ih =>
      obtain ⟨e,mem,ways⟩ := edge
      let d := stub t joined unique scratch charge cert ⟨e,mem⟩
      have listed : d∈stubs t joined unique scratch charge cert :=
        List.mem_map.mpr ⟨⟨e,mem⟩,List.mem_attach ..,rfl⟩
      apply Path.cons _ ih
      refine ⟨d,listed,?_⟩
      rcases ways with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact .inl ⟨rfl,rfl⟩
      · exact .inr ⟨rfl,rfl⟩
  have result := mapped (connected t joined (inTree i) (inTree j))
  have left : r.index (r.names.get i)=i := r.index_name i
  have right : r.index (r.names.get j)=j := r.index_name j
  exact left ▸ right ▸ result

def compile (batch : List (Occurrence g role factor)) :
    Atom g (role ∘ (roster t unique scratch).names.get) K factor :=
  ⟨batch.filterMap (restrict _),stubs t joined unique scratch charge cert,
    ⟨0,nonempty t⟩,spanning t joined unique scratch charge cert _⟩

theorem covered (batch : List (Occurrence g role factor)) {e : Occurrence g role factor}
    (present : e∈batch) (inside : e.fromPort∈t.leaves ∧ e.toPort∈t.leaves) :
    let tnames := roster t unique scratch
    ∃ f∈(compile t joined unique scratch charge cert batch).rows,
      f.demand=e.demand ∧ tnames.names.get f.fromPort=e.fromPort ∧ tnames.names.get f.toPort=e.toPort := by
  let nr := roster t unique scratch
  have left := of_mem t unique scratch inside.1
  have right := of_mem t unique scratch inside.2
  let f : Occurrence g (role ∘ nr.names.get) factor :=
    ⟨nr.index e.fromPort,nr.index e.toPort,e.demand,e.generated,(congrArg role left).trans e.fromRole,(congrArg role right).trans e.toRole⟩
  have extracted : restrict nr e=some f := dite_eq_left (And.intro left right)
  exact ⟨f,List.mem_filterMap.2 ⟨e,present,extracted⟩,rfl,left,right⟩

theorem sizes (batch : List (Occurrence g role factor)) :
    let atom := compile t joined unique scratch charge cert batch
    atom.rows.length ≤ batch.length ∧ atom.stubs.length=t.links.length :=
  ⟨List.length_filterMap_le ..,by simp [compile,stubs]⟩

end UndirectedSSSP.NativeDefiningAtoms
