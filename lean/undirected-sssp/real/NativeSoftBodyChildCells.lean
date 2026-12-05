import NativeCutTable
import NativeSoftBodyGrowingLifecycle
import NativeSoftBodyPriorityUpdates
import NativeSoftBodyOnlineOwner

/-! A local donor at a physical light separator has one resting heap or
one running two-batch cursor. All empty cells share a blank heap. A cell
owned by a different live occurrence retains the incoming price for later
delivery. Child-slot lists register each first occupation for one expiry. -/

noncomputable section
namespace UndirectedSSSP.NativeSoftBodyChildCells
open NativeDonorBank (Bin Local)
open NativeSoftBodyOnlineOwner (Target)
open NativeSoftBodyGrowingLifecycle (Cursor)
open NativeCuts (Cut)

structure Held (n : Nat) where
  target : Target
  cursor : Cursor n ℝ
  face : NativeCutTable.Face

structure Cell (n : Nat) where
  base : Bin n ℝ
  held : Option (Held n)

structure Born (n : Nat) where
  cell : Cell n
  move : Option (Target × Fin n × ℝ)
  work : Nat

def blank (n : Nat) : Bin n ℝ := ⟨HandledHeap.blank n ℝ,Vector.replicate n false,0,0⟩

def feed (c : Cell n) (x : Fin n) (z : ℝ) : Born n :=
  match c.held with
  | none =>
    match c.base.donor.key.get x with
    | none =>
      let bin := {c.base with donor:=HandledHeap.insert c.base.donor x z,count:=c.base.count+1}
      ⟨⟨bin,none⟩,none,2⟩
    | some _ =>
      let q := NativeSoftBodyPriorityUpdates.lower c.base x z
      ⟨⟨q.1,none⟩,none,2+q.2⟩
  | some a =>
    let out := if (a.cursor.session.opened.donor.key.get x).isSome then
      NativeSoftBodyGrowingLifecycle.lower a.cursor x z else NativeSoftBodyGrowingLifecycle.arrive a.cursor x z
    ⟨{c with held:=some ⟨a.target,out.state,a.face⟩},out.move.map (fun p => (a.target,p)),2⟩

def Valid (c : Cell n) := Local c.base ∧ ∀a,c.held=some a → NativeSoftBodyGrowingLifecycle.Valid c.base a.cursor

private theorem fresh (bin : Bin n ℝ) (ok : Local bin) (x : Fin n) (z : ℝ) (key : bin.donor.key.get x=none) :
    Local {bin with donor:=HandledHeap.insert bin.donor x z,count:=bin.count+1} := by
  have off : bin.donor.forest.live.get x=false := by
    cases alive : bin.donor.forest.live.get x with
    | false => rfl
    | true =>
      obtain ⟨_,stored⟩ := (ok.valid.keyLive x).mp alive
      rw [key] at stored;contradiction
  have away : x∉HandledHeap.liveSet bin.donor.forest := by simp [HandledHeap.liveSet,off]
  have all : HandledHeap.liveSet (HandledHeap.insert bin.donor x z).forest=insert x (HandledHeap.liveSet bin.donor.forest) := by
    let s : NativeSoftBodyOpenOccurrence.Session n ℝ := ⟨bin.count,fun _=>false,[],⟨bin.donor,bin.marks,[]⟩,[],0⟩
    exact NativeSoftBodyGrowingDonor.live_insert s x z
  exact ⟨HeapOfferReadiness.insert_invariant ok.valid x z off,ok.cert.insert x ok.valid.parents off,
    by change (HandledHeap.liveSet (HandledHeap.insert bin.donor x z).forest).card=bin.count+1
       rw [all,Finset.card_insert_of_notMem away,ok.count],ok.free⟩

theorem fed (c : Cell n) (ok : Valid c) (x : Fin n) (z : ℝ) : Valid (feed c x z).cell := by
  cases held : c.held with
  | none =>
    cases value : c.base.donor.key.get x with
    | none => exact ⟨by simpa only [feed,held,value] using fresh c.base ok.1 x z value,by simp [feed,held,value]⟩
    | some old => exact ⟨by simpa only [feed,held,value] using (NativeSoftBodyPriorityUpdates.lower_spec c.base ok.1 x z).1,
        by simp [feed,held,value]⟩
  | some a =>
    have active := ok.2 a held
    cases key : a.cursor.session.opened.donor.key.get x with
    | none =>
      simp only [feed,held,key,Option.isSome_none,Bool.false_eq_true,ite_false,Valid]
      exact ⟨ok.1,fun h hit => Option.some.inj hit ▸ NativeSoftBodyGrowingLifecycle.arrived c.base a.cursor active x z key⟩
    | some old =>
      simp only [feed,held,key,Option.isSome_some,ite_true,Valid]
      exact ⟨ok.1,fun h hit => Option.some.inj hit ▸ NativeSoftBodyGrowingLifecycle.lowered c.base a.cursor active x z⟩

structure Rack (n : Nat) where
  cells : Array (Option (Cell n))
  groups : Array (List Nat)
  zero : Bin n ℝ
  moves : List (Target × Fin n × ℝ)
  rejected : List (Nat × Fin n × ℝ)
  work : Nat
  visits : Nat
  badOwners : List Nat

def initial (n leaves base : Nat) : Rack n :=
  ⟨Array.replicate (2*(base+leaves)+2) none,#[[]],blank n,[],[],0,0,[]⟩

def reserve (r : Rack n) := {r with groups:=r.groups.push []}

def slot (spine : Nat) : Option Nat→Nat
  | none => 2*spine+1
  | some fork => 2*fork

def put (r : Rack n) (id i : Nat) (x : Fin n) (z : ℝ) : Rack n :=
  let refuse := {r with rejected:=(id,x,z)::r.rejected,visits:=r.visits+1}
  let apply_ := fun (source : Cell n) (groups : Array (List Nat)) =>
    let next := feed source x z
    {r with
      cells := r.cells.setIfInBounds i (some next.cell)
      groups := groups
      moves := next.move.elim r.moves (fun event=>event::r.moves)
      work := r.work+next.work
      visits := r.visits+1}
  match r.cells[i]? with
  | none => refuse
  | some (some old) => if old.base.parent=id then apply_ old r.groups else refuse
  | some none =>
    match r.groups[id]? with
    | none => refuse
    | some list => apply_ ⟨{r.zero with parent:=id},none⟩ (r.groups.setIfInBounds id (i::list))

theorem same_owner (r : Rack n) (id i : Nat) (x : Fin n) (z : ℝ) (c : Cell n)
    (stored : r.cells[i]?=some (some c)) (owned : c.base.parent=id) :
    let out := put r id i x z
    out.cells[i]?=some (some (feed c x z).cell) ∧ out.groups=r.groups ∧ out.visits=r.visits+1 := by
  have room := (Array.getElem?_eq_some_iff.mp stored).choose
  simp [put,stored,owned,Array.getElem?_setIfInBounds_self_of_lt room]

theorem collision (r : Rack n) (id i : Nat) (x : Fin n) (z : ℝ) (c : Cell n)
    (stored : r.cells[i]?=some (some c)) (apart : c.base.parent≠id) :
    (put r id i x z).rejected=(id,x,z)::r.rejected ∧ (put r id i x z).cells=r.cells := by
  simp [put,stored,apart]

end UndirectedSSSP.NativeSoftBodyChildCells
