import NativeCompactRosters

/-! Section 9.4 donor work summed over the real occupied pairs of one native
root. All pair states evolve within one physical traversal and retain their
original compact sizes. -/

noncomputable section
namespace UndirectedSSSP.NativeSparseJobCost

open scoped NNReal
open NativeCompactRosters (Part Active)
open NativeSubscribedBanks (Board Registration count)
open NativePassiveDeltas (leaves)
open NativeFrameRun (Snapshot)
open BodyRootVolume (RoleId)
open NativeRootForest (Job)
open Accounting (bits)

local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock

private def shape (s : Vector (Board tree) b) (i : Fin b) := ((s.get i).tickets,(s.get i).tree)

private theorem send_shape (snap : Snapshot) (s : Vector (Board tree) b) (e : Registration b tree) :
    shape (NativeSubscribedBanks.send snap s e)=shape s := by
  funext i
  by_cases same : i=e.board
  · subst i
    have eq := Vector.getElem_set_self (xs := s) (x := (s.get e.board).sweep snap e.row) e.board.isLt
    have hit : (NativeSubscribedBanks.send snap s e).get e.board=(s.get e.board).sweep snap e.row := eq
    change (((NativeSubscribedBanks.send snap s e).get e.board).tickets,((NativeSubscribedBanks.send snap s e).get e.board).tree)=_
    rw [hit]
    rfl
  · have eq := Vector.getElem_set_ne (xs := s) (x := (s.get e.board).sweep snap e.row) e.board.isLt i.isLt
      (fun h => same (Fin.ext h.symm))
    exact congrArg (fun a : Board tree => (a.tickets,a.tree)) eq

private theorem dispatch_shape (dir : Vector (List (Registration b tree)) (NativeClockLCA.size tree))
    (s : Vector (Board tree) b) (snap : Snapshot) : shape (NativeSubscribedBanks.dispatch dir s snap)=shape s := by
  have aux (xs : List (Registration b tree)) (s : Vector (Board tree) b) :
      shape (xs.foldl (NativeSubscribedBanks.send snap) s)=shape s := by
    induction xs generalizing s with
    | nil => rfl
    | cons e _ ih => exact (ih _).trans (send_shape ..)
  exact aux _ _

variable {A T V Id : Type*} [DecidableEq A] [DecidableEq T] {nv c nb r : Nat}
variable {g : OriginalOutput.Graph V ℝ≥0 Id} {point : T → V}

private theorem run_shape (rows : PhysicalBusiness.GraphRows g point) (j : Job A T) (book : ClosedPhysicalRoot.Book A T)
    (es : List (Registration b j.tree)) (s : Vector (Board j.tree) b) :
    shape (NativeSubscriptionVolume.run rows j book es s).acc=shape s := by
  unfold NativeSubscriptionVolume.run
  rw [NativeFrameFold.exact]
  exact NativeMatchedCost.folds (NativeSubscribedBanks.dispatch (NativeSubscribedBanks.directory es))
    (fun s snap eq => (dispatch_shape _ s snap).trans eq) _ s rfl

private theorem uniform (board : Board tree) (cap : Nat) (tickets : board.tickets≤cap) (sites : leaves board.tree≤cap) :
    board.state.work+771*board.state.restore ≤ 15*board.state.probes+6508*(board.tickets*bits cap) := by
  let n := board.tickets
  let h := (leaves board.tree).log2+1
  let d := bits cap
  have hl : h≤d := LocalCosts.bits_mono sites
  have tl := LocalCosts.bits_mono tickets
  have tl' : n.log2≤d := by change n.log2+1≤d at tl; omega
  have pos : 1≤d := Accounting.bits_pos _
  have basic : n≤n*d := by simpa using Nat.mul_le_mul_left n pos
  have light := Nat.mul_le_mul_left n hl
  have depth : n.log2+4*h≤5*d := by omega
  have depth' := Nat.mul_le_mul_left n depth
  have depth'' : n*(5*d)=5*(n*d) := by ring
  rw [depth''] at depth'
  have total := board.cost
  change board.state.work+771*board.state.restore≤15*(n+board.state.probes)+23*(n*h)+1294*(n*(n.log2+4*h)) at total
  change board.state.work+771*board.state.restore≤15*board.state.probes+6508*(n*d)
  omega

/-- Prepared boards use only the current root's share of the sparse volume. -/
def run (compare : DecidableLE ℝ) (decode : RoleId nv c → T) (rows : PhysicalBusiness.GraphRows g point)
    (job : Job A T) (book : ClosedPhysicalRoot.Book A T) (parts : List (Part nv c nb r)) :=
  let setup := NativeCompactRosters.setup compare decode job book parts
  let hooks := NativeSubscriptionVolume.allRows (fun i => (setup.get i).view)
  NativeSubscriptionVolume.run rows job book hooks (setup.map Active.bank)

def work (s : Vector (Board tree) b) := ∑ i : Fin b, ((s.get i).state.work+771*(s.get i).state.restore)

def volume (parts : List (Part nv c nb r)) := (parts.map (fun p => p.members.length)).sum

private theorem volume_eq (parts : List (Part nv c nb r)) :
    (∑ i : Fin parts.length, (parts.get i).members.length)=volume parts := by
  let f (i : Fin parts.length) := (parts.get i).members.length
  have eq : ((List.finRange parts.length).map f).sum=∑ i,f i := by
    rw [←List.sum_toFinset _ (List.nodup_finRange parts.length), List.toFinset_finRange]
  change (∑ i,f i)=_
  rw [←eq,List.finRange,List.map_ofFn]
  exact congrArg List.sum (List.ofFn_getElem_eq_map parts (fun p => p.members.length))

/-- The only external numerical argument is a common pair size. The next stage
obtains it from the real body partition, independently of which pairs open. -/
theorem bounded (compare : DecidableLE ℝ) (decode : RoleId nv c → T) (rows : PhysicalBusiness.GraphRows g point)
    (job : Job A T) (book : ClosedPhysicalRoot.Book A T) (parts : List (Part nv c nb r))
    (cap : Nat) (fits : ∀ p∈parts, p.members.length≤cap) :
    let out := run compare decode rows job book parts
    out.state=(job.run rows book).result.1 ∧ work out.acc≤6523*(volume parts*bits cap) := by
  let pack := NativeCompactRosters.setup compare decode job book parts
  let views := fun i => (pack.get i).view
  let bank := pack.map Active.bank
  let es := NativeSubscriptionVolume.allRows views
  let out := NativeSubscriptionVolume.run rows job book es bank
  let n (i : Fin parts.length) := (parts.get i).members.length
  let d := bits cap
  have prepared := NativeCompactRosters.prepared compare decode job book parts
  have getBank (i : Fin parts.length) : bank.get i=(pack.get i).bank := by simp [bank,Vector.get]
  have leaf (i : Fin parts.length) : leaves (views i).tree≤n i := by
    dsimp only [views]; rw [(prepared i).1]; exact NativeCompactRosters.view_size ..
  have capacity (i : Fin parts.length) : n i≤cap := fits _ (List.get_mem parts i)
  have zero : count bank=0 := by
    apply Finset.sum_eq_zero
    intro i _
    rw [getBank]; exact (prepared i).2.2.2
  have probes := NativeSubscriptionVolume.across_bodies rows job book views bank
  rw [zero,Nat.zero_add] at probes
  have perHook (i : Fin parts.length) : leaves (views i).tree*(leaves (views i).tree).log2≤n i*d := by
    have h := LocalCosts.bits_mono ((leaf i).trans (capacity i))
    change (leaves (views i).tree).log2+1≤d at h
    exact Nat.mul_le_mul (leaf i) (by omega)
  have total := (Finset.sum_le_sum (fun i (_ : i∈(Finset.univ : Finset (Fin parts.length))) => perHook i))
  rw [←Finset.sum_mul,show (∑ i,n i)=volume parts from volume_eq parts] at total
  have metered : count out.acc≤volume parts*d := probes.trans total
  have stable := run_shape rows job book es bank
  have unchanged (i : Fin parts.length) : (out.acc.get i).tickets=n i ∧ (out.acc.get i).tree=(views i).tree := by
    have before := congrFun stable i
    change ((out.acc.get i).tickets,(out.acc.get i).tree)=((bank.get i).tickets,(bank.get i).tree) at before
    rw [getBank] at before
    exact ⟨(congrArg Prod.fst before).trans (prepared i).2.2.1,(congrArg Prod.snd before).trans (prepared i).2.1⟩
  have each (i : Fin parts.length) : (out.acc.get i).state.work+771*(out.acc.get i).state.restore ≤
      15*(out.acc.get i).state.probes+6508*(n i*d) := by
    obtain ⟨t,s⟩ := unchanged i
    have h := uniform (out.acc.get i) cap (t ▸ capacity i) (s ▸ (leaf i).trans (capacity i))
    simpa only [t] using h
  have sum := Finset.sum_le_sum (fun i (_ : i∈(Finset.univ : Finset (Fin parts.length))) => each i)
  have rhs : (∑ i, (15*(out.acc.get i).state.probes+6508*(n i*d)))=15*count out.acc+6508*(volume parts*d) := by
    rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,←Finset.sum_mul,show (∑ i,n i)=volume parts from volume_eq parts]
    rfl
  rw [rhs] at sum
  change work out.acc≤15*count out.acc+6508*(volume parts*d) at sum
  exact ⟨(NativeSubscriptionVolume.actual rows job book es bank).1,by change work out.acc≤6523*(volume parts*d); omega⟩

end UndirectedSSSP.NativeSparseJobCost
