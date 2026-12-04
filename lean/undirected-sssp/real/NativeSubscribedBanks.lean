import NativeCompressedHooks

/-! Sparse body subscriptions to a shared native root. Each certificate carries
its own compact donor bank. A real callback obtains its subscribed banks by one
Euler directory lookup and touches only their precompiled matched exits. -/

noncomputable section
namespace UndirectedSSSP.NativeSubscribedBanks

open HandledHeap (Site)
open NativeVirtualTree (View)
open NativeClockLCA (size offset)
open NativePassiveDeltas (leaves ordinal)
open NativeFrameRun (Snapshot)
open NativeCompressedHooks (Hook walk)
open NativeMatchedCallbacks (Static State)

structure Board (g : MarkTree.Tree ℝ) where
  tree : MarkTree.Tree ℝ
  tickets : Nat
  target : Site tickets → MarkTree.Site tree
  shared : Static g tickets
  state : State tickets (size tree)
  paid : NativeMatchedCost.Paid (NativeBodyDonors.initial (NativeCutPatches.index tree) target 0 (size tree) ℝ) state

def create (compare : DecidableLE ℝ) (oracle : NativeClockLCA.Index g) (addresses : Array Nat)
    (v : View g) (target : Site n → MarkTree.Site v.tree) (prices : Site n → Option ℝ) : Board g :=
  let idx := NativeCutPatches.index v.tree
  let localData := NativeMatchedCallbacks.prepare compare idx target
  let base := NativeMatchedCallbacks.start idx target localData (size v.tree)
  let shared : Static g n := ⟨compare,oracle,addresses,#[],Vector.ofFn (fun x => ordinal (v.site (target x)))⟩
  ⟨v.tree,n,target,shared,NativeMatchedCallbacks.seed base prices,NativeMatchedCost.registered idx target localData prices⟩

theorem create_empty (compare : DecidableLE ℝ) (oracle : NativeClockLCA.Index g) (addresses : Array Nat)
    (v : View g) (target : Site n → MarkTree.Site v.tree) (prices : Site n → Option ℝ) :
    (create compare oracle addresses v target prices).state.probes=0 := NativeMatchedCallbacks.seed_probes ..

def Board.sweep (board : Board g) (snap : Snapshot) (row : List Hook) : Board g :=
  let step := fun (s : State board.tickets (size board.tree)) (h : Hook) =>
    NativeMatchedCallbacks.sweepAt board.shared snap s h.group h.frame
  let holds := NativeMatchedCost.folds step (fun s h hpaid => NativeMatchedCost.swept board.shared snap s h.group h.frame hpaid)
    row board.state board.paid
  {board with state := row.foldl step board.state, paid := holds}

theorem Board.sweep_probes (board : Board g) (snap : Snapshot) (row : List Hook) :
    (board.sweep snap row).state.probes=board.state.probes+row.length := by
  have aux (s : State board.tickets (size board.tree)) (xs : List Hook) :
      (xs.foldl (fun b h => NativeMatchedCallbacks.sweepAt board.shared snap b h.group h.frame) s).probes=s.probes+xs.length := by
    induction xs generalizing s with
    | nil => simp
    | cons h xs ih => rw [List.foldl_cons,ih,NativeMatchedCallbacks.sweepAt_probes,List.length_cons]; omega
  exact aux _ _

/-- This bound holds at every interruption of the compact bank. -/
theorem Board.cost (board : Board g) :
    let s := board.state
    let n := board.tickets
    let l := (leaves board.tree).log2+1
    s.work+771*s.restore≤15*(n+s.probes)+23*(n*l)+1294*(n*(n.log2+4*l)) := by
  obtain ⟨events,_,work,restore,released,raw,actions⟩ := board.paid.1
  have bound := NativeBodyDonors.body (NativeCutPatches.index board.tree) board.target 0 events
  have exits := bound.1
  have total := bound.2.2
  rw [work,restore,raw,actions] at total
  rw [released] at exits
  have charges := board.paid.2
  omega

structure Registration (b : Nat) (g : MarkTree.Tree ℝ) where
  board : Site b
  origin : Fin (size g)
  row : List Hook

def sites : (g : MarkTree.Tree ℝ) → List (MarkTree.Site g)
  | .vertex m => [.vertex m]
  | .join l _ r => (sites l).map MarkTree.Site.left++(sites r).map MarkTree.Site.right

theorem sites_count (g : MarkTree.Tree ℝ) : (sites g).length=leaves g := by
  induction g with
  | vertex => rfl
  | join _ _ _ il ir => simp [sites,leaves,il,ir]

def registrations (slot : Site b) (v : View g) : List (Registration b g) :=
  (sites v.tree).map fun x => ⟨slot,⟨offset (v.site x),NativeClockLCA.offset_lt _⟩,walk v x 0 0 0⟩

def mass (entries : List (Registration b g)) := (entries.map (fun e => e.row.length)).sum

theorem registrations_mass (slot : Site b) (v : View g) :
    mass (registrations slot v)≤leaves v.tree*(leaves v.tree).log2 := by
  have aux (xs : List (MarkTree.Site v.tree)) :
      (xs.map (fun x => (walk v x 0 0 0).length)).sum≤xs.length*(leaves v.tree).log2 := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,Nat.one_mul]
      have := NativeCompressedHooks.row_length v x 0 0 0
      omega
  simpa [mass,registrations,List.map_map,Function.comp_def,sites_count] using aux (sites v.tree)

def directory (es : List (Registration b g)) := BusinessIndex.bucketed (fun e : Registration b g => some e.origin) es

def read (index : Vector (List (Registration b g)) (size g)) (at_ : Nat) : List (Registration b g) :=
  if within : at_<size g then index.get ⟨at_,within⟩ else []

theorem read_exact (es : List (Registration b g)) (at_ : Nat) :
    read (directory es) at_=es.filter (fun e => decide (e.origin.val=at_)) := by
  by_cases fits : at_<size g
  · simp [read,fits,directory,BusinessIndex.bucketed_at,Fin.ext_iff]
  · rw [read,dite_eq_right fits]
    symm
    apply List.filter_eq_nil_iff.mpr
    intro e _
    simp only [decide_eq_true_eq]
    intro same
    exact fits (same ▸ e.origin.isLt)

def send (snap : Snapshot) (bank : Vector (Board g) b) (e : Registration b g) : Vector (Board g) b :=
  bank.set e.board (bank.get e.board |>.sweep snap e.row)

def count (bank : Vector (Board g) b) := ∑ i : Site b, (bank.get i).state.probes

theorem sent (snap : Snapshot) (bank : Vector (Board g) b) (e : Registration b g) :
    count (send snap bank e)=count bank+e.row.length := by
  let old (i : Site b) := (bank.get i).state.probes
  let now (i : Site b) := ((send snap bank e).get i).state.probes
  have same : now e.board=old e.board+e.row.length := by
    have entry := Vector.getElem_set_self (xs := bank) (x := (bank.get e.board).sweep snap e.row) e.board.isLt
    exact (congrArg (fun a : Board g => a.state.probes) entry).trans (Board.sweep_probes ..)
  have rest : ∑ i ∈ Finset.univ.erase e.board, now i=∑ i ∈ Finset.univ.erase e.board, old i := by
    apply Finset.sum_congr rfl
    intro i mem
    have neq := (Finset.mem_erase.mp mem).1
    have eq := Vector.getElem_set_ne (xs := bank) (x := (bank.get e.board).sweep snap e.row) e.board.isLt i.isLt
      (fun h => neq (Fin.ext h.symm))
    exact congrArg (fun a : Board g => a.state.probes) eq
  have past := Finset.sum_erase_add (s:=Finset.univ) old (Finset.mem_univ e.board)
  have last := Finset.sum_erase_add (s:=Finset.univ) now (Finset.mem_univ e.board)
  change (∑ i, now i)=(∑ i, old i)+e.row.length
  omega

def dispatch (index : Vector (List (Registration b g)) (size g)) (bank : Vector (Board g) b) (snap : Snapshot) :=
  (read index snap.address).foldl (send snap) bank

theorem dispatched (index : Vector (List (Registration b g)) (size g)) (bank : Vector (Board g) b) (snap : Snapshot) :
    count (dispatch index bank snap)=count bank+mass (read index snap.address) := by
  have each (es : List (Registration b g)) (s : Vector (Board g) b) :
      count (es.foldl (send snap) s)=count s+mass es := by
    induction es generalizing s with
    | nil => simp [mass]
    | cons e rest ih => rw [List.foldl_cons,ih,sent]; simp [mass]; omega
  exact each _ _

end UndirectedSSSP.NativeSubscribedBanks
