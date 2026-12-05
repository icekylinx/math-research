import NativeSoftBodyLocalVisit

/-! One direct body slot holds the true local ticket count and its own
spine width. All callbacks and all root-ending drains share the same global
raw carry. Updating a local bank changes only the selected body slot. -/

noncomputable section
namespace UndirectedSSSP.NativeSoftBodyLocalPool
open NativeSoftBodyLocalTemplates (Body)
open NativeSoftBodyLocalVisit (Bank)
open NativeSoftBodyFrontierTransaction (Carry Valid)
open NativeSoftBodyHomeCoverage (Past)
open NativeDonorBank (set read_set)
open IndexedPassiveRetirement (Addressing)
open ClosedPhysicalRoot (Book)

abbrev AtSize (n : Nat) (p : Nat × Nat) := Bank n p.1 p.2

structure Entry (n : Nat) where
  dimensions : Nat × Nat
  bank : AtSize n dimensions

def dimensions (plans : Vector (Body n g) b) (j : Fin b) :=
  let r := plans.get j
  (r.global.size,r.plan.spine.width)

structure Rows (n : Nat) (sizes : Fin b→Nat × Nat) where
  entries : Vector (Entry n) b
  sized : ∀j,(entries.get j).dimensions=sizes j

variable {sizes : Fin b→Nat × Nat}

def Rows.get (rows : Rows n sizes) (j : Fin b) : AtSize n (sizes j) :=
  (rows.sized j) ▸ (rows.entries.get j).bank

def Rows.set (rows : Rows n sizes) (j : Fin b) (q : AtSize n (sizes j)) : Rows n sizes :=
  let changed := NativeDonorBank.set rows.entries j ⟨sizes j,q⟩
  ⟨changed,fun k => by
    dsimp only [changed]
    rw [read_set]
    by_cases eq : k=j
    · subst k;simp
    · simpa only [ite_eq_right eq] using rows.sized k⟩

private theorem project (a e : Entry n) (eq : a=e) (u : a.dimensions=s) (v : e.dimensions=s) :
    (u ▸ a.bank : AtSize n s)=(v ▸ e.bank : AtSize n s) := by subst e;rfl

theorem selected (rows : Rows n sizes) (j : Fin b) (q : AtSize n (sizes j)) : (rows.set j q).get j=q := by
  apply project ((rows.set j q).entries.get j) ⟨sizes j,q⟩ _ ((rows.set j q).sized j) rfl
  change (set rows.entries j (⟨sizes j,q⟩ : Entry n)).get j=_
  rw [read_set,ite_eq_left rfl]

theorem away (rows : Rows n sizes) (j k : Fin b) (q : AtSize n (sizes j)) (apart : k≠j) :
    (rows.set j q).get k=rows.get k := by
  apply project _ _ _ ((rows.set j q).sized k) (rows.sized k)
  change (set rows.entries j (⟨sizes j,q⟩ : Entry n)).get k=_
  rw [read_set,ite_eq_right apart]

def Rows.build (sizes : Fin b→Nat × Nat) (make : (j : Fin b)→AtSize n (sizes j)) : Rows n sizes :=
  let cells := Vector.ofFn fun j => (⟨sizes j,make j⟩ : Entry n)
  ⟨cells,fun j => congrArg Entry.dimensions (Vector.getElem_ofFn j.isLt)⟩

theorem installed (make : (j : Fin b)→AtSize n (sizes j)) (j : Fin b) :
    (Rows.build sizes make).get j=make j := by
  apply project _ ⟨sizes j,make j⟩ _ ((Rows.build sizes make).sized j) rfl
  exact Vector.getElem_ofFn j.isLt

structure Pool (n : Nat) (sizes : Fin b→Nat × Nat) where
  rows : Rows n sizes
  current : Carry n b
  journalReads : Nat
  lookups : Nat
  writes : Nat
  rowReads : Nat
  noRowScan : rowReads=0

def start (plans : Vector (Body n g) b) (depths : Vector (List Nat) b) (s : Carry n b) : Pool n (dimensions plans) :=
  ⟨Rows.build _ (fun j => NativeSoftBodyLocalVisit.initial (plans.get j) (depths.get j) s),s,0,0,0,0,rfl⟩

variable {A T : Type} [DecidableEq T] (addr : Addressing T n) (owner : Fin n→Option (Fin b)) (home : Fin n→Nat)
variable (degree : T→Nat) (registered : List T) (root : Nat)

structure Good (book : Book A T) (s : Carry n b) : Prop where
  valid : Valid addr owner home degree book s
  current : Past addr owner home registered (root+1) s
  parked : NativeSoftBodyParkedGuard.Parked s

def context (sizes : Fin b→Nat × Nat) : NativeCappedAuxSweep.Context (NativeCappedAuxSweep.Log A T g) (Pool n sizes) :=
  ⟨fun _ => True,fun k s => Good addr owner home degree registered root k.2 s.current⟩

theorem noted (book : Book A T) (s : Carry n b) (ok : Good addr owner home degree registered root book s) (x : Fin n) :
    Good addr owner home degree registered root book (NativeSoftBodyGrowingDelivery.note owner s x) := by
  have kept := (NativeSoftBodyHomeNative.lifetime addr owner home degree book registered root).note_ s
    ⟨ok.valid,ok.current,ok.parked⟩ x
  exact ⟨kept.1,kept.2.1,kept.2.2⟩

def raw (s : Pool n sizes) (c : Carry n b) (reads journal : Nat) (zero : reads=0) : Pool n sizes :=
  ⟨s.rows,c,s.journalReads+journal,s.lookups+1,s.writes,s.rowReads+reads,by rw [s.noRowScan,zero]⟩

def record (s : Pool n sizes) (j : Fin b) (q : AtSize n (sizes j)) (c : Carry n b) (reads journal : Nat) (zero : reads=0) : Pool n sizes :=
  ⟨s.rows.set j q,c,s.journalReads+journal,s.lookups+1,s.writes+1,s.rowReads+reads,by rw [s.noRowScan,zero]⟩

end UndirectedSSSP.NativeSoftBodyLocalPool
