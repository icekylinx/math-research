import NativeLargeMailbox

/-! Maintain the cheapest actual envelope of every large-shell mailbox.
A parent tests one indexed price; posting and clearing retain the exact
minimum even when a freshly emitted row returns to the active owner. -/
noncomputable section
namespace UndirectedSSSP.NativeLargeMailboxFloors
open scoped NNReal
open NativeOrdinaryWorldBanks (Pages pages)
open NativeLargeExteriorReceipts (Deposit)
open NativeLargePivots (Stage)
open OriginalSSSP (Edges)
open TruncatedPrim (Connected)

abbrev Floors (k : Nat) := Pages (fun _ : Fin k => Option ℝ≥0)

def insert (price : ℝ≥0) : Option ℝ≥0 → Option ℝ≥0
  | none => some price
  | some old => some (min price old)

def best {α : Type} (price : α→ℝ≥0) : List α→Option ℝ≥0
  | [] => none
  | d::ds => insert (price d) (best price ds)

def put {k : Nat} {D : Type} (who : D→Fin k) (price : D→ℝ≥0) (d : D) (table : Floors k) :=
  let i := who d
  table.write i (insert (price d) (table.read i))

def post {k : Nat} {D : Type} (who : D→Fin k) (price : D→ℝ≥0) (ds : List D) (table : Floors k) :=
  ds.foldl (fun current d => put who price d current) table

variable {n m j : Nat} {es : Edges n m} {conn : Connected (OriginalLocal.tagged es)} {s : Fin n}
variable (p : Stage es conn s j) (pos : ∀i,0<(es.get i).weight)
variable (out : NativeSmallBranchInput.Result (NativeAuxiliaryForest.input p pos))
set_option quotPrecheck false
local notation "D" => Deposit es s
local notation "B" => NativeLargeMailbox.Bank p pos out
local notation "who" => fun d : D => NativeLargeInternalRows.owner p pos out (NativeWideBlocks.index d.head)
local notation "cost" => fun d : D => d.cost

def Exact (table : Floors (4*n)) (mail : B) : Prop :=
  ∀i,table.read i=best (fun d => d.val.cost) (mail.read i)

theorem empty : Exact p pos out (pages (fun _ => none)) (NativeLargeMailbox.empty p pos out) := by
  intro i
  simp only [NativeLargeMailbox.empty,NativeOrdinaryWorldBanks.prepared,best]

theorem cleared {table : Floors (4*n)} {mail : B} (ok : Exact p pos out table mail) (r : Fin (4*n)) :
    Exact p pos out (table.write r none) (mail.write r []) := by
  intro i
  by_cases same : r=i
  · subst i
    simp only [NativeOrdinaryWorldBanks.written,best]
  · simp only [NativeOrdinaryWorldBanks.other _ _ _ _ same]
    exact ok i

theorem put_exact {table : Floors (4*n)} {mail : B} (ok : Exact p pos out table mail) (d : D) :
    Exact p pos out (put who cost d table) (NativeLargeMailbox.put p pos out d mail) := by
  intro i
  by_cases same : who d=i
  · subst i
    simp only [put,NativeLargeMailbox.put,NativeOrdinaryWorldBanks.written,best,ok]
  · simp only [put,NativeLargeMailbox.put,NativeOrdinaryWorldBanks.other _ _ _ _ same]
    exact ok i

theorem posted {table : Floors (4*n)} {mail : B} (ok : Exact p pos out table mail) (ds : List D) :
    Exact p pos out (post who cost ds table) (NativeLargeMailbox.post p pos out ds mail) := by
  induction ds generalizing table mail with
  | nil => exact ok
  | cons d ds ih => exact ih (put_exact p pos out ok d)

end UndirectedSSSP.NativeLargeMailboxFloors
