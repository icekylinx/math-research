import NativeSoftBodyNotifications

/-! Meter the callback's actual numbered receipts. A failed source check
never reads that batch's rows. A bought batch charges one visit per
physical row in its own loop, including rows that issue no raw receipt. -/
noncomputable section
namespace UndirectedSSSP.NativeSoftBodyReceiptCount
open scoped NNReal
open NativePassiveDeltas (Delivery)
open IndexedPassiveRetirement (Addressing Storage)
open PhysicalBusiness (Body Row Batch GraphRows)
open OriginalOutput (Graph)
open ClosedPhysicalRoot (Ports)
open NativeCuts (Cut)
open ProxyCalendar (Fire)
variable {A T V I : Type} [DecidableEq T] {g : Graph V ℝ≥0 I} {point : T→V}
variable (addr : Addressing T n)
structure Work (T : Type) (n : Nat) where
  output : Delivery T n
  rowVisits : Nat
  requests : Nat

def part (z : ℝ≥0) (front : Fire→Cut ℝ) {src : T} (s : Work T n) (r : Row g point src) : Work T n :=
  ⟨NativePassiveDeltas.row addr z front r s.output,s.rowVisits+1,s.requests⟩

private theorem one {src : T} (s : Work T n) (r : Row g point src) (z : ℝ≥0) (front : Fire→Cut ℝ) :
    (part addr z front s r).output.receipts.length≤s.output.receipts.length+1 := by
  cases r with
  | physical target id w path sight => cases sight <;> simp [part,NativePassiveDeltas.row]
  | scalar | hostWake => simp [part,NativePassiveDeltas.row]

def batch (c : Fire) (snapshot : Body T) (front : Fire→Cut ℝ) (s : Work T n) (b : Batch g point) :=
  let start := {s with requests:=s.requests+1}
  match PhysicalBusiness.source b c snapshot s.output.physical.1 with
  | none => start
  | some (z,flags) =>
    let st := {start with output:={s.output with physical:=({s.output.physical.1 with spent:=flags},s.output.physical.2)}}
    b.rows.foldl (part addr z front) st

private theorem rows (z : ℝ≥0) (front : Fire→Cut ℝ) {src : T} (xs : List (Row g point src)) (s : Work T n) :
    let out := xs.foldl (part addr z front) s
    out.output=xs.foldl (fun v row => NativePassiveDeltas.row addr z front row v) s.output ∧
    out.requests=s.requests ∧ out.rowVisits=s.rowVisits+xs.length ∧ out.output.receipts.length≤s.output.receipts.length+xs.length := by
  induction xs generalizing s with
  | nil => exact ⟨rfl,rfl,rfl,le_rfl⟩
  | cons row tail ih =>
    obtain ⟨eq,req,cost,arrive⟩ := ih (part addr z front s row)
    have bound := one addr s row z front
    refine ⟨eq,req,?_,?_⟩
    · simp only [List.foldl_cons,List.length_cons]
      change _=s.rowVisits+1+tail.length at cost
      omega
    · simp only [List.foldl_cons,List.length_cons];omega

private theorem purchase (c : Fire) (snap : Body T) (front : Fire→Cut ℝ) (s : Work T n) (b : Batch g point) :
    let out := batch addr c snap front s b
    out.output=NativePassiveDeltas.send addr c snap front s.output b ∧ out.requests=s.requests+1 ∧
      out.output.receipts.length+s.rowVisits≤s.output.receipts.length+out.rowVisits := by
  intro out
  cases picked : PhysicalBusiness.source b c snap s.output.physical.1 with
  | none => exact ⟨by simp [out,batch,NativePassiveDeltas.send,picked],by simp [out,batch,picked],by simp [out,batch,picked]⟩
  | some val =>
    obtain ⟨z,flags⟩ := val
    let start := (⟨{s.output with physical:=({s.output.physical.1 with spent:=flags},s.output.physical.2)},s.rowVisits,s.requests+1⟩ : Work T n)
    have step := rows addr z front b.rows start
    simp only [out,batch,NativePassiveDeltas.send,picked] at *
    refine ⟨step.1,step.2.1,?_⟩
    let final_ := b.rows.foldl (part addr z front) start
    change final_.output.receipts.length+s.rowVisits≤s.output.receipts.length+final_.rowVisits
    have paid : final_.rowVisits=s.rowVisits+b.rows.length := step.2.2.1
    have fee : final_.output.receipts.length≤s.output.receipts.length+b.rows.length := step.2.2.2
    omega

variable {ports : Ports A T} {graphRows : GraphRows g point}
variable (dispatch : IndexedNativeCalendar.Dispatch ports graphRows a r)
def deliver (handle : A) (f : Fire) (snapshot : Body T) (front : Fire→Cut ℝ) (store : Storage n ℝ≥0) :=
  let selected := IndexedNativeCalendar.pick dispatch.table (dispatch.physical handle) (dispatch.ready handle)
  selected.foldl (fun s b => batch addr f snapshot front s b.1) ⟨⟨(snapshot,[]),store,[]⟩,0,0⟩

theorem actual (handle : A) (f : Fire) (snapshot : Body T) (front : Fire→Cut ℝ) (store : Storage n ℝ≥0) :
    let out := deliver addr dispatch handle f snapshot front store
    let choices := IndexedNativeCalendar.pick dispatch.table (dispatch.physical handle) (dispatch.ready handle)
    out.output=NativePassiveDeltas.deliver addr dispatch handle f snapshot front store ∧
      out.requests=choices.length ∧ out.output.receipts.length≤out.rowVisits := by
  intro out choices
  have visit (bs : List (BusinessIndex.Entry g point)) (s : Work T n) :
      let final_ := bs.foldl (fun state b => batch addr f snapshot front state b.1) s
      final_.output=bs.foldl (fun state b => NativePassiveDeltas.send addr f snapshot front state b.1) s.output ∧
        final_.requests=s.requests+bs.length ∧ final_.output.receipts.length+s.rowVisits≤s.output.receipts.length+final_.rowVisits := by
    induction bs generalizing s with
    | nil => exact ⟨rfl,rfl,le_rfl⟩
    | cons b bs ih =>
      let next := batch addr f snapshot front s b.1
      let final_ := bs.foldl (fun state b => batch addr f snapshot front state b.1) next
      obtain ⟨head,one,frac⟩ := purchase addr f snapshot front s b.1
      obtain ⟨eq,count,cost⟩ := ih next
      refine ⟨eq.trans (congrArg (fun v => bs.foldl (fun state row => NativePassiveDeltas.send addr f snapshot front state row.1) v) head),?_,?_⟩
      · change final_.requests=s.requests+(bs.length+1)
        change next.requests=s.requests+1 at one
        change final_.requests=next.requests+bs.length at count;omega
      · change final_.output.receipts.length+s.rowVisits≤s.output.receipts.length+final_.rowVisits
        change final_.output.receipts.length+next.rowVisits≤next.output.receipts.length+final_.rowVisits at cost
        change next.output.receipts.length+s.rowVisits≤s.output.receipts.length+next.rowVisits at frac;omega
  obtain ⟨eq,checks,charged⟩ := visit choices ⟨⟨(snapshot,[]),store,[]⟩,0,0⟩
  refine ⟨eq,?_,?_⟩
  · change out.requests=0+choices.length at checks;simpa using checks
  · change out.output.receipts.length+0≤0+out.rowVisits at charged;simpa using charged

end UndirectedSSSP.NativeSoftBodyReceiptCount
