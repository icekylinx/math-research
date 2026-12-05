import NativeLargeMountedPrograms

/-! Retain one heterogeneous two-log child checkpoint in each physical directory slot.
One ticket loads only the named slot and the same shared mailbox. Recycling the slot
after retirement would invalidate the lifetime sum, so completed checkpoints also persist. -/
noncomputable section
namespace UndirectedSSSP.NativeLargeResidentDirectory
open NativeLargeMountedPrograms (Operator)
open NativeClockMachine (Frame)
open NativeOrdinaryWorldBanks (Pages pages)
set_option quotPrecheck false
variable {B D : Type}

def Slot : Option (Operator B D) → Type
  | none => Unit
  | some op => Option op.Memory

def Request : Option (Operator B D) → Type
  | none => Unit
  | some op => Frame op.width × ℝ × ℝ

def blank : (o : Option (Operator B D)) → Slot o
  | none => ()
  | some _ => none

def sent : (o : Option (Operator B D)) → Slot o → Nat
  | none,_ => 0
  | some _,none => 0
  | some op,some x => op.sent x

def advance : (o : Option (Operator B D)) → Request o → Slot o → B → Slot o × B × List D
  | none,_,_,b => ((),b,[])
  | some op,(f,lo,top),x,b =>
    let run := op.step f (x.getD (op.initial lo top)) b
    (some run.1,run.2)

theorem accounted (o : Option (Operator B D)) (req : Request o) (x : Slot o) (b : B) :
    sent o (advance o req x b).1=sent o x+(advance o req x b).2.2.length := by
  cases o with
  | none => rfl
  | some op =>
    obtain ⟨f,lo,top⟩ := req
    change Option op.Memory at x
    cases x with
    | none => simpa only [advance,sent,Option.getD_none,op.unissued] using op.closed f (op.initial lo top) b
    | some x => exact op.closed f x b

theorem stock (o : Option (Operator B D)) (x : Slot o) : sent o x≤o.elim 0 Operator.limit := by
  cases o with
  | none => exact le_rfl
  | some op =>
    change Option op.Memory at x
    cases x with
    | none => exact Nat.zero_le _
    | some x => exact op.bounded x

variable {t : Nat} (catalog : Fin t → Option (Operator B D))

abbrev Ticket := (k : Fin t) × Request (catalog k)
abbrev Memory := Pages (fun k => Slot (catalog k))

structure State (M B : Type) where
  slots : M
  mail : B
  outputs : Nat

def begin_ (bank : B) : State (Memory catalog) B :=
  ⟨pages (fun k => blank (catalog k)),bank,0⟩

def applyFrame (st : State (Memory catalog) B) (ticket : Ticket catalog) : State (Memory catalog) B × List D :=
  let k := ticket.1
  let call := advance (catalog k) ticket.2 (st.slots.read k) st.mail
  (⟨st.slots.write k call.1,call.2.1,st.outputs+call.2.2.length⟩,call.2.2)

def runOne (st : State (Memory catalog) B) (ticket : Ticket catalog) := (applyFrame catalog st ticket).1

def tally (mem : Memory catalog) := ∑k,sent (catalog k) (mem.read k)

theorem initial (bank : B) : tally catalog (begin_ catalog bank).slots=0 := by
  unfold tally begin_
  apply Finset.sum_eq_zero
  intro k _
  rw [NativeOrdinaryWorldBanks.prepared]
  cases catalog k <;> rfl

theorem conserved (st : State (Memory catalog) B) (ticket : Ticket catalog)
    (ok : tally catalog st.slots=st.outputs) :
    tally catalog (runOne catalog st ticket).slots=(runOne catalog st ticket).outputs := by
  obtain ⟨k,req⟩ := ticket
  let call := advance (catalog k) req (st.slots.read k) st.mail
  have each (i : Fin t) :
      sent (catalog i) ((st.slots.write k call.1).read i)=
        sent (catalog i) (st.slots.read i)+(if i=k then call.2.2.length else 0) := by
    by_cases same : k=i
    · subst i
      rw [NativeOrdinaryWorldBanks.written,if_pos rfl]
      exact accounted _ _ _ _
    · rw [NativeOrdinaryWorldBanks.other _ _ _ _ same,if_neg (Ne.symm same),Nat.add_zero]
  change (∑i,sent (catalog i) ((st.slots.write k call.1).read i))=st.outputs+call.2.2.length
  calc _ = ∑i : Fin t,(sent (catalog i) (st.slots.read i)+(if i=k then call.2.2.length else 0)) :=
         Finset.sum_congr rfl (fun i _ => each i)
       _ = _ := by simp [Finset.sum_add_distrib,←ok,tally]

def execute (tickets : List (Ticket catalog)) (bank : B) :=
  tickets.foldl (runOne catalog) (begin_ catalog bank)

theorem output_limit (tickets : List (Ticket catalog)) (bank : B) :
    (execute catalog tickets bank).outputs≤∑k,(catalog k).elim 0 Operator.limit := by
  have fold (xs : List (Ticket catalog)) (st : State (Memory catalog) B)
      (ok : tally catalog st.slots=st.outputs) :
      tally catalog (xs.foldl (runOne catalog) st).slots=(xs.foldl (runOne catalog) st).outputs := by
    induction xs generalizing st with
    | nil => exact ok
    | cons x xs ih => exact ih _ (conserved catalog st x ok)
  unfold execute
  rw [←fold tickets (begin_ catalog bank) (initial catalog bank)]
  exact Finset.sum_le_sum (fun k _ => stock (catalog k) _)

end UndirectedSSSP.NativeLargeResidentDirectory
