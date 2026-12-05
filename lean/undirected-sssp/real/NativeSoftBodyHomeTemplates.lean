import NativeSoftBodyHomeDirectory
import NativeSoftBodyGrowingSupport

/-! Reuse the root date table when constructing the physical donor spines.
The roster mask is built once for the forest. A root reads its own dated
slab and its actual named callback list. The per-body ticket vectors remain
dense and their exact aggregate length is recorded below. -/

noncomputable section
namespace UndirectedSSSP.NativeSoftBodyHomeTemplates
open NativeSoftBodyHomeCalendar (Event)
open NativeSoftBodyGrowingSupport (callback passive buckets make)
open NativeColdOffers (Handles)
open IndexedPassiveRetirement (Addressing)
open MarkTree (Site)

variable {A T : Type} {g : MarkTree.Tree ℝ} (addr : Addressing T n) (owner : Fin n→Option (Fin b))
variable (home : Fin n→Nat) (loc : NativePhysicalCalendar.Addressing A T g) (body : Site g→Option (Fin b))

def mask (tickets : List T) := NativeSoftBodyGrowingSupport.enrolled (tickets.map addr.slot) (Vector.replicate n false)

def originals (cur : Nat) (slab : List (Event n)) :=
  slab.filterMap (fun e => if home e.2=cur then some (addr.decode e.2) else none)

private theorem select (cur : Fin r) (tickets : List T) :
    originals addr home cur.val ((NativeSoftBodyHomeDirectory.table addr home r tickets).get cur)=
      tickets.filter (fun t => decide (home (addr.slot t)=cur.val)) := by
  simp only [NativeSoftBodyHomeDirectory.table,BusinessIndex.bucketed_at,originals]
  induction tickets with
  | nil => rfl
  | cons t ts ih =>
    let i := addr.slot t
    have one (date : Nat) : NativeSoftBodyHomeCalendar.bucket r (date,i)=some cur ↔ date=cur.val := by
      unfold NativeSoftBodyHomeCalendar.bucket
      split
      · constructor
        · intro eq;exact congrArg Fin.val (Option.some.inj eq)
        · intro eq;exact congrArg some (Fin.ext eq)
      · rename_i outside
        constructor
        · intro eq;contradiction
        · intro eq;exact False.elim (outside (eq ▸ cur.isLt))
    by_cases today : home i=cur.val
    · have no : home i+1≠cur.val := by omega
      have now := (one (home i)).mpr today
      have old := mt (one (home i+1)).mp no
      simp only [NativeSoftBodyHomeCalendar.events,List.flatMap_cons,List.cons_append,List.nil_append,
        List.filter_cons,List.filterMap_cons,decide_eq_true_eq] at ih ⊢
      simp [i,show home (addr.slot t)=cur.val from today,now,old,addr.decode_slot,ih] at *
    · have no := mt (one (home i)).mp today
      by_cases prev : home i+1=cur.val
      · have reached := (one (home i+1)).mpr prev
        simp only [NativeSoftBodyHomeCalendar.events,List.flatMap_cons,List.cons_append,List.nil_append,
          List.filter_cons,List.filterMap_cons,decide_eq_true_eq] at ih ⊢
        simp [i,show home (addr.slot t)≠cur.val from today,no,reached,ih] at *
      · have later := mt (one (home i+1)).mp prev
        simp only [NativeSoftBodyHomeCalendar.events,List.flatMap_cons,List.cons_append,List.nil_append,
          List.filter_cons,List.filterMap_cons,decide_eq_true_eq] at ih ⊢
        simp [i,show home (addr.slot t)≠cur.val from today,no,later,ih] at *

def build (cur : Fin r) (slab : List (Event n)) (valid : Vector Bool n) (slots : Handles A h) :=
  let local_ := originals addr home cur.val slab
  let callbacks := (slots.names.toList.filterMap id).filterMap (callback loc body)
  let support := buckets (callbacks++local_.filterMap (passive loc addr owner))
  Vector.ofFn (fun j => make loc addr owner j ((support.get j).map Prod.snd) valid)

theorem exact_ (cur : Fin r) (rooted : ∀t,loc.ports.ticketRoot t=home (addr.slot t))
    (current_ : loc.ports.root=cur.val) (tickets : List T) (slots : Handles A h) :
    build addr owner home loc body cur ((NativeSoftBodyHomeDirectory.table addr home r tickets).get cur) (mask addr tickets) slots=
      NativeSoftBodyGrowingSupport.templates loc addr owner body slots tickets := by
  have same (xs : List T) :
      (xs.filter (fun t => decide (home (addr.slot t)=cur.val))).filterMap (passive loc addr owner)=
        xs.filterMap (passive loc addr owner) := by
    induction xs with
    | nil => rfl
    | cons t ts ih =>
      by_cases yes : home (addr.slot t)=cur.val
      · simp [yes,ih,List.filterMap_cons]
      · have no : loc.ports.ticketRoot t≠loc.ports.root := by rw [rooted,current_];exact yes
        simp [yes,ih,passive,no]
  unfold build
  rw [select,same]
  rfl

theorem cells (cur : Fin r) (slab : List (Event n)) (valid : Vector Bool n) (slots : Handles A h) :
    ((List.finRange b).map (fun j => ((build addr owner home loc body cur slab valid slots).get j).tickets.toList.length)).sum=b*n := by
  simp

end UndirectedSSSP.NativeSoftBodyHomeTemplates
