import GraphMarks
import SSSP.FrameSchedule

/-! Construct, from actual rows, the integer time handles, their local chains
and their payloads. No global ordering of quantities from different origins
is used by these definitions. -/
namespace UndirectedSSSP.CalendarIndex
open UndirectedSSSP.TreeUpper (W)
open UndirectedSSSP.FrameSchedule
open UndirectedSSSP.MultiBox (Frame)
open UndirectedSSSP.Geometry (RankBelow)
noncomputable section

structure Row (n : Nat) (B : Type*) where
  component : Fin n
  frame : Frame B W

def Row.key {n : Nat} {B : Type*} (r : Row n B) : Fin n × W := (r.component,r.frame.right)

def keys {n : Nat} {B : Type*} (rs : List (Row n B)) := (rs.map Row.key).dedup
abbrev Event {n : Nat} {B : Type*} (rs : List (Row n B)) := Fin (keys rs).length

def address {n : Nat} {B : Type*} {rs : List (Row n B)} (e : Event rs) : Fin n × W := (keys rs)[e.val]

private def index {A : Type*} [DecidableEq A] (xs : List A) (v : A) (found : v ∈ xs) : Fin xs.length :=
  ⟨xs.idxOf v,List.idxOf_lt_length_iff.mpr found⟩

private theorem index_reads {A : Type*} [DecidableEq A] (xs : List A) (v : A) (found : v ∈ xs) :
    xs[(index xs v found).val] = v := List.getElem_idxOf _

def event {n : Nat} {B : Type*} (rs : List (Row n B)) (r : Row n B) (found : r ∈ rs) : Event rs :=
  index (keys rs) r.key (by simpa [keys] using List.mem_map_of_mem (f := Row.key) found)

@[simp] theorem address_event {n : Nat} {B : Type*} (rs : List (Row n B)) (r : Row n B) (found : r ∈ rs) :
    address (event rs r found) = r.key := by
  exact index_reads _ _ _

theorem address_injective {n : Nat} {B : Type*} (rs : List (Row n B)) : Function.Injective (@address _ _ rs) := by
  intro e f eq
  apply Fin.ext
  exact (List.nodup_dedup _).getElem_inj_iff.mp eq

def allEvents {n : Nat} {B : Type*} (rs : List (Row n B)) := List.finRange (keys rs).length

theorem fin_complete {n : Nat} (e : Fin n) : e ∈ List.finRange n :=
  List.mem_of_getElem (i := e.val) (h := by simp) (by apply Fin.ext; simp)

def payload {n : Nat} {B : Type*} (rs : List (Row n B)) (e : Event rs) : List (Frame B W) :=
  (rs.filter (fun r => decide (r.key = address e))).map Row.frame

theorem payload_spec {n : Nat} {B : Type*} (rs : List (Row n B)) (e : Event rs) (f : Frame B W) :
    f ∈ payload rs e ↔ ∃ r ∈ rs, r.key = address e ∧ r.frame = f := by
  simp [payload]; tauto

def priority {n : Nat} {B : Type*} {rs : List (Row n B)} (e : Event rs) : W × Nat := ((address e).2,0)

def localList {n : Nat} {B : Type*} (rs : List (Row n B)) (c : Fin n) :=
  (allEvents rs).filter (fun e => decide ((address e).1 = c))

def chain {n : Nat} {B : Type*} (rs : List (Row n B)) (c : Fin n) : List (Event rs) :=
  (localList rs c).mergeSort (fun e f => decide ((address e).2 ≤ (address f).2))

def chains {n : Nat} {B : Type*} (rs : List (Row n B)) := (List.finRange n).map (chain rs)

@[simp] theorem mem_chain {n : Nat} {B : Type*} (rs : List (Row n B)) (c : Fin n) (e : Event rs) :
    e ∈ chain rs c ↔ (address e).1 = c := by
  simp [chain,localList,allEvents,fin_complete]

theorem same_chain {n : Nat} {B : Type*} {rs : List (Row n B)} {e f : Event rs}
    (same : (address e).1 = (address f).1) : SameChain (chains rs) e f :=
  ⟨chain rs (address f).1,List.mem_map_of_mem (fin_complete _),(mem_chain _ _ _).mpr same,
    (mem_chain _ _ _).mpr rfl⟩

private theorem pair_of_consecutive {A : Type*} {rel : A → A → Prop} (c : List A)
    (ordered : c.Pairwise rel) {p : A × A} (mem : p ∈ consecutive c) : rel p.1 p.2 := by
  induction c with
  | nil => cases mem
  | cons a tail ih =>
    cases tail with
    | nil => cases mem
    | cons b q =>
      rcases List.mem_cons.mp mem with rfl | later
      · exact (List.pairwise_cons.mp ordered).1 b List.mem_cons_self
      · exact ih (List.pairwise_cons.mp ordered).2 later

private theorem consecutive_mem {A : Type*} (c : List A) {p : A × A} (mem : p ∈ consecutive c) :
    p.1 ∈ c ∧ p.2 ∈ c := by
  induction c with
  | nil => cases mem
  | cons a tail ih =>
    cases tail with
    | nil => cases mem
    | cons b q =>
      rcases List.mem_cons.mp mem with rfl | later
      · exact ⟨List.mem_cons_self,List.mem_cons_of_mem _ List.mem_cons_self⟩
      · exact ⟨List.mem_cons_of_mem _ (ih later).1,List.mem_cons_of_mem _ (ih later).2⟩

/-- Consecutive distinct integer handles in a component strictly increase
actual time. Tied written times have already become one handle. -/
theorem local_steps {n : Nat} {B : Type*} (rs : List (Row n B)) :
    ∀ c ∈ chains rs, ∀ p ∈ consecutive c, RankBelow (priority p.1) (priority p.2) := by
  intro c hc p hp
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hc
  have sorted : (chain rs i).Pairwise (fun e f => (address e).2 ≤ (address f).2) := by
    have h := List.pairwise_mergeSort (le := fun e f : Event rs => decide ((address e).2 ≤ (address f).2))
      (fun _ _ _ a b => decide_eq_true ((of_decide_eq_true a).trans (of_decide_eq_true b)))
      (fun a b => by simp [le_total]) (localList rs i)
    simpa [chain] using h
  have nd : (chain rs i).Nodup := (List.mergeSort_perm _ _).nodup_iff.mpr ((List.nodup_finRange _).filter _)
  have le := pair_of_consecutive _ sorted hp
  have ne := pair_of_consecutive _ nd hp
  obtain ⟨h1,h2⟩ := consecutive_mem _ hp
  apply Or.inl
  intro back
  apply ne
  apply address_injective rs
  apply Prod.ext
  · exact ((mem_chain _ _ _).mp h1).trans ((mem_chain _ _ _).mp h2).symm
  · exact le_antisymm le back

theorem equal_time {n : Nat} {B : Type*} (rs : List (Row n B)) :
    ∀ c ∈ chains rs, ∀ e ∈ c, ∀ f ∈ c, (priority e).1 ≤ (priority f).1 →
      (priority f).1 ≤ (priority e).1 → e=f := by
  intro c hc e he f hf h1 h2
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hc
  exact address_injective rs (Prod.ext (((mem_chain _ _ _).mp he).trans ((mem_chain _ _ _).mp hf).symm)
    (le_antisymm h1 h2))

theorem local_before {n : Nat} {B : Type*} {rs : List (Row n B)} {e f : Event rs}
    (same : (address e).1 = (address f).1) (time : (address e).2 ≤ (address f).2) :
    ChainLe (chains rs) e f := chain_le_at_times _ priority (local_steps rs) (equal_time rs) (same_chain same) time

end
end UndirectedSSSP.CalendarIndex
