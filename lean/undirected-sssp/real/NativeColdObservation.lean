import NativeColdForce

/-! A cap observation dispatches the same finite physical book as a
normal leaf callback. The offered key is preferred whenever it lies in
the actual window. An unserved terminal in the final inclusive window
otherwise uses the permanent cap, retaining its genuine physical cuts. -/

noncomputable section
namespace UndirectedSSSP.NativeColdObservation

open scoped NNReal
open NativeColdProgram (Window)
open NativeColdPhysical (State physical)
open NativeColdOffers (Handles)
open NativeColdValidity (Live)
open NativeClockMachine (Parent)
open NativePhysicalCalendar (Addressing)
open NativeCuts (Cut)
open MarkTree (Site)
open OriginalOutput (Graph)
open PhysicalBusiness (GraphRows)
local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock

def limit : {tag : Option ℝ} → Parent tag → Option ℝ
  | _,.root lo hi => if hi.closed && decide (lo≤hi.endpoint) then some hi.endpoint else none
  | _,.localCell f => if NativeColdForce.finalCell f then some f.cap else none

theorem admitted (p : Parent k) {z : ℝ} (eq : limit p=some z) : NativeSchedule.Contains p.lo p.hi z := by
  cases p with
  | root lo hi =>
    simp [limit] at eq
    obtain ⟨⟨closed,lower⟩,rfl⟩ := eq
    exact ⟨lower,by simp [Parent.hi,Cut.Admits,closed]⟩
  | localCell f =>
    simp [limit] at eq
    obtain ⟨valid,rfl⟩ := eq
    have seen : f.slice.Contains f.cap := by simpa [NativeColdForce.finalCell] using valid
    exact ⟨seen.1,seen.2⟩

def selected (p : Parent k) (key : ℝ) : Option ℝ := by
  classical
  exact if NativeSchedule.Contains p.lo p.hi key then some key else limit p

theorem positioned (p : Parent k) (key : ℝ) {z : ℝ} (chosen : selected p key=some z) :
    NativeSchedule.Contains p.lo p.hi z := by
  unfold selected at chosen;split at chosen
  · rename_i inside;exact Option.some.inj chosen ▸ inside
  · exact admitted p chosen

theorem forced (p : Parent k) {cap : ℝ} (end_ : limit p=some cap) (key : ℝ) :
    ∃z,selected p key=some z ∧ NativeSchedule.Contains p.lo p.hi z ∧ z≤cap := by
  classical
  by_cases inside : NativeSchedule.Contains p.lo p.hi key
  · have le : key≤cap := by
      cases p with
      | root lo hi =>
        simp [limit] at end_;rw [←end_.2];exact NativeSchedule.accepted_le inside.2
      | localCell f =>
        simp [limit] at end_;rw [←end_.2]
        exact ((NativeLocalCursor.cell_exact f.active f.nominal f.lo f.hi key).mp inside).2.2.2.2
    exact ⟨key,by simp [selected,inside],inside,le⟩
  · exact ⟨cap,by simp [selected,inside,end_],admitted p end_,le_rfl⟩

variable {A T V I : Type} {G : Graph V ℝ≥0 I} {point : T → V} [DecidableEq A] [DecidableEq T]
variable (slots : Handles A h) (loc : Addressing A T g) (rows : GraphRows G point)

def visit (x : Site g) (p : Parent k) (cuts : Site g → Cut ℝ) (s : State A T g h) : State A T g h × Option Unit :=
  match loc.handle x with
  | none => (s,none)
  | some a =>
    if s.store.machine.finished a then (s,none) else
      match selected p (s.store.machine.key a) with
      | none => (s,some ())
      | some z =>
        let f := ClosedPhysicalRoot.event loc.ports a z s.store.machine.body.next
        (NativeColdPhysical.callback slots loc rows x a cuts f s,none)

theorem measured (x : Site g) (p : Parent k) (cuts : Site g → Cut ℝ) (s : State A T g h)
    (src : V) (base : Nat) (old : Live slots loc rows src base s) :
    Live slots loc rows src base (visit slots loc rows x p cuts s).1 := by
  unfold visit
  cases name : loc.handle x with
  | none => exact old
  | some a =>
    dsimp only
    cases fresh : s.store.machine.finished a with
    | true => exact old
    | false =>
      simp only [Bool.false_eq_true,↓reduceIte]
      cases got : selected p (s.store.machine.key a) with
      | none => exact old
      | some z =>
        let f := ClosedPhysicalRoot.event loc.ports a z s.store.machine.body.next
        obtain ⟨mask,ok⟩ := old.partition
        have exact_ := NativeColdPhysical.executed slots loc rows x a cuts f s old.prices ok
        refine ⟨exact_.2.1,⟨_,exact_.2.2.1⟩,?_⟩
        rw [exact_.1]
        exact NativeColdArchive.acted loc rows src base x a name cuts f (physical s) old.archive fresh

theorem exhausted (x : Site g) (a : A) (named : loc.handle x=some a) (p : Parent k) {cap : ℝ} (end_ : limit p=some cap)
    (cuts : Site g → Cut ℝ) (s : State A T g h) (src : V) (base : Nat) (old : Live slots loc rows src base s) :
    let result := visit slots loc rows x p cuts s
    result.2=none ∧ result.1.store.machine.finished a=true ∧
      ∃sample∈result.1.samples,sample.handle=a := by
  obtain ⟨z,chosen,_,_⟩ := forced p end_ (s.store.machine.key a)
  have ok := measured slots loc rows x p cuts s src base old
  cases prior : s.store.machine.finished a with
  | true =>
    have same : visit slots loc rows x p cuts s=(s,none) := by simp [visit,named,prior]
    rw [same];refine ⟨rfl,prior,?_⟩
    exact List.mem_map.mp ((old.archive.marked a).mp prior)
  | false =>
    let f := ClosedPhysicalRoot.event loc.ports a z s.store.machine.body.next
    let out := NativeColdPhysical.callback slots loc rows x a cuts f s
    have equal : visit slots loc rows x p cuts s=(out,none) := by simp [visit,named,prior,chosen,out,f]
    have recorded : ∃ sample∈out.samples,sample.handle=a := ⟨_,List.mem_cons_self ..,rfl⟩
    rw [equal] at ok ⊢
    exact ⟨rfl,(ok.archive.marked a).mpr (List.mem_map.mpr recorded),recorded⟩

end UndirectedSSSP.NativeColdObservation
