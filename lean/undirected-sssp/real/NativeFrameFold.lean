import NativeMatchRows

/-! Streaming native callbacks. The accumulator is updated inside the leaf step.
The snapshot list appears only in the equivalence proof and is never retained by
the evaluator. The scalar business state still chooses every future plan branch. -/

noncomputable section
namespace UndirectedSSSP.NativeFrameFold

open NativeCuts (Cut)
open NativeSchedule (Plan)
open NativeCutPatches (Index)
open NativeCutTable (Face enter leaf extent)
open NativeFrameRun (Snapshot)

local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock

structure Result (σ A : Type*) where
  state : σ
  data : Array Face
  count : Nat
  writes : Nat
  acc : A

def merge (a b : Result σ A) (extra : Nat) : Result σ A :=
  ⟨b.state,b.data,a.count+b.count,a.writes+b.writes+extra,b.acc⟩

def run (hook : A → Snapshot → A) : {g : MarkTree.Tree ℝ} → {lo : ℝ} → {hi : Cut ℝ} →
    Plan σ g lo hi → Index g → Nat → Array Face → Nat → σ → A → Result σ A
  | _,_,_,.skip _,_,_,data,_,state,acc => ⟨state,data,0,0,acc⟩
  | _,_,_,.choose _ choose,idx,base,data,serial,state,acc => run hook (choose state) idx base data serial state acc
  | _,lo,hi,.leaf _ _ act,_,base,data,serial,state,acc => by
    classical
    exact match act.pending state with
      | none => ⟨state,data,0,0,acc⟩
      | some f =>
        if NativeSchedule.Contains lo hi f.key then
          let issued := {f with serial := serial}
          let saved := leaf data base hi
          ⟨act.business issued state,saved,1,1,hook acc ⟨issued,base,saved⟩⟩
        else ⟨state,data,0,0,acc⟩
  | _,_,_,.cell c l r,.node lw _ il ir,base,data,serial,state,acc =>
    let early := run hook l il (base+1) (enter data base lw c) serial state acc
    let late := run hook r ir (base+extent lw+2) early.data (serial+early.count) early.state early.acc
    merge early late 1
  | _,_,_,.within _ child _,idx,base,data,serial,state,acc => run hook child idx base data serial state acc
  | _,_,_,.next left _ right,idx,base,data,serial,state,acc =>
    let early := run hook left idx base data serial state acc
    let late := run hook right idx base early.data (serial+early.count) early.state early.acc
    merge early late 0

private theorem values_append (a b : NativeFrameRun.Output A) :
    (a.append b).values=a.values++b.values := a.append_tail _

theorem exact {g : MarkTree.Tree ℝ} {lo : ℝ} {hi : Cut ℝ} (hook : A → Snapshot → A)
    (plan : Plan σ g lo hi) (idx : Index g) (base : Nat) (data : Array Face) (serial : Nat) (state : σ) (acc : A) :
    let out := run hook plan idx base data serial state acc
    let old := NativeFrameRun.run id plan idx base data serial state
    out=⟨old.state,old.data,old.count,old.writes,old.out.values.foldl hook acc⟩ := by
  induction plan generalizing base data serial state acc with
  | skip => rfl
  | choose _ _ ih => exact ih state idx base data serial state acc
  | @leaf m lo hi bounds act =>
    cases ask : act.pending state with
    | none => simp [run,NativeFrameRun.run,ask,NativeFrameRun.silent,NativeFrameRun.Output.empty,NativeFrameRun.Output.values]
    | some f => by_cases active : NativeSchedule.Contains lo hi f.key <;>
        simp [run,NativeFrameRun.run,ask,active,NativeFrameRun.silent,NativeFrameRun.Output.empty,NativeFrameRun.Output.one,
          NativeFrameRun.Output.values]
  | cell c l r il ir =>
    cases idx with
    | node lw rw li ri =>
      simp only [run,NativeFrameRun.run,il,ir,merge,NativeFrameRun.combine,values_append,List.foldl_append]
  | within _ _ _ ih => exact ih idx base data serial state acc
  | next l sep r il ir =>
    simp only [run,NativeFrameRun.run,il,ir,merge,NativeFrameRun.combine,values_append,List.foldl_append]

end UndirectedSSSP.NativeFrameFold
