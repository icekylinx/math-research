import NativeSoftBodyWarmProgram
import NativeDonorBank

/-! The chronological page of the last opened physical root and the
cumulative number of distinct header writes. A cold visit to an occupied
slot leaves that header and its count unchanged. -/
noncomputable section
namespace UndirectedSSSP.NativeSoftBodyWarmArchive
open NativeSoftBodyWarmProgram (Call Page History Logged write blank)
open NativeSoftBodyWarmOpenings (Header)
open NativeClockMachine (Parent Memo Visit)

def live : Option Header → Nat
  | none => 0
  | some _ => 1

def occupied (p : Page n) := ∑i : Fin n,live (p.headers.get i)

theorem occupancy (c : Call) (p : Page n) :
    (c.apply p).writes+occupied p=p.writes+occupied (c.apply p) := by
  obtain ⟨id,parentId,span,tag,w,parent,prior,v,generated⟩ := c
  change (write id parent prior v p).writes+occupied p=p.writes+occupied (write id parent prior v p)
  cases prior with
  | some => rfl
  | none =>
    cases saved : v.saved with
    | none => simp [write,saved,occupied]
    | some m =>
      by_cases inside : id<n
      · let i : Fin n := ⟨id,inside⟩
        cases old : p.headers.get i with
        | none =>
          let h := NativeSoftBodyWarmOpenings.header parent m
          have sum_ := NativeDonorBank.sum_set p.headers live i (some h)
          simp only [old,live,Nat.add_zero] at sum_
          simp only [write,saved,dite_eq_left inside,show p.headers.get ⟨id,inside⟩=none from old,
            Option.isNone_none,ite_true,occupied]
          change p.writes+1+occupied p = p.writes+(∑j : Fin n,live ((NativeDonorBank.set p.headers i (some h)).get j))
          change (∑j : Fin n,live ((NativeDonorBank.set p.headers i (some h)).get j))=occupied p+1 at sum_
          omega
        | some h =>
          simp [write,saved,inside,show p.headers.get ⟨id,inside⟩=some h from old,occupied]
      · simp [write,saved,inside,occupied]

theorem writes_eq (s : Page n) {xs : List Call} (history : History xs s) : s.writes=occupied s := by
  induction history with
  | init => simp [occupied,blank,Vector.get,live]
  | @record xs prev old c ih => have eq := occupancy c prev;omega

theorem capacity (s : Page n) (logged : Logged s) : s.writes≤n := by
  obtain ⟨_,hist⟩ := logged
  rw [writes_eq s hist]
  have bound := Finset.sum_le_sum (s:=Finset.univ) (g:=fun _ : Fin n => 1)
    (fun (i : Fin n) _ => (show live (s.headers.get i)≤1 by cases s.headers.get i <;> simp [live]))
  simpa [occupied] using bound

structure Archive where
  last : (k : Nat) × Page k
  calls : Nat
  cold : Nat
  writes : Nat
  capacity : Nat

def empty : Archive := ⟨⟨0,blank 0⟩,0,0,0,0⟩
def retain (a : Archive) (p : Page n) : Archive := ⟨⟨n,p⟩,a.calls+p.calls,a.cold+p.cold,a.writes+p.writes,a.capacity+n⟩

structure Valid (a : Archive) : Prop where
  last : Logged a.last.2
  slots : a.writes≤a.capacity
  writes : a.writes≤a.cold
  tested : a.cold≤a.calls

theorem initial : Valid empty := ⟨⟨[],.init⟩,le_rfl,le_rfl,le_rfl⟩

theorem retained (a : Archive) (ready : Valid a) (s : Page n) (good : NativeSoftBodyWarmProgram.Good s)
    (logged : Logged s) : Valid (retain a s) :=
  ⟨logged,Nat.add_le_add ready.slots (capacity s logged),Nat.add_le_add ready.writes good.1,Nat.add_le_add ready.tested good.2⟩

end UndirectedSSSP.NativeSoftBodyWarmArchive
