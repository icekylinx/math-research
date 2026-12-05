import NativeSoftBodyWarmProgram
import NativeSoftBodyColdFloor
import NativeSoftBodyPacketEvidence

/-! A successful physical header write puts precisely its published
first price, origin and permanent cap in the packet's row. -/
noncomputable section
namespace UndirectedSSSP.NativeSoftBodyHeaderFields
open NativeSoftBodyWarmProgram (Page write blank)
open NativeSoftBodyWarmOpenings (Header header)
open NativeSoftBodyPacketLifetime (Stamp stamp)
open NativeSoftBodyPacketAtlas (Row)
open NativeClockMachine (Visit Parent Memo)

def fields (h : Header) : Stamp := ⟨h.first,h.origin,h.cap⟩

def Agrees (lookup : Nat → Option Row) (page : Page n) :=
  ∀ (i : Fin n) h,page.headers.get i=some h → ∃w,lookup i.val=some (w,fields h) ∧ NativeSoftBodyColdFloor.Bounds w h

theorem initial (lookup : Nat → Option Row) (n : Nat) : Agrees lookup (blank n) := by
  intro i h seen
  simp [blank,Vector.get] at seen

theorem written (lookup : Nat → Option Row) (s : Page n) (ok : Agrees lookup s) (id : Nat)
    (p : Parent tag) (prior : Option Memo) (v : Visit w)
    (published : ∀m,v.saved=some m → lookup id=some (w,stamp m))
    (lower : prior=none → ∀m,v.saved=some m → NativeSoftBodyColdFloor.Bounds w (header p m)) :
    Agrees lookup (write id p prior v s) := by
  intro i h read
  by_cases same : id=i.val
  · subst id
    cases prior with
    | some m => exact ok i h read
    | none =>
      cases now : v.saved with
      | none => exact ok i h (by simpa [write,now] using read)
      | some m =>
        cases old : s.headers.get i with
        | some prev =>
          have still := NativeSoftBodyWarmProgram.permanent i.val p none v s i prev old
          exact ok i h (old.trans (still.symm.trans read))
        | none =>
          simp only [write,now,dite_eq_left i.isLt,old,Option.isNone_none,ite_true] at read
          rw [show (s.headers.set i.val _ i.isLt).get i=_ from Vector.getElem_set_self i.isLt] at read
          obtain rfl := Option.some.inj read
          exact ⟨w,published m now,lower rfl m now⟩
  · exact ok i h ((NativeSoftBodyWarmProgram.read_other id p prior v s i same).symm.trans read)

end UndirectedSSSP.NativeSoftBodyHeaderFields
