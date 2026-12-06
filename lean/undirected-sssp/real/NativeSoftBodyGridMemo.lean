import NativeSoftBodyGridInterval
import NativeSoftBodyPacketEvidence

/-! Each real visit propagates its permanent grid through the saved
cursor. A deferred first offer emits no frames. A resumed frame lies
on the same grid even after intervening callbacks at other packets. -/
noncomputable section
namespace UndirectedSSSP.NativeSoftBodyGridMemo
open NativeClockMachine (Parent Frame Memo Visit enter advance)
open NativeAlignment (OnGrid)
open NativeSoftBodyPacketLifetime (Stamp stamp)
open NativeSoftBodyPacketAtlas (Row)
open NativeSoftBodyGridInterval (Rule)
local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock

def ParentGrid (base : Option Row) : {tag : Option ℝ} → Parent tag → Prop
  | _,.root .. => base=none
  | some v,.localCell f => ∃s,base=some (v,s) ∧ OnGrid s.origin v f.nominal ∧ f.cap=s.cap

def Edge (base : Option Row) (w : ℝ) (m : Stamp) := ∀v s,base=some (v,s) →
  s.origin≤m.origin ∧ m.cap≤s.cap ∧ ∀x,OnGrid s.origin v x → m.origin≤x → x≤m.cap → OnGrid m.origin w x

def Valid (base : Option Row) (w : ℝ) (m : Memo) :=
  Edge base w (stamp m) ∧ ∀a,m.next=some a → OnGrid m.origin w a

theorem first (p : Parent tag) (live : ParentGrid base p) (w : ℝ) (pos : 0<w) (z reserve : ℝ)
    (inside : NativeSchedule.Contains p.lo p.hi z) (rule : Rule tag w reserve) :
    Valid base w (NativeCappedNormalizedCursor.first w pos z reserve p) := by
  constructor
  · intro v s hit
    cases p with
    | root => change base=none at live;rw [live] at hit;contradiction
    | @localCell u f =>
      obtain ⟨m,known,grid,cap⟩ := live
      have pair := Option.some.inj (known.symm.trans hit)
      obtain rfl := congrArg Prod.fst pair
      obtain rfl := congrArg Prod.snd pair
      obtain ⟨lo,hi,on⟩ := NativeSoftBodyGridInterval.child f w pos z reserve m.origin grid inside rule
      exact ⟨lo,hi.trans cap.le,on⟩
  · intro a next
    obtain rfl := Option.some.inj next
    exact ⟨0,by simp [NativeCappedNormalizedCursor.first]⟩

structure Frames (base : Option Row) (w : ℝ) (visit : Visit w) : Prop where
  saved : ∀m,visit.saved=some m → Valid base w m
  emitted : ∀f∈visit.frames,∃m,visit.saved=some m ∧ OnGrid m.origin w f.nominal ∧ f.cap=m.cap

theorem advanced (w : ℝ) (pos : 0<w) (p : Parent tag) (m : Memo) (tested setup : Nat)
    (known : Valid base w m) : Frames base w (advance w pos p m tested setup) := by
  let g : NativeLocalCursor.Grid := ⟨w,pos,m.cap⟩
  let out := NativeLocalCursor.resume g p.lo p.hi m.next
  have geometry : (∀a,out.next=some a → OnGrid m.origin w a) ∧ ∀f∈out.cells,OnGrid m.origin w f.nominal := by
    unfold out
    cases hn : m.next with
    | none => exact ⟨by simp [NativeLocalCursor.resume],by simp [NativeLocalCursor.resume]⟩
    | some a => exact NativeCappedClockRegular.scan_grid g m.origin p.lo p.hi a (known.2 a hn)
  constructor
  · intro next same
    obtain rfl := Option.some.inj same
    exact ⟨known.1,geometry.1⟩
  · intro f hf
    obtain ⟨s,mem,rfl⟩ := List.mem_map.mp hf
    exact ⟨_,rfl,geometry.2 s mem,rfl⟩

theorem visit (w : ℝ) (pos : 0<w) (span : ℝ) (p : Parent tag) (old : Option Memo) (quote_ : Unit → Option ℝ)
    (reg : ParentGrid base p) (rule : Rule tag w span) (prior : ∀m,old=some m → Valid base w m) :
    Frames base w (enter w pos span p old quote_) := by
  cases old with
  | some m => exact advanced w pos p m _ _ (prior m rfl)
  | none =>
    cases found : quote_ () with
    | none => simp only [enter,found];exact ⟨by simp,by simp⟩
    | some z =>
      by_cases inside : p.lo≤z ∧ p.hi.Admits z
      · simp only [enter,found,if_pos inside]
        exact advanced w pos p _ _ _ (first p reg w pos z span inside rule)
      · simp only [enter,found,if_neg inside]
        exact ⟨by simp,by simp⟩

end UndirectedSSSP.NativeSoftBodyGridMemo
