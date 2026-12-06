import NativeSoftBodyHomeCoverage

/-! After advancing the original-home cursor through a root, every still
live price with home in the consumed prefix is in its physical body's
inbox. This uses the first dated event, including on the root of birth. -/

noncomputable section
namespace UndirectedSSSP.NativeSoftBodyHomeExposure
open scoped NNReal
open NativeSoftBodyHomeCalendar (Cursor openAt)
open NativeSoftBodyHomeCoverage (Past)
open NativeSoftBodyFrontierTransaction (Carry Valid)
open IndexedPassiveRetirement (Addressing)
open ClosedPhysicalRoot (Book)
variable {A T : Type} [DecidableEq T] (addr : Addressing T n) (owner : Fin n→Option (Fin b))
variable (home : Fin n→Nat) (degree : T→Nat) (book : Book A T)

theorem advance (registered : List T) (cur : Fin r) (c : Cursor n) (s : Carry n b)
    (ok : Valid addr owner home degree book s)
    (suffix : c.rest=(NativeSoftBodyHomeCalendar.arrange addr home r registered).drop c.reads)
    (old : Past addr owner home registered c.reads s) :
    Past addr owner home registered (cur.val+1) (openAt owner (cur.val+1-c.reads) c s).2 := by
  intro t listed j owns due alive z raw
  have same := NativeSoftBodyHomeCoverage.storage owner (cur.val+1-c.reads) c s
  rw [same] at alive raw
  by_cases earlier : home (addr.slot t)<c.reads
  · exact NativeSoftBodyHomeCoverage.keeps addr owner home degree book _ c s ok _ j
      (old t listed j owns earlier alive z raw)
  · let i : Fin r := ⟨home (addr.slot t),by have := cur.isLt;omega⟩
    obtain ⟨xs,at_,yes⟩ := NativeSoftBodyHomeCalendar.registered addr home r registered t listed i (.inl rfl)
    have lower : c.reads≤i.val := Nat.le_of_not_gt earlier
    have inside : i.val-c.reads<cur.val+1-c.reads := by change home (addr.slot t)-c.reads<_;omega
    have read : c.rest[i.val-c.reads]?=some xs := by
      rw [suffix,List.getElem?_drop,show c.reads+(i.val-c.reads)=i.val by omega]
      exact at_
    exact NativeSoftBodyHomeCoverage.read addr owner home degree book _ c s ok _ inside xs read _ yes j owns

end UndirectedSSSP.NativeSoftBodyHomeExposure
