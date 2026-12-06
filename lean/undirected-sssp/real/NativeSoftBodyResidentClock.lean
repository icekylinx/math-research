import NativeSoftBodyRegisteredCalls
import NativeSoftBodyWarmProgram

/-! A native clock saves the actual parent cell at creation as erased
evidence. Its run-time header keeps only the four scalar fields. A hot
request supplies the saved first quote bound at its new parent; this
suffices to identify the clipped faces even after many resumes. -/
noncomputable section
namespace UndirectedSSSP.NativeSoftBodyResidentClock
open NativeClockMachine (Parent Frame Visit Memo)
open NativeCuts (Cut)
open NativeCappedNormalizedCursor (Registered Carries)
open NativeSoftBodyWarmOpenings (Header Cached header remember resident)
open NativeCappedPause (Opening)
open NativeWarmResidency (Status)
open NativeAlignment (OnGrid)
local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock

def Form (floor : ℝ) : {tag : Option ℝ} → Parent tag → Prop
  | _,.root lo _ => lo=floor
  | _,.localCell f => f.slice.lower=max f.nominal floor

def Born (tag : Option ℝ) (base floor w span : ℝ) (pos : 0<w) (h : Header) :=
  ∃(p : Parent tag) (z : ℝ),Form floor p ∧ Registered base p ∧ NativeSchedule.Contains p.lo p.hi z ∧
    h=header p (NativeCappedNormalizedCursor.first w pos z span p)

def Paired (tag : Option ℝ) (base floor w span : ℝ) (pos : 0<w) (old : Option Memo) (page : Option Header) :=
  Cached tag base w span pos old page ∧ ∀h,page=some h → Born tag base floor w span pos h

theorem blank (tag : Option ℝ) (base floor w span : ℝ) (pos : 0<w) : Paired tag base floor w span pos none none :=
  ⟨trivial,by simp⟩

theorem keep {tag : Option ℝ} {base floor w span : ℝ} (pos : 0<w) (p : Parent tag)
    (form : Form floor p) (reg : Registered base p)
    (norm : ∀V,tag=some V → (∃i : Nat,V=(i:ℝ)*w) ∨ 2*span<V)
    (old : Option Memo) (page : Option Header) (paired : Paired tag base floor w span pos old page)
    (quote_ : Unit → Option ℝ) :
    let v := NativeClockMachine.enter w pos span p old quote_
    Paired tag base floor w span pos v.saved (remember page p v) := by
  intro v
  refine ⟨NativeSoftBodyWarmOpenings.step pos p old page quote_ paired.1 reg norm,?_⟩
  intro h found
  cases page with
  | some prior =>
    exact paired.2 h (by simpa only [remember,Option.orElse_some] using found)
  | none =>
    cases old with
    | some m => exact False.elim paired.1
    | none =>
      cases price : quote_ () with
      | none => simp [v,NativeClockMachine.enter,price,remember] at found
      | some z =>
        by_cases inside : NativeSchedule.Contains p.lo p.hi z
        · have yes : p.lo≤z ∧ p.hi.Admits z := inside
          have eq : h=header p (NativeCappedNormalizedCursor.first w pos z span p) := by
            change (remember none p (NativeClockMachine.enter w pos span p none quote_))=some h at found
            simpa [remember,NativeClockMachine.enter,NativeClockMachine.advance,price,yes,header,NativeCappedNormalizedCursor.first] using found.symm
          exact ⟨p,z,form,reg,inside,eq⟩
        · have no : ¬(p.lo≤z ∧ p.hi.Admits z) := inside
          simp [v,NativeClockMachine.enter,price,no,remember] at found

/-- The two calls may be arbitrarily far apart. Upon a strict advance,
the later untruncated parent nominal is on the child's inherited grid. -/
theorem resumed {tag : Option ℝ} {base floor w span : ℝ} {pos : 0<w} (p : Parent tag)
    (form : Form floor p) (reg : Registered base p) (m : Memo) (h : Header)
    (born : Born tag base floor w span pos h)
    (first : h.first=m.first) (origin : h.origin=m.origin)
    (inherits : Carries tag base w m) (started : m.first≤p.lo) (active : p.lo≤m.cap) :
    h.floor≤p.lo ∧ (p.lo=h.floor ∨ OnGrid h.origin w p.lo) := by
  obtain ⟨prior,z,source,registered,accepted,same⟩ := born
  have oldFloor : h.floor=prior.lo := same ▸ rfl
  have price : z=m.first := (show h.first=z from same ▸ rfl).symm.trans first
  have forward : prior.lo≤p.lo := accepted.1.trans (price ▸ started)
  refine ⟨oldFloor ▸ forward,?_⟩
  rw [oldFloor,origin]
  cases p with
  | root lo hi =>
    cases prior with
    | root old _ => exact .inl (Eq.trans form (Eq.symm source))
  | localCell now =>
    cases prior with
    | localCell prior =>
      exact NativeSoftBodyWarmOpenings.inherited_floor prior now m registered.1 reg.1 source form
        (price ▸ accepted) forward active (inherits _ rfl)

/-- An actual occupied call supplies exact shaped faces, the incoming
grid license and a paired outgoing header. No floor comparison or child
grid-alignment witness is supplied by the caller. -/
theorem opened {tag : Option ℝ} {base floor w span : ℝ} (pos : 0<w) (p : Parent tag)
    (form : Form floor p) (reg : Registered base p)
    (norm : ∀V,tag=some V → (∃i : Nat,V=(i:ℝ)*w) ∨ 2*span<V)
    (old : Option Memo) (page : Option Header) (paired : Paired tag base floor w span pos old page)
    (started : ∀m,old=some m → m.first≤p.lo) (quote_ : Unit → Option ℝ)
    (o : Opening w pos p (NativeClockMachine.enter w pos span p old quote_))
    (registered : ∀f∈(NativeClockMachine.enter w pos span p old quote_).frames,Registered o.entry.origin (.localCell f)) :
    let v := NativeClockMachine.enter w pos span p old quote_
    ∃h,remember page p v=some h ∧ Paired tag base floor w span pos v.saved (some h) ∧
      h.first=o.entry.first ∧ h.origin=o.entry.origin ∧ h.cap=o.entry.cap ∧
      ∀f∈v.frames,∀z,f.slice.Contains z → ∀side matched d price st,
        NativeSavedStack.Shape (resident h side d w price st) h.origin ⟨f.slice,side,matched⟩ := by
  intro v
  have after : Paired tag base floor w span pos v.saved (remember page p v) := keep pos p form reg norm old page paired quote_
  obtain ⟨m,stored⟩ : ∃m,v.saved=some m := by dsimp only [v];rw [o.chosen];exact ⟨_,rfl⟩
  have fields := NativeCappedNormalizedCursor.fields o m stored
  cases found : remember page p v with
  | none =>
    rw [found,stored] at after
    exact False.elim after.1
  | some h =>
    have pair : Paired tag base floor w span pos v.saved (some h) := found ▸ after
    have stamp : NativeSoftBodyWarmOpenings.Created tag base w span pos m h := by
      have cached := pair.1
      rwa [stored] at cached
    have eq := stamp.fields
    have org := eq.2.1.trans fields.2.1
    have cap := eq.2.2.trans fields.2.2
    refine ⟨h,rfl,pair,eq.1.trans fields.1,org,cap,?_⟩
    intro f seen z occupied side matched depth price st
    have face : h.floor≤p.lo ∧ (p.lo=h.floor ∨ OnGrid h.origin w p.lo) := by
      cases prior : old with
      | none =>
        cases page with
        | some bad => rw [prior] at paired;exact False.elim paired.1
        | none =>
          rw [NativeSoftBodyWarmOpenings.opened o] at found
          obtain rfl := Option.some.inj found
          exact ⟨le_rfl,.inl rfl⟩
      | some before =>
        have warm : v=NativeClockMachine.advance w pos p before 0 0 := by simp [v,NativeClockMachine.enter,prior]
        have identical : before.first=m.first := by
          rw [warm] at stored
          have equal := (Option.some.inj (show some _=some m from stored))
          have firstEq := congrArg Memo.first equal
          exact firstEq
        have inTime : p.lo≤m.cap := (le_max_right ..).trans (o.fits.trans ((min_le_right ..).trans fields.2.2.symm.le))
        exact resumed p form reg m h (pair.2 h rfl) eq.1 eq.2.1 stamp.inherits
          (identical ▸ started _ prior) inTime
    exact NativeSoftBodyWarmOpenings.shape o h org cap face.1 face.2 f seen (registered f seen) side matched depth price st occupied

end UndirectedSSSP.NativeSoftBodyResidentClock
