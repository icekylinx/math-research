import NativeCappedClockRegular

/-! A live clock remembers its actual opening offer and the origin
of its parent's lifetime grid in an erased invariant. Normalization
is used once when opening. Later calls reuse the saved origin, cap,
and pending nominal coordinate. -/
noncomputable section
namespace UndirectedSSSP.NativeCappedNormalizedCursor
open NativeClockMachine (Frame Parent Memo Visit)
open NativeAlignment (OnGrid)
open NativeCursorAlignment (ParentCut)
open NativeCappedClockRegular (Inherits)
open NativeCappedPause (Opening)
open NativeCuts (Cut)
local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock

def Registered (parentOrigin : ℝ) : {tag : Option ℝ} → Parent tag → Prop
  | _,.root _ hi => hi.Admits hi.endpoint
  | some v,.localCell f => OnGrid parentOrigin v f.nominal ∧ ParentCut f.active parentOrigin f.slice.rightCut

def Carries (tag : Option ℝ) (parentOrigin w : ℝ) (m : Memo) := ∀v,tag=some v→Inherits parentOrigin v w m

structure Stored (tag : Option ℝ) (parentOrigin w parentCap bound : ℝ) (m : Memo) : Prop where
  cap : m.cap≤parentCap
  first : m.first≤bound
  inherits : Carries tag parentOrigin w m
  nominal : ∀a,m.next=some a→OnGrid m.origin w a

def first (w : ℝ) (pos : 0<w) (z reserve : ℝ) (p : Parent tag) : Memo :=
  let start := p.start w pos z reserve
  ⟨z,start.1,min (z+reserve) p.cap,some start.1⟩

theorem generated (parentOrigin w : ℝ) (pos : 0<w) (z reserve : ℝ) (p : Parent tag) (reg : Registered parentOrigin p)
    (accepted : NativeSchedule.Contains p.lo p.hi z)
    (normalized : ∀v,tag=some v→(∃i : Nat,v=(i:ℝ)*w) ∨ 2*reserve<v) :
    let m := first w pos z reserve p
    m.cap≤p.cap ∧ Carries tag parentOrigin w m ∧ ∀a,m.next=some a→OnGrid m.origin w a := by
  intro m
  refine ⟨min_le_right ..,?_,?_⟩
  · cases p with
    | root => intro v impossible;cases impossible
    | @localCell v f =>
      intro pitch eq
      obtain rfl := Option.some.inj eq
      exact NativeCappedClockRegular.child f parentOrigin w reg.1 pos z reserve accepted (normalized v rfl)
  · intro a eq
    obtain rfl := Option.some.inj eq
    exact ⟨0,by simp [m,first]⟩

theorem ordinary (parentOrigin w : ℝ) (pos : 0<w) (p : Parent tag) (m : Memo) (reg : Registered parentOrigin p)
    (cap : m.cap≤p.cap) (inherited : Carries tag parentOrigin w m) (firstSeen : p.hi.Admits m.first) :
    ParentCut ⟨w,pos,m.cap⟩ m.origin p.hi := by
  cases p with
  | root lo hi => exact .inl (hi.downward cap reg)
  | @localCell v f =>
    exact NativeCappedClockRegular.parent rfl (inherited v rfl) cap reg.2 firstSeen

theorem fields {w : ℝ} {pos : 0<w} {p : Parent tag} {v : Visit w} (o : Opening w pos p v) (m : Memo)
    (saved : v.saved=some m) : m.first=o.entry.first ∧ m.origin=o.entry.origin ∧ m.cap=o.entry.cap := by
  rw [o.chosen] at saved
  obtain rfl := Option.some.inj saved
  exact ⟨rfl,rfl,rfl⟩

theorem descend {w : ℝ} {pos : 0<w} {p : Parent tag} {v : Visit w} (o : Opening w pos p v)
    (base : ℝ) (reg : Registered base p) (pass : Carries tag base w o.entry) (firstSeen : p.hi.Admits o.entry.first)
    (nominal : OnGrid o.entry.origin w o.at_) :
    (∀f∈v.frames,Registered o.entry.origin (Parent.localCell f)) ∧
    (∀m,v.saved=some m→Stored tag base w p.cap p.hi.endpoint m) ∧
    ∀m,v.saved=some m→∀b,m.next=some b→NativeCappedGroupWaiting.close w o.at_ v.frames≤b := by
  have cut := ordinary base w pos p o.entry reg o.cap pass firstSeen
  have schedule := NativeCappedClockRegular.regular_frames o nominal cut
  refine ⟨schedule.2,?_,fun m saved b live => NativeCappedRetainedDebits.closes o nominal m b saved live cut⟩
  intro m saved
  obtain ⟨first_,same,cap⟩ := fields o m saved
  refine ⟨cap.le.trans o.cap,first_.le.trans (NativeSchedule.accepted_le firstSeen),?_,?_⟩
  · intro v eq z on earlier bound
    rw [same]
    exact pass v eq z on (first_ ▸ earlier) (cap ▸ bound)
  · intro a current
    rw [same]
    exact schedule.1 m saved a current

theorem resumed {w : ℝ} {pos : 0<w} {p : Parent tag} {v : Visit w} (o : Opening w pos p v)
    (base : ℝ) (reg : Registered base p) (record : Stored tag base w p.cap p.lo o.entry) (inhabited : p.hi.Admits p.lo) :
    (∀f∈v.frames,Registered o.entry.origin (Parent.localCell f)) ∧
    (∀m,v.saved=some m→Stored tag base w p.cap p.hi.endpoint m) ∧
    ∀m,v.saved=some m→∀b,m.next=some b→NativeCappedGroupWaiting.close w o.at_ v.frames≤b :=
  descend o base reg record.inherits (p.hi.downward record.first inhabited) (record.nominal _ o.cursor)

end UndirectedSSSP.NativeCappedNormalizedCursor
