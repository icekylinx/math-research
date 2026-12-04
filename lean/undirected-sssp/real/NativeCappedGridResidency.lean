import NativeCappedWaitingLaunch

/-! The saved real cache carries a parent grid witness in addition to
the native retirement and ownership invariant. A fresh request receives
no witness from outside the clock. -/
noncomputable section
namespace UndirectedSSSP.NativeCappedGridResidency
open scoped NNReal
open NativeColdProgram (Program Group Saved fresh)
open NativeColdOffers (Handles)
open NativeClockMachine (Parent)
open NativeCappedShape (Own Shape Valid embed)
open NativeClockGaps (Anchors)
open NativeSplitBlocks (Index)
open MarkTree (Site)
open OriginalOutput (Graph)
local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock
variable {A V I : Type} {G : Graph V ℝ≥0 I} {pts : Anchors A V}
variable (slots : Handles A h) (leaders : Array (Index h))

def Normal : (k : Nat) → {t : MarkTree.Tree ℝ} → Program G pts h k t → Option ℝ → Prop
  | 0,_,_,_ => True
  | _+1,_,.inl _,_ => True
  | k+1,_,.inr g,tag =>
    (∀v,tag=some v→(∃n:Nat,v=(n:ℝ)*g.width) ∨ 2*g.reserve<v) ∧ ∀i,Normal k (g.child i) (some g.width)

def Kept : (k : Nat) → {t : MarkTree.Tree ℝ} → (p : Program G pts h k t) → (name : Site t → Option A) →
    Shape slots leaders k p name → Option ℝ → ℝ → ℝ → ℝ → Saved k p → (A → Bool) → Prop
  | 0,_,_,_,_,_,_,_,_,_,_ => True
  | _+1,_,.inl _,_,_,_,_,_,_,_,_ => True
  | k+1,_,.inr g,name,shape,tag,base,bound,cap,mem,fin =>
    Valid slots leaders (k+1) (.inr g) name shape bound cap mem fin ∧
    ∃m,mem.cursor=some m ∧ NativeCappedNormalizedCursor.Stored tag base g.width cap bound m ∧
      NativeCappedCheckpoint.Stored shape.1.bands (NativeCappedChildService.home g name)
        (fun i child ended => child.1=i ∧ Kept k (g.child child.1) (name ∘ embed (g.route child.1)) (shape.2 child.1)
          (some g.width) m.origin bound m.cap child.2 ended) mem.opened mem.items fin

theorem valid (k : Nat) {t} (p : Program G pts h k t) (name : Site t → Option A) (shape : Shape slots leaders k p name)
    (tag base bound cap mem fin) (kept : Kept slots leaders k p name shape tag base bound cap mem fin) :
    Valid slots leaders k p name shape bound cap mem fin := by
  cases k with
  | zero => trivial
  | succ k => cases p with
    | inl => trivial
    | inr => exact kept.1

theorem localKept (k : Nat) {t} (p : Program G pts h k t) (name : Site t → Option A) (shape : Shape slots leaders k p name)
    (tag base bound cap mem) {a b : A→Bool} (stable : ∀x,Own name x→b x=a x)
    (old : Kept slots leaders k p name shape tag base bound cap mem a) :
    Kept slots leaders k p name shape tag base bound cap mem b := by
  induction k generalizing t tag base bound cap a b with
  | zero => trivial
  | succ k ih => cases p with
    | inl => trivial
    | inr g =>
      obtain ⟨valid_,m,here,grid,stock⟩ := old
      refine ⟨NativeCappedShape.localValid slots leaders _ _ _ _ _ _ _ stable valid_,m,here,grid,?_⟩
      apply NativeCappedCheckpoint.localStore _ _ _ _ _ stock
      · rintro _ ⟨i,child⟩ a b stable ⟨rfl,good⟩
        exact ⟨rfl,ih _ _ _ _ _ _ _ _ stable good⟩
      · rintro i x ⟨v,named⟩
        exact stable x ⟨embed (g.route i) v,named⟩

def Request (k : Nat) {t} (p : Program G pts h k t) (name : Site t → Option A) (shape : Shape slots leaders k p name)
    (base : ℝ) (window : Parent tag) (mem : Saved k p) (fin : A→Bool) : Prop :=
  (∃z,mem=fresh k p z ∧ NativeSchedule.Contains window.lo window.hi z ∧ ∀a,Own name a→fin a=false) ∨
    Kept slots leaders k p name shape tag base window.lo window.cap mem fin

theorem plain (k : Nat) {t} (p : Program G pts h k t) (name : Site t → Option A) (shape : Shape slots leaders k p name)
    (base : ℝ) (window : Parent tag) (mem : Saved k p) (fin : A→Bool)
    (req : Request slots leaders k p name shape base window mem fin) :
    NativeCappedChildService.Request slots leaders k p name shape window mem fin :=
  req.imp_right (valid slots leaders k p name shape tag base window.lo window.cap mem fin)

def parked (g : Group G pts h (Program G pts h k) t) (name : Site t → Option A) (shape : Shape slots leaders (k+1) (.inr g) name)
    (base bound cap : ℝ) : NativeCappedSpatial.MemoOK A (NativeCappedChildService.Memo g) g.count :=
  fun i child fin => child.1=i ∧ Kept slots leaders k (g.child child.1) (name ∘ embed (g.route child.1)) (shape.2 child.1) (some g.width) base bound cap child.2 fin

theorem localPark (g : Group G pts h (Program G pts h k) t) (name : Site t → Option A) (shape : Shape slots leaders (k+1) (.inr g) name)
    (base bound cap : ℝ) : NativeCappedSpatial.Local (NativeCappedChildService.home g name) (parked slots leaders g name shape base bound cap) := by
  rintro _ ⟨i,child⟩ a b same ⟨rfl,good⟩
  exact ⟨rfl,localKept slots leaders k _ _ _ _ _ _ _ _ same good⟩

end UndirectedSSSP.NativeCappedGridResidency
