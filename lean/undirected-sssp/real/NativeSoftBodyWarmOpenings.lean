import NativeCappedGridLaunch
import NativeSavedStack
import NativeWarmGrid

/-! The first successful physical opening fixes the inherited lower endpoint
of a warm exit. Subsequent visits read their current faces from the actual
clock frame. A change of inherited floor is an ordinary parent boundary
strictly after initialization and inherits the child grid. -/
noncomputable section
namespace UndirectedSSSP.NativeSoftBodyWarmOpenings

open NativeCuts (Cut)
open NativeClockMachine (Frame Memo Parent Visit)
open NativeAlignment (OnGrid)
open NativeCappedPause (Opening)
open NativeCappedNormalizedCursor (Registered)
open NativeWarmResidency (Entry Status)

local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock

structure Header where
  floor : ℝ
  first : ℝ
  origin : ℝ
  cap : ℝ

def header (p : Parent tag) (m : Memo) : Header :=
  ⟨p.lo,m.first,m.origin,m.cap⟩

/-- Called when the real clock saves its cursor. A deferred group with no
saved cursor allocates nothing. Subsequent parent cells preserve the first
floor even if their own lower endpoint changes. -/
def remember (old : Option Header) (p : Parent tag) (v : Visit w) : Option Header :=
  old.orElse (fun _ => v.saved.map (header p))

theorem opened {w : ℝ} {pos : 0<w} {p : Parent tag} {v : Visit w}
    (o : Opening w pos p v) : remember none p v = some (header p o.entry) := by
  exact (congrArg (remember none p) o.chosen).trans rfl

theorem kept (h : Header) (p : Parent tag) (v : Visit w) :
    remember (some h) p v = some h := rfl

def resident (h : Header) (left : Bool) (depth : Nat) (w price : ℝ) (st : Status) : Entry :=
  ⟨left,depth,h.floor,w,h.cap,price,st⟩

/-- The clock that created a retained header. The initial parent is
erased. The physical page stores only the header and the separately
retained native cursor can change its pending coordinate freely. -/
structure Created (tag : Option ℝ) (parentOrigin w span : ℝ) (pos : 0<w) (m : Memo) (h : Header) : Prop where
  source : ∃ (p : Parent tag) (z : ℝ),
    Registered parentOrigin p ∧ NativeSchedule.Contains p.lo p.hi z ∧
    h=header p (NativeCappedNormalizedCursor.first w pos z span p)
  fields : h.first=m.first ∧ h.origin=m.origin ∧ h.cap=m.cap
  inherits : NativeCappedNormalizedCursor.Carries tag parentOrigin w m

def Cached (tag : Option ℝ) (parentOrigin w span : ℝ) (pos : 0<w) : Option Memo → Option Header → Prop
  | none,none => True
  | some m,some h => Created tag parentOrigin w span pos m h
  | _,_ => False

/-- Advance a real native cursor and update its warm-header page.
Arbitrary repetitions preserve the original opening data even after
exhaustion. The regularity and width relation are supplied at a new
opening by exactly the normalized physical program. -/
theorem step {w span base : ℝ} (pos : 0<w) (p : Parent tag) (old : Option Memo) (page : Option Header)
    (minimum : Unit → Option ℝ) (prior : Cached tag base w span pos old page)
    (reg : Registered base p) (normal : ∀V,tag=some V→(∃i : Nat,V=(i:ℝ)*w) ∨ 2*span<V) :
    let v := NativeClockMachine.enter w pos span p old minimum
    Cached tag base w span pos v.saved (remember page p v) := by
  intro v
  cases old with
  | none =>
    cases page with
    | some => exact False.elim prior
    | none =>
      cases quote_ : minimum () with
      | none => simp [v,NativeClockMachine.enter,quote_,remember,Cached]
      | some z =>
        by_cases ok : p.lo≤z ∧ p.hi.Admits z
        · let m := NativeCappedNormalizedCursor.first w pos z span p
          have drawn : v=NativeClockMachine.advance w pos p m 1 (p.start w pos z span).2 := by
            simp [v,NativeClockMachine.enter,quote_,ok,m,NativeCappedNormalizedCursor.first]
          rw [drawn]
          exact ⟨⟨p,z,reg,ok,rfl⟩,⟨rfl,rfl,rfl⟩,
            (NativeCappedNormalizedCursor.generated base w pos z span p reg ok normal).2.1⟩
        · simp [v,NativeClockMachine.enter,quote_,ok,remember,Cached]
  | some m =>
    cases page with
    | none => exact False.elim prior
    | some h => exact ⟨prior.source,prior.fields,prior.inherits⟩

/-- A live point in the later frame bounds the changed floor by the
permanent cap. Strict change exposes the later nominal coordinate, outside
the initial parent's nominal cell which held the opening offer. -/
theorem inherited_floor {V w parentOrigin a : ℝ} (old now : Frame V) (m : Memo)
    (oldOn : OnGrid parentOrigin V old.nominal) (nowOn : OnGrid parentOrigin V now.nominal)
    (oldFloor : old.slice.lower=max old.nominal a) (nowFloor : now.slice.lower=max now.nominal a)
    (openedHere : old.slice.Contains m.first)
    (forward : old.slice.lower≤now.slice.lower) (within : now.slice.lower≤m.cap)
    (chain : NativeCappedClockRegular.Inherits parentOrigin V w m) :
    now.slice.lower=old.slice.lower ∨ OnGrid m.origin w now.slice.lower := by
  rcases eq_or_lt_of_le forward with same | past
  · exact .inl same.symm
  right
  have bare : a<now.slice.lower := lt_of_le_of_lt (oldFloor ▸ le_max_right ..) past
  have nowEq : now.slice.lower=now.nominal := by
    rw [nowFloor] at bare ⊢
    exact max_eq_left (le_of_lt (lt_of_not_ge fun rev => (not_lt_of_ge (max_eq_right rev).le) bare))
  have oldLt : old.nominal<now.nominal :=
    (le_trans (le_max_left old.nominal a) oldFloor.symm.le).trans_lt (past.trans_eq nowEq)
  obtain ⟨i,same⟩ := oldOn
  have gap := NativeWarmKeys.no_interior old.positive i nowOn
  rw [←same] at gap
  have end_ := gap.resolve_left (not_le.mpr oldLt)
  have contains := (NativeLocalCursor.cell_exact old.active old.nominal old.lo old.hi m.first).mp openedHere
  exact chain _ (nowEq ▸ nowOn) (contains.2.1.trans_le (end_.trans nowEq.symm.le)) within

private theorem frame_fields {w : ℝ} {pos : 0<w} {p : Parent tag} {v : Visit w}
    (o : Opening w pos p v) (f : Frame w) (mem : f∈v.frames) :
    f.lo=p.lo ∧ f.hi=p.hi ∧ f.cap=o.entry.cap := by
  rw [o.chosen] at mem
  obtain ⟨s,_,rfl⟩ := List.mem_map.mp mem
  exact ⟨rfl,rfl,rfl⟩

private theorem cut_ext {a b : Cut ℝ} (eq : ∀z,a.Admits z ↔ b.Admits z) : a=b := by
  have left := ProxyCalendar.endpoint_mono (show a.Included b from fun {z} hit => (eq z).mp hit)
  have right := ProxyCalendar.endpoint_mono (show b.Included a from fun {z} hit => (eq z).mpr hit)
  obtain ⟨x,c⟩ := a
  obtain ⟨y,d⟩ := b
  obtain rfl := le_antisymm (show x≤y from left) right
  cases c <;> cases d <;> first | rfl | exfalso;simpa [Cut.Admits] using eq x

/-- The emitted frame's own registration suffices for the upper face. In
the open-grid case its endpoint cannot be strictly inside the nominal
cell. The other case admits every price up to the permanent closed cap. -/
theorem upper {origin w : ℝ} (f : Frame w) (reg : Registered origin (.localCell f))
    {z : ℝ} (live : f.slice.Contains z) :
    f.slice.rightCut=NativeSchedule.meet (NativeSchedule.lowerCut (f.nominal+w)) ⟨f.cap,true⟩ := by
  obtain ⟨on,regular⟩ := reg
  have bound : ∀{x},f.slice.rightCut.Admits x →
      (NativeSchedule.lowerCut (f.nominal+w)).Admits x ∧ x≤f.cap := by
    intro x hx
    change (NativeSchedule.meet (NativeSchedule.lowerCut (f.nominal+0*w+w))
      (NativeSchedule.meet f.hi ⟨f.cap,true⟩)).Admits x at hx
    rw [zero_mul,add_zero] at hx
    obtain ⟨edge,rest⟩ := (NativeSchedule.meet_iff ..).mp hx
    exact ⟨edge,((NativeSchedule.meet_iff ..).mp rest).2⟩
  apply cut_ext
  intro x
  rw [NativeSchedule.meet_iff]
  constructor
  · exact fun hit => bound hit
  · rintro ⟨edge,cap⟩
    rcases regular with complete | ⟨tag,grid⟩
    · exact f.slice.rightCut.downward (show x≤f.cap from cap) complete
    · obtain ⟨i,at_⟩ := on
      have gap := NativeWarmKeys.no_interior f.positive i grid
      rw [←at_] at gap
      have before : z<f.slice.rightCut.endpoint := by simpa [Cut.Admits,tag] using live.2
      have left := (NativeLocalCursor.cell_exact f.active f.nominal f.lo f.hi z).mp live
      have end_ := gap.resolve_left (not_le.mpr (left.1.trans_lt before))
      simpa [Cut.Admits,tag] using (lt_of_not_ge edge).trans_le end_

/-- Every actually emitted frame obtains the saved-key shape from the
physical grid registration and the first-parent floor retained in its
header. The observer's matching and side flags do not affect either face. -/
theorem shape {w : ℝ} {pos : 0<w} {p : Parent tag} {v : Visit w} (o : Opening w pos p v)
    (h : Header) (origin : h.origin=o.entry.origin) (cap : h.cap=o.entry.cap)
    (floor : h.floor≤p.lo) (aligned : p.lo=h.floor ∨ OnGrid h.origin w p.lo)
    (f : Frame w) (mem : f∈v.frames) (reg : Registered o.entry.origin (.localCell f))
    (left matched : Bool) (depth : Nat) (price : ℝ) (st : Status) {z : ℝ} (live : f.slice.Contains z) :
    NativeSavedStack.Shape (resident h left depth w price st) h.origin ⟨f.slice,left,matched⟩ := by
  obtain ⟨lo,_,fcap⟩ := frame_fields o f mem
  have on : OnGrid h.origin w f.nominal := origin ▸ reg.1
  have nom : f.slice.nominal=f.nominal := by simp [NativeClockMachine.Frame.slice,NativeLocalCursor.cell,NativeSchedule.clipped]
  refine ⟨nom.symm ▸ on,?_,?_⟩
  · change max (f.nominal+0*w) f.lo=max f.slice.nominal h.floor
    rw [nom,lo,zero_mul,add_zero]
    rcases aligned with same | aligned
    · rw [same]
    · obtain ⟨i,idx⟩ := on
      have sep := NativeWarmKeys.no_interior pos i aligned
      rw [←idx] at sep
      have inside := (NativeLocalCursor.cell_exact f.active f.nominal f.lo f.hi z).mp live
      have below : p.lo≤f.nominal :=
        sep.resolve_right (not_le_of_gt (lo.symm.le.trans (inside.2.2.1) |>.trans_lt inside.2.1))
      rw [max_eq_left below,max_eq_left (floor.trans below)]
  · change f.slice.rightCut=NativeSchedule.meet (NativeSchedule.lowerCut (f.slice.nominal+w)) ⟨h.cap,true⟩
    rw [nom,cap,←fcap]
    exact upper f reg live


/-- Ordinary boundaries between two occupied temporal cells of the same
persistent clock, including cells emitted across two parent resumes. -/
theorem crossed {origin w floor : ℝ} (old now : Frame w)
    (oldReg : Registered origin (.localCell old)) (newReg : Registered origin (.localCell now))
    (oldFloor : old.slice.lower=max old.nominal floor) (nowFloor : now.slice.lower=max now.nominal floor)
    (sameCap : old.cap=now.cap) (earlier : NativeCursorPlan.Before old.slice now.slice)
    (occupied : old.slice.rightCut.Admits old.slice.lower)
    (later : now.slice.rightCut.Admits now.slice.lower) :
    now.slice.lower=now.nominal ∧ OnGrid origin w now.slice.lower ∧
    old.slice.rightCut=NativeSchedule.lowerCut (old.nominal+w) ∧ OnGrid origin w (old.nominal+w) := by
  have strict : old.slice.lower<now.slice.lower := lt_of_not_ge (earlier occupied)
  have newBare : now.slice.lower=now.nominal := by
    rcases le_total floor now.nominal with yes | no
    · rw [nowFloor,max_eq_left yes]
    · exfalso
      rw [nowFloor,max_eq_right no] at strict
      exact (not_lt_of_ge (oldFloor ▸ le_max_right ..)) strict
  have physical := upper old oldReg (z:=old.slice.lower) ⟨le_rfl,occupied⟩
  have bound := (NativeLocalCursor.cell_exact now.active now.nominal now.lo now.hi now.slice.lower).mp ⟨le_rfl,later⟩
  have enough : old.nominal+w≤old.cap := by
    by_contra! short
    have closes : old.slice.rightCut.Admits old.cap := physical ▸
      (NativeSchedule.meet_iff ..).mpr ⟨not_le.mpr short,le_rfl⟩
    exact (earlier closes) (sameCap ▸ bound.2.2.2.2)
  refine ⟨newBare,newBare ▸ newReg.1,?_,NativeCappedClockRegular.successor oldReg.1⟩
  rw [physical]
  apply cut_ext
  intro z
  rw [NativeSchedule.meet_iff]
  exact ⟨And.left,fun h => ⟨h,(lt_of_not_ge h).le.trans enough⟩⟩

/-- Both ordinary faces can be read directly from a pair emitted by the
actual clock call. No information about the cursor's first inherited
endpoint is required when the pair came from a single call. -/
theorem crossed_run {w : ℝ} (pos : 0<w) (span : ℝ) (p : Parent tag) (old : Option Memo)
    (minimum : Unit → Option ℝ) (origin : ℝ) (a b : Frame w)
    (reg : ∀f∈(NativeClockMachine.enter w pos span p old minimum).frames,Registered origin (.localCell f))
    (pair : [a,b].Sublist (NativeClockMachine.enter w pos span p old minimum).frames) :
    b.slice.lower=b.nominal ∧ OnGrid origin w b.slice.lower ∧
    a.slice.rightCut=NativeSchedule.lowerCut (a.nominal+w) ∧ OnGrid origin w (a.nominal+w) := by
  let v := NativeClockMachine.enter w pos span p old minimum
  have ma : a∈v.frames := pair.subset (by simp)
  have mb : b∈v.frames := pair.subset (by simp)
  have order := NativeClockMachine.ordered w pos span p old minimum
  have fields (m : Memo) (tests setup : Nat)
      (eq : v=NativeClockMachine.advance w pos p m tests setup) (f : Frame w) (seen : f∈v.frames) :
      f.slice.lower=max f.nominal p.lo ∧ f.cap=m.cap := by
    rw [eq] at seen
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp seen
    refine ⟨?_,rfl⟩
    simp [NativeClockMachine.Frame.slice,NativeLocalCursor.cell,NativeSchedule.clipped]
  have common : ∃m t s,v=NativeClockMachine.advance w pos p m t s := by
    cases old with
    | some m => exact ⟨m,0,0,rfl⟩
    | none =>
      cases quoted : minimum () with
      | none => simp [v,NativeClockMachine.enter,quoted] at ma
      | some z =>
        by_cases yes : p.lo≤z ∧ p.hi.Admits z
        · exact ⟨NativeCappedNormalizedCursor.first w pos z span p,1,(p.start w pos z span).2,by
            simp [v,NativeClockMachine.enter,NativeCappedNormalizedCursor.first,quoted,yes]⟩
        · simp [v,NativeClockMachine.enter,quoted,yes] at ma
  obtain ⟨m,t,s,eq⟩ := common
  obtain ⟨la,ca⟩ := fields m t s eq a ma
  obtain ⟨lb,cb⟩ := fields m t s eq b mb
  exact crossed a b (reg _ ma) (reg _ mb) la lb (ca.trans cb.symm)
    ((List.pairwise_cons.mp (order.forward.sublist pair)).1 b List.mem_cons_self)
    (order.inside a ma).2.2 (order.inside b mb).2.2

/-- An intervening path of real clock openings. Every link stores the
parent frame at initialization, its actual accepted quote and its measured
lifetime cap. Bounds by the two surrounding observations keep that link
alive across the shallow boundary. -/
inductive Chain (before after : ℝ) : ℝ → ℝ → ℝ → ℝ → Prop where
  | here (origin w : ℝ) : Chain before after origin w origin w
  | child {origin V parentOrigin parentWidth} (prior : Chain before after origin V parentOrigin parentWidth)
      (f : Frame parentWidth) (registered : Registered parentOrigin (.localCell f))
      (w : ℝ) (pos : 0<w) (quote_ span : ℝ) (accepted : f.slice.Contains quote_)
      (normal : (∃i : Nat,parentWidth=(i:ℝ)*w) ∨ 2*span<parentWidth)
      (started : quote_≤before) (alive : after≤min (quote_+span) f.cap) :
      Chain before after origin V ((Parent.localCell f).start w pos quote_ span).1 w

theorem Chain.transport {before after src V dst w : ℝ} (c : Chain before after src V dst w)
    {x : ℝ} (on : OnGrid src V x) (past : before<x) (future : x≤after) : OnGrid dst w x := by
  induction c with
  | here => exact on
  | child prior f registered w pos q span accepted normal started alive ih =>
    exact NativeCappedClockRegular.child f _ w registered.1 pos q span accepted normal x ih
      (started.trans_lt past) (future.trans alive)

/-- Propagate the ordinary shallow exit through every actual opening
between it and the deeper owner. Temporal position uses the serial log
of the three selected events, including equality with an open endpoint. -/
theorem bracketed {g : MarkTree.Tree ℝ} {lo : ℝ} {hi : Cut ℝ} (plan : NativeSchedule.Plan σ g lo hi)
    (idx : NativeCutPatches.Index g) (spine : NativeWarmPaths.Spine g) (serial : Nat) (state : σ)
    {before middle after : NativeCutPatches.Visit g}
    (order : [before,middle,after].Sublist (NativeCutPatches.run plan idx serial state).2)
    (first : spine.position middle.path.site<spine.position before.path.site)
    (last : spine.position middle.path.site<spine.position after.path.site)
    {origin width dst w boundary : ℝ}
    (exit_ : (NativeWarmProjection.projected spine middle).cut=NativeSchedule.lowerCut boundary)
    (ordinary : OnGrid origin width boundary) (chain : Chain before.event.key after.event.key origin width dst w) :
    OnGrid dst w boundary := by
  obtain ⟨left,right⟩ := NativeWarmBrackets.bracketed_keys plan idx spine serial state order first last
  rw [exit_] at left right
  exact chain.transport ordinary (lt_of_not_ge left) (le_of_not_gt (fun lt => right (not_le.mpr lt)))

end UndirectedSSSP.NativeSoftBodyWarmOpenings
