import NativeSoftBodyPacketReturns

/-! A child's interface across physical frames. A virgin packet can
start once, a resident consumes its unique predecessor's memo, and a
retired packet never becomes reachable by a subsequent frame. -/
noncomputable section
namespace UndirectedSSSP.NativeSoftBodyPacketStream
open scoped NNReal
open NativeColdOrder (Service Item Acc)
open NativeCappedCallTrace (Call)
open NativeColdPhysical (State)
open NativeColdProgram (Loop)
open NativeColdOffers (Handles)
open NativeClockMachine (Frame)
open NativeColdPivot (Directory)
open NativeClockGaps (Anchors)
open NativeSplitBlocks (Index)
open OriginalOutput (Graph)

structure Turn (M C : Type) where
  fresh : Bool
  input : M
  output : Option M
  call : C

inductive Slot (M : Type) where
  | virgin
  | resident (m : M)
  | retired

def Slot.used : Slot M→Nat
  | .virgin => 0
  | _ => 1

def Slot.memo : Slot M→List M
  | .resident m => [m]
  | _ => []

def finish : Option M→Slot M
  | none => .retired
  | some m => .resident m

def allowed (s : Slot M) (a : Turn M C) := match s with
  | .retired => False
  | .virgin => a.fresh=true
  | .resident v => a.fresh=false ∧ a.input=v

inductive Chain : Slot M→List (Turn M C)→Slot M→Prop where
  | stop (s) : Chain s [] s
  | next {s a xs t} : allowed s a→Chain (finish a.output) xs t→Chain s (a::xs) t

theorem Chain.join {s m t : Slot M} (before : Chain s xs m) (after_ : Chain m ys t) : Chain s (xs++ys) t := by
  induction before with
  | stop => exact after_
  | next rule _ ih => exact .next rule (ih after_)

def prior (a : Turn M C) := if a.fresh then none else some a.input

private theorem width (xs : List (Turn M C)) :
    xs.length=(xs.filter Turn.fresh).length+(xs.filterMap prior).length := by
  induction xs with
  | nil => rfl
  | cons a xs ih => cases f : a.fresh <;> simp [f,prior,List.filterMap_cons,ih] <;> omega

theorem frame {b : Nat} (small : b≤1) (s : Slot M) (xs : List (Turn M C))
    (starts : s.used+(xs.filter Turn.fresh).length=b)
    (inputs : xs.filterMap prior=s.memo) (outputs : xs.filterMap Turn.output=ms) :
    ∃t,Chain s xs t ∧ t.used=b ∧ t.memo=ms := by
  have size := width xs
  rw [inputs] at size
  have short : xs.length≤1 := by cases s <;> simp [Slot.used,Slot.memo] at starts size <;> omega
  cases xs with
  | nil =>
    refine ⟨s,.stop _,?_,?_⟩
    · simpa using starts
    · exact inputs.symm.trans outputs
  | cons a tail =>
    obtain rfl : tail=[] := List.length_eq_zero_iff.mp (Nat.le_antisymm (Nat.le_of_succ_le_succ short) (Nat.zero_le _))
    have legal : allowed s a := by
      cases s <;> cases f : a.fresh <;> simp [allowed,Slot.used,Slot.memo,prior,f,List.filterMap_cons] at starts inputs ⊢ <;> first | assumption | omega
    have new : (finish a.output).used=b := by
      cases s <;> cases f : a.fresh <;> cases e : a.output <;> simp [Slot.used,Slot.memo,allowed,finish,prior,f,e,List.filterMap_cons] at starts legal ⊢ <;> omega
    have memo : (finish a.output).memo=ms := by
      cases e : a.output <;> simp [Slot.memo,finish,e,List.filterMap_cons] at outputs ⊢ <;> exact outputs
    exact ⟨_,.next legal (.stop _),new,memo⟩

variable {A T M V I : Type} [DecidableEq A] {G : Graph V ℝ≥0 I} {pts : Anchors A V}
variable (slots : Handles A h) (leaders : Array (Index h)) (gaps : NativeGapRelease.Children G pts m)
variable (d : Directory h m) (services : Frame w→Service A T g h m M)

def move (f : Frame w) (z : NativeSoftBodyPacketReturns.Tagged A T M g h m) :
    Turn M (Frame w × Call A T M g h m) :=
  ⟨z.1,z.2.memo,((services f).visit z.2.index z.2.memo z.2.before).2,f,z.2⟩

def batch (i : Fin (m+1)) (f : Frame w) (s : Loop A T g h m M) :=
  let raw := NativeSoftBodyPacketReturns.trace (NativeColdForce.step slots leaders gaps d f) d (services f)
    s.items ⟨s.physical,s.opened,[],0,0,0,0⟩
  (raw.filter (fun z => z.2.index=i)).map (move services f)

def frames (i : Fin (m+1)) : List (Frame w)→Loop A T g h m M→List (Turn M (Frame w × Call A T M g h m))
  | [],_ => []
  | f::fs,s => batch slots leaders gaps d services i f s++
      frames i fs (NativeCappedProbeLedger.advance slots leaders gaps d services ⟨s,{}⟩ f).current

theorem projection (i : Fin (m+1)) (f : Frame w) (xs : List (NativeSoftBodyPacketReturns.Tagged A T M g h m)) :
    let moves := (xs.filter (fun z => z.2.index=i)).map (move services f)
    (moves.filter Turn.fresh).length=(xs.filter (NativeSoftBodyPacketReturns.newborn i)).length ∧
    moves.filterMap prior=xs.filterMap (NativeSoftBodyPacketReturns.resume_ i) ∧
    moves.filterMap Turn.output=(xs.map Prod.snd).filterMap (NativeSoftBodyPacketReturns.returned (services f) i) ∧
    moves.map Turn.call=((xs.map (fun z => (f,z.2))).filter (fun z => z.2.index=i)) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    dsimp only at ih ⊢
    obtain ⟨len,in_,out,refs⟩ := ih
    by_cases eq : x.2.index=i <;> cases b : x.1 <;>
      simp [eq,move,b,NativeSoftBodyPacketReturns.newborn,NativeSoftBodyPacketReturns.resume_,
        NativeSoftBodyPacketReturns.returned,prior,len,in_,out,refs,List.filterMap_cons]

theorem physical (i : Fin (m+1)) (fs : List (Frame w)) (s : Loop A T g h m M) :
    (frames slots leaders gaps d services i fs s).map Turn.call=
      (NativeCappedCallTrace.frames d slots leaders gaps services fs s).filter (fun x => x.2.index=i) := by
  induction fs generalizing s with
  | nil => rfl
  | cons f fs ih =>
    let rule := NativeColdForce.step (T:=T) (g:=g) slots leaders gaps d f
    let a : Acc A T g h m M := ⟨s.physical,s.opened,[],0,0,0,0⟩
    let raw := NativeSoftBodyPacketReturns.trace rule d (services f) s.items a
    have spec := (projection services i f raw).2.2.2
    have code := NativeSoftBodyPacketReturns.calls rule d (services f) s.items a
    have proj : raw.map (fun z => (f,z.2))=(NativeCappedCallTrace.sweep rule d (services f) s.items a).map (fun z => (f,z)) := by
      rw [←code,List.map_map];rfl
    rw [frames,NativeCappedCallTrace.frames,List.map_append,List.filter_append,ih]
    exact congrArg (·++_) (spec.trans (congrArg (List.filter _) proj))

theorem actual (i : Fin (m+1)) (fs : List (Frame w)) (s : Loop A T g h m M)
    (u : Turn M (Frame w × Call A T M g h m)) (mem : u∈frames slots leaders gaps d services i fs s) :
    u.call.2.index=i ∧ u.input=u.call.2.memo ∧ u.output=((services u.call.1).visit i u.input u.call.2.before).2 ∧
    (u.fresh=true→∃p : NativeColdPivot.Pivot A h m,p.index=i ∧ u.input=(services u.call.1).first p) := by
  induction fs generalizing s with
  | nil => contradiction
  | cons f fs ih =>
    rcases List.mem_append.mp mem with head|tail
    · obtain ⟨z,inside,rfl⟩ := List.mem_map.mp head
      obtain ⟨seen,hit⟩ := List.mem_filter.mp inside
      have id : z.2.index=i := of_decide_eq_true hit
      refine ⟨id,rfl,?_,?_⟩
      · exact congrArg (fun j => ((services f).visit j z.2.memo z.2.before).2) id
      · intro fresh
        obtain ⟨b,c⟩ := z
        change b=true at fresh;subst b
        obtain ⟨p,eq,same⟩ := NativeSoftBodyPacketReturns.born _ _ _ _ _ c seen
        exact ⟨p,eq.symm.trans id,same⟩
    · exact ih _ tail

theorem stream (i : Fin (m+1)) (fs : List (Frame w)) (s : Loop A T g h m M) (slot : Slot M)
    (bit : NativeSoftBodyPacketStarts.used s.opened i=slot.used)
    (ms : s.items.filterMap (NativeSoftBodyPacketReturns.read i)=slot.memo) :
    let final_ := NativeCappedProgram.frames slots leaders gaps d services fs s
    ∃t,Chain slot (frames slots leaders gaps d services i fs s) t ∧
      NativeSoftBodyPacketStarts.used final_.opened i=t.used ∧ final_.items.filterMap (NativeSoftBodyPacketReturns.read i)=t.memo := by
  induction fs generalizing s slot with
  | nil => exact ⟨slot,.stop _,bit,ms⟩
  | cons f fs ih =>
    let rule := NativeColdForce.step (T:=T) (g:=g) slots leaders gaps d f
    let srv := services f
    let a : Acc A T g h m M := ⟨s.physical,s.opened,[],0,0,0,0⟩
    let raw := NativeSoftBodyPacketReturns.trace rule d srv s.items a
    let next := (NativeCappedProbeLedger.advance slots leaders gaps d services ⟨s,{}⟩ f).current
    let moves := batch slots leaders gaps d services i f s
    let ticks := NativeSoftBodyPacketStarts.used next.opened i
    have small : ticks≤1 := by unfold ticks NativeSoftBodyPacketStarts.used;split <;> decide
    have law := NativeSoftBodyPacketStarts.sweep rule d srv (fun r bits state => (NativeCappedMarks.actual slots gaps d f leaders r bits state).2) i s.items a
    obtain ⟨count,ins,outs,_⟩ := projection services i f raw
    have paid : slot.used+(moves.filter Turn.fresh).length=ticks := by
      rw [←bit,show (moves.filter Turn.fresh).length=_ from count,NativeSoftBodyPacketReturns.fresh]
      exact law
    have old : moves.filterMap prior=slot.memo := ins.trans ((NativeSoftBodyPacketReturns.incoming rule d srv i s.items a).trans ms)
    have next_ : moves.filterMap Turn.output=next.items.filterMap (NativeSoftBodyPacketReturns.read i) := by
      rw [show moves.filterMap Turn.output=_ from outs,show raw.map Prod.snd=_ from NativeSoftBodyPacketReturns.calls rule d srv s.items a]
      exact (NativeSoftBodyPacketReturns.outgoing rule d srv i s.items s.opened s.physical).symm
    obtain ⟨middle,one,mc,mm⟩ := frame small slot moves paid old next_
    obtain ⟨t,more,tc,tm⟩ := ih next middle mc.symm mm.symm
    exact ⟨t,one.join more,tc,tm⟩

end UndirectedSSSP.NativeSoftBodyPacketStream
