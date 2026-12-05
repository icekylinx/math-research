import NativeSoftBodyHeaderPresence
import NativeSoftBodyPacketReturns

/-! A retained physical memo that needs a packet header either inherited
that need from the incoming hot items, or contains an actual first save
in this execution. The recursive predicate over memos is proof-only. -/
noncomputable section
set_option maxHeartbeats 2200000
namespace UndirectedSSSP.NativeSoftBodyMemoHeaders
open scoped NNReal
open NativeColdProgram (Program Group Loop Window Saved fresh)
open NativeColdOrder (Item Service Acc)
open NativeColdPhysical (State)
open NativeColdGeometry (View)
open NativeColdBuild (Packet)
open NativeClockPhysical (Path)
open NativeColdOffers (Handles)
open NativeClockMachine (Frame)
open NativeClockGaps (Anchors)
open NativeSplitBlocks (Index)
open NativeSoftBodyPacketReturns (read trace resume_ returned)
open NativeSoftBodyFirstSave (Writes)
open NativeCappedCallTrace (Call)
open OriginalOutput (Graph)

def Stock (want : M→Prop) (xs : List (Item M h m)) :=
  ∃i x,x∈xs.filterMap (read i) ∧ want x

theorem input (rule : NativeCappedSweep.Step A T t h m) (d : NativeColdPivot.Directory h m)
    (srv : Service A T t h m M) (xs : List (Item M h m)) (a : Acc A T t h m M)
    (c : Call A T M t h m) (used : c∈NativeCappedCallTrace.sweep rule d srv xs a) :
    (∃p,c.memo=srv.first p) ∨ c.memo∈xs.filterMap (read c.index) := by
  rw [←NativeSoftBodyPacketReturns.calls rule d srv xs a] at used
  obtain ⟨⟨flag,event⟩,inside,rfl⟩ := List.mem_map.mp used
  cases flag with
  | true =>
    obtain ⟨p,_,born⟩ := NativeSoftBodyPacketReturns.born rule d srv xs a event inside
    exact Or.inl ⟨p,born⟩
  | false =>
    right
    rw [←NativeSoftBodyPacketReturns.incoming rule d srv event.index xs a]
    exact List.mem_filterMap.mpr ⟨_,inside,by simp [resume_]⟩

variable {A T V I : Type} [DecidableEq A] {G : Graph V ℝ≥0 I} {pts : Anchors A V}
variable (slots : Handles A h) (leaders : Array (Index h)) (business : NativeCappedKernel.Visitor A T full h)
variable (gaps : NativeGapRelease.Children G pts m) (dir : NativeColdPivot.Directory h m)
variable (services : Frame w → Service A T full h m M) (want : M→Prop)

def Gain (srv : Service A T t h m M) (want : M→Prop) (c : Call A T M t h m) :=
  ¬want c.memo ∧ ∃v,(srv.visit c.index c.memo c.before).2=some v ∧ want v

theorem one (f : Frame w) (s : Loop A T full h m M) (born : ∀p,¬want ((services f).first p))
    (after_ : Stock want (NativeCappedProbeLedger.advance slots leaders gaps dir services ⟨s,{}⟩ f).current.items) :
    Stock want s.items ∨ ∃e,e∈NativeCappedCallTrace.frame (NativeColdForce.step slots leaders gaps dir f) dir
      (services f) s.items s.opened s.physical ∧ Gain (services f) want e := by
  let rule := NativeColdForce.step (T:=T) (g:=full) slots leaders gaps dir f
  obtain ⟨i,v,held,needed⟩ := after_
  change v∈(NativeCappedSweep.frame rule dir (services f) s.items s.opened s.physical).2.filterMap (read i) at held
  rw [NativeSoftBodyPacketReturns.outgoing] at held
  obtain ⟨e,listed,chose⟩ := List.mem_filterMap.mp held
  have ret : ((services f).visit e.index e.memo e.before).2=some v := by
    unfold returned at chose
    split at chose
    · exact chose
    · contradiction
  by_cases already : want e.memo
  · have source := input rule dir (services f) s.items ⟨s.physical,s.opened,[],0,0,0,0⟩ e listed
    rcases source with ⟨p,fresh_⟩|hot
    · exact False.elim (born p (fresh_ ▸ already))
    · exact Or.inl ⟨e.index,e.memo,hot,already⟩
  · exact Or.inr ⟨e,listed,already,v,ret,needed⟩

theorem frames (fs : List (Frame w)) (s : Loop A T full h m M) (born : ∀f p,¬want ((services f).first p))
    (after_ : Stock want (NativeCappedProgram.frames slots leaders gaps dir services fs s).items) :
    Stock want s.items ∨ ∃f e,(f,e)∈NativeCappedCallTrace.frames dir slots leaders gaps services fs s ∧ Gain (services f) want e := by
  induction fs generalizing s with
  | nil => exact Or.inl after_
  | cons f fs ih =>
    let next := (NativeCappedProbeLedger.advance slots leaders gaps dir services ⟨s,{}⟩ f).current
    change Stock want (NativeCappedProgram.frames slots leaders gaps dir services fs next).items at after_
    rcases ih next after_ with first|⟨g,e,hit,gain⟩
    · rcases one slots leaders gaps dir services want f s (born f) first with old|⟨e,hit,gain⟩
      · exact Or.inl old
      · exact Or.inr ⟨f,e,List.mem_append_left _ (List.mem_map.mpr ⟨e,hit,rfl⟩),gain⟩
    · exact Or.inr ⟨g,e,List.mem_append_right _ hit,gain⟩

variable (table : Array (Option (Packet G pts)))

def Needs (target : Nat) : (k : Nat) → {t : MarkTree.Tree ℝ} → (p : Program G pts h k t) → Nat → Saved k p → Prop
  | 0,_,_,_,_ | _+1,_,.inl _,_,_ => False
  | k+1,_,.inr g,id,cache =>
    (id=target ∧ cache.cursor.isSome=true) ∨ Stock
      (fun z : NativeCappedChildService.Memo g => Needs target k (g.child z.1)
        (NativeSoftBodyFusedProgram.childId table id z.1.val) z.2) cache.items

theorem virgin (target k : Nat) {t} (p : Program G pts h k t) (id : Nat) (price : ℝ) :
    ¬Needs table target k p id (fresh k p price) := by
  cases k with
  | zero => exact fun h => h
  | succ k =>
    cases p with
    | inl => exact fun h => h
    | inr g => simp [Needs,Stock,fresh,NativeSoftBodyPacketReturns.read]

theorem returnedMemo (j k : Nat) {t} (p : Program G pts h k t) (id : Nat) (win : Window)
    (path : Path full t) (cache : Saved k p) (s : State A T full h) (out : Saved k p)
    (held : (NativeCappedKernel.run slots leaders business k p win path cache s).2=some out)
    (needs : Needs table j k p id out) :
    Needs table j k p id cache ∨ Writes slots leaders business table k p id win path cache s j := by
  induction k generalizing t id win s with
  | zero => contradiction
  | succ k ih =>
    cases p with
    | inl => contradiction
    | inr g =>
      let a : NativeSoftBodyPacketDescent.Call (k+1) (Sum.inr g) T full := ⟨false,cache,none,⟨win,path,s⟩⟩
      let span := NativeSoftBodyPacketDescent.visit g a
      let initial := NativeSoftBodyPacketDescent.start g a
      let srv := NativeCappedChildService.dispatch slots leaders g business path
      let last := NativeCappedProgram.frames slots leaders g.gaps g.directory srv span.frames initial
      let quote := NativeCappedProgram.refresh g.range cache.cursor cache.first win.2.lo s
      let saved : Saved (k+1) (Sum.inr g) := ⟨quote.1,span.saved,last.opened,last.items⟩
      change (if NativeColdProgram.retain span.saved then some saved else none)=some out at held
      split at held
      · obtain rfl := Option.some.inj held
        rcases needs with own|children
        · rcases own with ⟨same,yes⟩
          cases old : cache.cursor with
          | none => exact Or.inr (Or.inl ⟨same,old,yes⟩)
          | some m => exact Or.inl (Or.inl ⟨same,by simp [old]⟩)
        · let child (val : NativeCappedChildService.Memo g) :=
            Needs table j k (g.child val.1) (NativeSoftBodyFusedProgram.childId table id val.1.val) val.2
          change Stock child last.items at children
          have born (f : Frame g.width) (q : NativeColdPivot.Pivot A h g.count) : ¬child ((srv f).first q) :=
            virgin table j k (g.child q.index) _ q.key
          rcases frames slots leaders g.gaps g.directory srv child span.frames initial born children with prior|⟨f,e,hit,novel,next,ret,needed⟩
          · exact Or.inl (Or.inr prior)
          · let sub := NativeCappedKernel.run slots leaders business k (g.child e.memo.1) ⟨_,.localCell f⟩
              (NativeColdTerminal.descend f (g.route e.memo.1) path) e.memo.2 e.before
            change sub.2.map (fun mem => (⟨e.memo.1,mem⟩ : NativeCappedChildService.Memo g))=some next at ret
            obtain ⟨mem,stored,eq⟩ := Option.map_eq_some_iff.mp ret
            subst next
            have source := ih (g.child e.memo.1) (NativeSoftBodyFusedProgram.childId table id e.memo.1.val)
              _ _ e.memo.2 e.before mem stored needed
            exact Or.inr (Or.inr ⟨f,e,hit,source.resolve_left novel⟩)
      · contradiction

open NativeCappedAuxSweep (Context Log log)
open NativeSoftBodyWarmProgram (Select Resident)
open NativeSoftBodyHeaderPresence (Present)
open NativeSoftBodyFusedTraversal (Cursor)
open NativeSoftBodyFusedProgram (Matches)
variable {U : Type} {ctx : Context (Log A T full) U}
variable (root : View A none full) (leaf : Select business root room ctx)

/-- A returned hot memo is backed by the page produced by its own real
run. The initial condition is automatically vacuous on a fresh packet. -/
theorem stored (j : Fin room) (k : Nat) {t} (p : Program G pts h k t) (win : Window) {view : View A tag t}
    {id parent : Nat} (c : Cursor root view id parent room) (ok : Matches table room k p view id parent)
    (inside : NativeSoftBodyObservedPath.Packed c.pos win.2) (cache : Saved k p) (s : State A T full h)
    (live : Resident U room) (ready : (NativeSoftBodyWarmProgram.context ctx room).ready (log s) live)
    (allow : ctx.allowed (NativeCappedAuxSweep.issued (NativeCappedKernel.run slots leaders business k p win c.pos.native cache s)))
    (prior : Needs table j.val k p id cache → Present j live) :
    let op := NativeSoftBodyWarmProgram.run slots leaders business root room table leaf k p win c ok inside cache s
    ∀mem,(op.eval live).1.2=some mem → Needs table j.val k p id mem → Present j (op.eval live).2 := by
  intro op mem returned_ needs
  have correct := (op.correct live ready allow).1
  rw [correct] at returned_
  rcases returnedMemo slots leaders business table j.val k p id win c.pos.native cache s mem returned_ needs with old|born
  · exact NativeSoftBodyHeaderPresence.persists slots leaders business root table leaf j k p win c ok inside cache s live ready allow (prior old)
  · exact NativeSoftBodyHeaderPresence.opened slots leaders business root table leaf j k p win c ok inside cache s born live ready allow

end UndirectedSSSP.NativeSoftBodyMemoHeaders
