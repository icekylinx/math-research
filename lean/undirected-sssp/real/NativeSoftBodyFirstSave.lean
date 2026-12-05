import NativeSoftBodyColdBirth

/-! Every row of a real packet report is written by a first save in the
actual nested call trace, including a row first observed after a resume. -/
noncomputable section
set_option quotPrecheck false
namespace UndirectedSSSP.NativeSoftBodyFirstSave
open scoped NNReal
open NativeColdProgram (Program Saved Window)
open NativeColdOffers (Handles)
open NativeColdBuild (Packet)
open NativeClockGaps (Anchors)
open NativeSplitBlocks (Index)
open NativeSoftBodyPacketDescent (Call Stream children visit start)
open NativeSoftBodyFusedProgram (childId)
open NativeSoftBodyPacketAtlas (Report Row)
open NativeClockPhysical (Path)
open NativeColdPhysical (State)
open NativeCappedCallTrace (frames)
open OriginalOutput (Graph)
variable {A T V I : Type} [DecidableEq A] {G : Graph V ℝ≥0 I} {pts : Anchors A V}
variable (slots : Handles A h) (leaders : Array (Index h)) (business : NativeCappedKernel.Visitor A T full h)
variable (table : Array (Option (Packet G pts)))

def Writes : (k : Nat) → {t : MarkTree.Tree ℝ} → (p : Program G pts h k t) → Nat → Window → Path full t →
    Saved k p → State A T full h → Nat → Prop
  | 0,_,_,_,_,_,_,_,_ | _+1,_,.inl _,_,_,_,_,_,_ => False
  | k+1,_,.inr g,id,win,path,cache,s,j =>
    let a : Call (k+1) (Sum.inr g) T full := ⟨false,cache,none,⟨win,path,s⟩⟩
    let clock := visit g a
    (id=j ∧ cache.cursor=none ∧ clock.saved.isSome=true) ∨
      ∃f e,(f,e)∈frames g.directory slots leaders g.gaps (NativeCappedChildService.dispatch slots leaders g business path)
        clock.frames (start g a) ∧ Writes k (g.child e.memo.1) (childId table id e.memo.1.val)
        ⟨_,.localCell f⟩ (NativeColdTerminal.descend f (g.route e.memo.1) path) e.memo.2 e.before j

theorem occurs (k : Nat) {t} (p : Program G pts h k t) (id : Nat) (xs : List (Call k p T full))
    (chronology : Stream slots leaders business k p xs) (j : Nat) (r : Row)
    (row : Report slots leaders business table k p id xs j r) :
    ∃a∈xs,Writes slots leaders business table k p id a.call.window a.call.path a.input a.call.before j := by
  induction k generalizing t id with
  | zero => contradiction
  | succ k ih =>
    cases p with
    | inl => contradiction
    | inr g =>
      rcases row with ⟨rfl,_,seen⟩|⟨i,below⟩
      · obtain ⟨a,in_,cold,saved⟩ := NativeSoftBodyColdBirth.opened slots leaders business (k+1) (.inr g) xs chronology r.2 seen
        change a.input.cursor.map NativeSoftBodyPacketLifetime.stamp=none at cold
        change (visit g a).saved.map NativeSoftBodyPacketLifetime.stamp=some r.2 at saved
        obtain ⟨m,created,_⟩ := Option.map_eq_some_iff.mp saved
        exact ⟨a,in_,.inl ⟨rfl,Option.map_eq_none_iff.mp cold,by change (visit g a).saved.isSome=true;rw [created];rfl⟩⟩
      · obtain ⟨y,member,wrote⟩ := ih (g.child i) (childId table id i.val) _
          (NativeSoftBodyPacketDescent.project slots leaders business g i xs chronology) below
        obtain ⟨a,listed,yin⟩ := List.mem_flatMap.mp member
        obtain ⟨z,in_,rfl⟩ := List.mem_map.mp yin
        let srv := NativeCappedChildService.dispatch slots leaders g business a.call.path
        let fs := (visit g a).frames
        let sc := start g a
        let f := z.call.1
        let e := z.call.2
        have present : z.call∈(NativeSoftBodyPacketDescent.raw slots leaders business g i a).map NativeSoftBodyPacketStream.Turn.call := List.mem_map_of_mem in_
        rw [NativeSoftBodyPacketDescent.raw,NativeSoftBodyPacketStream.physical] at present
        have picked := (List.mem_filter.mp present).1
        have incoming : z.input=e.memo := (NativeSoftBodyPacketStream.actual slots leaders g.gaps g.directory srv i fs sc z in_).2.1
        have named := NativeSoftBodyPacketDescent.aligned slots leaders business g i xs chronology a listed z in_
        have equal : e.memo.1=i := (congrArg Sigma.fst incoming).symm.trans named
        clear named
        subst i
        have stored : NativeSoftBodyPacketDescent.unpack g e.memo.1 z.input=e.memo.2 := by rw [incoming];simp [NativeSoftBodyPacketDescent.unpack]
        change Writes slots leaders business table k (g.child e.memo.1) (childId table id e.memo.1.val)
          ⟨_,.localCell f⟩ (NativeColdTerminal.descend f (g.route e.memo.1) a.call.path)
          (NativeSoftBodyPacketDescent.unpack g e.memo.1 z.input) e.before j at wrote
        rw [stored] at wrote
        exact ⟨a,listed,.inr ⟨f,e,picked,wrote⟩⟩

end UndirectedSSSP.NativeSoftBodyFirstSave
