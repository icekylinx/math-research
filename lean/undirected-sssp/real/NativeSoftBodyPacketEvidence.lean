import NativeSoftBodyPacketAtlas

/-! Every individual callback in the fused traversal sees the same
immutable report for its own packet, including recalls from saved items. -/
noncomputable section
namespace UndirectedSSSP.NativeSoftBodyPacketEvidence
open scoped NNReal
open NativeClockGaps (Anchors)
open NativeColdProgram (Program Window Saved Group)
open NativeColdBuild (Packet)
open NativeClockBlueprint (size)
open NativeSoftBodyPacketDescent (Call Stream children)
open NativeSoftBodyPacketLifetime (Stamp published)
open NativeSoftBodyFusedProgram (Matches childId)
open NativeSoftBodyPacketAtlas (Row Report bank)
open NativeColdGeometry (View)
open NativeColdPhysical (State)
open NativeClockPhysical (Path)
open NativeColdOffers (Handles)
open NativeSplitBlocks (Index)
open OriginalOutput (Graph)
variable {A T V I : Type} [DecidableEq A] {G : Graph V ℝ≥0 I} {pts : Anchors A V}
variable {h k : Nat} {full t : MarkTree.Tree ℝ}
variable (slots : Handles A h) (leaders : Array (Index h)) (business : NativeCappedKernel.Visitor A T full h)
variable (table : Array (Option (Packet G pts))) (posted : Nat → Row → Prop)

def Active (k : Nat) {t : MarkTree.Tree ℝ} (p : Program G pts h k t) (id : Nat)
    (win : Window) (path : Path full t) (memory_ : Saved k p) (before : State A T full h) :=
  ∃(xs : List (Call k p T full)) (born : Bool) (returned : Option (Saved k p)),Stream slots leaders business k p xs ∧
    ⟨born,memory_,returned,⟨win,path,before⟩⟩∈xs ∧
    ∀j r,Report slots leaders business table k p id xs j r → posted j r

local notation "active" => Active slots leaders business table posted

theorem root (p : Program G pts h k full) (lo : ℝ) (hi : NativeCuts.Cut ℝ) (s : State A T full h)
    {v : View A none full} (ok : Matches table room k p v 0 0) :
    ∃lookup : Nat → Option Row,Active slots leaders business table (fun j r => lookup j=some r) k p 0
      ⟨none,.root lo hi⟩ ⟨id,id⟩ (NativeColdProgram.fresh k p lo) s := by
  let a := NativeSoftBodyPacketDescent.root slots leaders business k p lo hi s
  let rows := Report slots leaders business table k p 0 [a]
  have valid := NativeSoftBodyPacketDescent.initial slots leaders business k p lo hi s
  exact ⟨bank rows,[a],true,a.output,valid,List.mem_cons_self,fun _ _ hit =>
    NativeSoftBodyPacketAtlas.read (NativeSoftBodyPacketAtlas.checked slots leaders business table k p ok [a] valid) hit⟩

variable (g : Group G pts h (Program G pts h k) t)
local notation "parent" => (Sum.inr g : Program G pts h (k+1) t)
variable {id : Nat} {win : Window} {path : Path full t} {before : State A T full h}

theorem opening {memory_ : Saved (k+1) (Sum.inr g : Program G pts h (k+1) t)} (seen : active (k+1) parent id win path memory_ before)
    (opened : published (k+1) parent win memory_ before=some m) : posted id (g.width,m) := by
  obtain ⟨xs,b,out,_,inside,cover⟩ := seen
  exact cover _ _ (.inl ⟨rfl,rfl,_,inside,opened⟩)

theorem atChild {memory_ : Saved (k+1) (Sum.inr g : Program G pts h (k+1) t)} (xs : List (Call (k+1) parent T full))
    (chronology : Stream slots leaders business (k+1) parent xs) (born : Bool) (returned : Option (Saved (k+1) parent))
    (inside : (⟨born,memory_,returned,⟨win,path,before⟩⟩ : Call (k+1) parent T full)∈xs)
    (f : NativeClockMachine.Frame g.width)
    (x : NativeCappedCallTrace.Call A T (NativeCappedChildService.Memo g) full h g.count)
    (issued : (f,x)∈NativeCappedCallTrace.frames g.directory slots leaders g.gaps
      (NativeCappedChildService.dispatch slots leaders g business path)
      (NativeSoftBodyPacketDescent.visit g (⟨false,memory_,none,⟨win,path,before⟩⟩ : Call (k+1) parent T full)).frames
      (NativeSoftBodyPacketDescent.start g ⟨false,memory_,none,⟨win,path,before⟩⟩)) :
    x.memo.1=x.index ∧ ∃b out,(⟨b,x.memo.2,out,⟨⟨_,.localCell f⟩,NativeColdTerminal.descend f (g.route x.memo.1) path,x.before⟩⟩ :
      Call k (g.child x.memo.1) T full)∈xs.flatMap (children slots leaders business g x.memo.1) := by
  let a : Call (k+1) parent T full := ⟨born,memory_,returned,⟨win,path,before⟩⟩
  let srv := NativeCappedChildService.dispatch slots leaders g business path
  let fs := (NativeSoftBodyPacketDescent.visit g a).frames
  let sc := NativeSoftBodyPacketDescent.start g a
  have got : (f,x)∈(NativeSoftBodyPacketDescent.raw slots leaders business g x.index a).map NativeSoftBodyPacketStream.Turn.call := by
    rw [NativeSoftBodyPacketDescent.raw,NativeSoftBodyPacketStream.physical]
    exact List.mem_filter.mpr ⟨issued,by simp⟩
  obtain ⟨z,listed,callEq⟩ := List.mem_map.mp got
  have input := (NativeSoftBodyPacketStream.actual slots leaders g.gaps g.directory srv x.index fs sc z listed).2.1
  rw [callEq] at input
  have named := NativeSoftBodyPacketDescent.aligned slots leaders business g x.index xs chronology a inside z listed
  have same : x.memo.1=x.index := (congrArg Sigma.fst input).symm.trans named
  refine ⟨same,?_⟩
  let i := x.memo.1
  have member : z∈NativeSoftBodyPacketDescent.raw slots leaders business g i a := by
    change z∈NativeSoftBodyPacketDescent.raw slots leaders business g x.memo.1 a
    rw [same];exact listed
  let event := NativeSoftBodyPacketDescent.mapTurn (NativeSoftBodyPacketDescent.unpack g i) (NativeSoftBodyPacketDescent.context g i a) z
  let childCalls := xs.flatMap (children slots leaders business g i)
  have called : event∈childCalls := List.mem_flatMap.mpr ⟨a,inside,List.mem_map.mpr ⟨z,member,rfl⟩⟩
  refine ⟨event.fresh,event.output,?_⟩
  have entry : NativeSoftBodyPacketDescent.unpack g i z.input=x.memo.2 := by
    rw [input];simp [NativeSoftBodyPacketDescent.unpack,i]
  have ctx : NativeSoftBodyPacketDescent.context g i a z.call=⟨⟨_,.localCell f⟩,NativeColdTerminal.descend f (g.route i) path,x.before⟩ := by
    rw [callEq];rfl
  change (⟨z.fresh,_,z.output.map _,_⟩ : Call k (g.child i) T full)∈childCalls
  rwa [←entry,←ctx]

theorem child {memory_ : Saved (k+1) (Sum.inr g : Program G pts h (k+1) t)} (seen : active (k+1) parent id win path memory_ before)
    (f : NativeClockMachine.Frame g.width)
    (x : NativeCappedCallTrace.Call A T (NativeCappedChildService.Memo g) full h g.count)
    (issued : (f,x)∈NativeCappedCallTrace.frames g.directory slots leaders g.gaps
      (NativeCappedChildService.dispatch slots leaders g business path)
      (NativeSoftBodyPacketDescent.visit g (⟨false,memory_,none,⟨win,path,before⟩⟩ : Call (k+1) parent T full)).frames
      (NativeSoftBodyPacketDescent.start g ⟨false,memory_,none,⟨win,path,before⟩⟩)) :
    x.memo.1=x.index ∧ active k (g.child x.memo.1) (childId table id x.memo.1.val)
      ⟨_,.localCell f⟩ (NativeColdTerminal.descend f (g.route x.memo.1) path) x.memo.2 x.before := by
  obtain ⟨xs,b,out,chronology,inside,cover⟩ := seen
  obtain ⟨num,born,saved,hit⟩ := atChild slots leaders business g xs chronology b out inside f x issued
  exact ⟨num,_,born,saved,NativeSoftBodyPacketDescent.project slots leaders business g x.memo.1 xs chronology,hit,
    fun j r row => cover j r (.inr ⟨x.memo.1,row⟩)⟩

end UndirectedSSSP.NativeSoftBodyPacketEvidence
