import NativeSoftBodyPacketLifetime

/-! Project a complete native call stream through one packed child.
The parent may pause and resume between any two child activations. -/
noncomputable section
set_option quotPrecheck false
namespace UndirectedSSSP.NativeSoftBodyPacketDescent
open scoped NNReal
open NativeSoftBodyPacketStream (Turn Slot Chain)
open NativeColdProgram (Program Window Saved Group fresh Loop)
open NativeColdPhysical (State)
open NativeClockPhysical (Path)
open NativeColdOffers (Handles)
open NativeClockMachine (Frame)
open NativeClockGaps (Anchors)
open NativeSplitBlocks (Index)
open OriginalOutput (Graph)
variable {h : Nat} {full : MarkTree.Tree ℝ}
variable {A T V I : Type} [DecidableEq A] {G : Graph V ℝ≥0 I} {pts : Anchors A V}

structure Context (A T : Type) (whole part : MarkTree.Tree ℝ) (h : Nat) where
  window : Window
  path : Path whole part
  before : State A T whole h

abbrev Call (k : Nat) {t} (p : Program G pts h k t) (T : Type) (full : MarkTree.Tree ℝ) :=
  Turn (Saved k p) (Context A T full t h)
variable (slots : Handles A h) (leaders : Array (Index h)) (business : NativeCappedKernel.Visitor A T full h)

def Real (k : Nat) {t} (p : Program G pts h k t) (e : Call k p T full) :=
  e.output=(NativeCappedKernel.run slots leaders business k p e.call.window e.call.path e.input e.call.before).2 ∧
  (e.fresh=true → ∃z,e.input=fresh k p z)

def Stream (k : Nat) {t} (p : Program G pts h k t) (xs : List (Call k p T full)) :=
  (∃s,Chain .virgin xs s) ∧ ∀x∈xs,Real slots leaders business k p x

def root (k : Nat) (p : Program G pts h k full) (lo : ℝ) (hi : NativeCuts.Cut ℝ) (s : State A T full h) : Call k p T full :=
  ⟨true,fresh k p lo,(NativeCappedKernel.begin slots leaders business p lo hi s).2,⟨⟨none,.root lo hi⟩,⟨id,id⟩,s⟩⟩

theorem initial (k : Nat) (p : Program G pts h k full) (lo : ℝ) (hi : NativeCuts.Cut ℝ) (s : State A T full h) :
    Stream slots leaders business k p [root slots leaders business k p lo hi s] :=
  ⟨⟨_,.next rfl (.stop _)⟩,by intro e seen;obtain rfl := List.mem_singleton.mp seen;exact ⟨rfl,fun _ => ⟨lo,rfl⟩⟩⟩

theorem uniform (k : Nat) {t} (p : Program G pts h k t) (xs : List (Call k p T full)) (r : Stream slots leaders business k p xs) :
    ∃one : Option NativeSoftBodyPacketLifetime.Stamp,∀a∈xs,∀z,
      NativeSoftBodyPacketLifetime.published k p a.call.window a.input a.call.before=some z → one=some z := by
  obtain ⟨⟨_,walk⟩,real⟩ := r
  apply NativeSoftBodyPacketLifetime.unique (read:=NativeSoftBodyPacketLifetime.previous k p) walk
  · intro a _ z known
    exact NativeSoftBodyPacketLifetime.resumed k p a.call.window a.input a.call.before known
  · intro a mem m saved
    exact NativeSoftBodyPacketLifetime.saved slots leaders business k p a.call.window a.call.path a.input a.call.before m ((real a mem).1.symm.trans saved)

def mapTurn (f : M → N) (g : C → D) (a : Turn M C) : Turn N D := ⟨a.fresh,f a.input,a.output.map f,g a.call⟩
def mapSlot (f : M → N) : Slot M → Slot N
  | .virgin => .virgin
  | .resident m => .resident (f m)
  | .retired => .retired

theorem translate (f : M → N) (g : C → D) {s : Slot M} {xs : List (Turn M C)} (h : Chain s xs t) :
    Chain (mapSlot f s) (xs.map (mapTurn f g)) (mapSlot f t) := by
  induction h with
  | stop => exact .stop _
  | @next old a xs t legal _ ih =>
    apply Chain.next
    · cases old with
      | virgin => exact legal
      | retired => exact False.elim legal
      | resident m => exact ⟨legal.1,congrArg f legal.2⟩
    · have eq : NativeSoftBodyPacketStream.finish ((mapTurn f g a).output)=mapSlot f (NativeSoftBodyPacketStream.finish a.output) := by
        cases h : a.output <;> simp [mapTurn,h,NativeSoftBodyPacketStream.finish,mapSlot]
      rw [eq];exact ih

variable {k : Nat} {t : MarkTree.Tree ℝ}
variable (g : Group G pts h (Program G pts h k) t)
local notation "P" => (Sum.inr g : Program G pts h (k+1) t)
local notation "M" => NativeCappedChildService.Memo g

def visit (a : Call (k+1) P T full) :=
  let latest := NativeCappedProgram.refresh g.range a.input.cursor a.input.first a.call.window.2.lo a.call.before
  NativeClockMachine.enter g.width g.positive g.reserve a.call.window.2 a.input.cursor (fun _ => some latest.1)

def start (a : Call (k+1) P T full) : Loop A T full h g.count M :=
  let latest := NativeCappedProgram.refresh g.range a.input.cursor a.input.first a.call.window.2.lo a.call.before
  let v := visit g a
  ⟨NativeColdProgram.fee a.call.before (1+latest.2+v.tested+v.setup+v.probes),a.input.opened,a.input.items⟩

def unpack (i : Fin (g.count+1)) (x : M) : Saved k (g.child i) :=
  if same : x.1=i then same ▸ x.2 else fresh k (g.child i) 0

def context (i : Fin (g.count+1)) (a : Call (k+1) P T full)
    (raw : Frame g.width × NativeCappedCallTrace.Call A T M full h g.count) : Context A T full (g.target i) h :=
  ⟨⟨_,.localCell raw.1⟩,NativeColdTerminal.descend raw.1 (g.route i) a.call.path,raw.2.before⟩

def raw (i : Fin (g.count+1)) (a : Call (k+1) P T full) :=
  NativeSoftBodyPacketStream.frames slots leaders g.gaps g.directory
    (NativeCappedChildService.dispatch slots leaders g business a.call.path) i (visit g a).frames (start g a)

def children (i : Fin (g.count+1)) (a : Call (k+1) P T full) : List (Call k (g.child i) T full) :=
  (raw slots leaders business g i a).map (mapTurn (unpack g i) (context g i a))

def alignedSlot (i : Fin (g.count+1)) : Slot M → Prop
  | .virgin | .retired => True
  | .resident v => v.1=i

private theorem pins (f : X → Y) (y : Y) {xs : List (Turn X C)} (tr : Chain s xs endSlot)
    (start_ : ∀m,s=.resident m → f m=y) (born : ∀a∈xs,a.fresh=true → f a.input=y)
    (output : ∀a∈xs,∀m,a.output=some m → f m=f a.input) :
    (∀a∈xs,f a.input=y) ∧ ∀m,endSlot=.resident m → f m=y := by
  induction tr with
  | stop => exact ⟨by simp,start_⟩
  | @next old a xs end_ legal _ ih =>
    have here : f a.input=y := by
      cases old with
      | virgin => exact born a List.mem_cons_self legal
      | retired => contradiction
      | resident m => exact (congrArg f legal.2).trans (start_ m rfl)
    obtain ⟨rest,last⟩ := ih (by
      intro m eq
      cases saved : a.output with
      | none => rw [saved] at eq;contradiction
      | some v =>
        rw [saved] at eq
        have same : v=m := Slot.resident.inj eq
        exact same ▸ (output a List.mem_cons_self v saved).trans here)
      (fun b h => born b (List.mem_cons_of_mem _ h)) (fun b h => output b (List.mem_cons_of_mem _ h))
    exact ⟨fun b h => (List.mem_cons.mp h).elim (fun same => same ▸ here) (rest b),last⟩

def fits (i : Fin (g.count+1)) (parent : Slot (Saved (k+1) P)) (child : Slot M) : Prop :=
  match parent with
  | .retired => True
  | .virgin => child=Slot.virgin
  | .resident old => NativeSoftBodyPacketStarts.used old.opened i=child.used ∧ old.items.filterMap (NativeSoftBodyPacketReturns.read i)=child.memo

/-- Cross one real parent callback, including a pause that returns its
nested opened bits and hot items for the next parent entry. -/
theorem advance (i : Fin (g.count+1)) (a : Call (k+1) P T full) (real : Real slots leaders business (k+1) P a)
    (s : Slot (Saved (k+1) P)) (u : Slot M) (link : fits g i s u) (use_ : NativeSoftBodyPacketStream.allowed s a)
    (source : ∀m,u=.resident m → m.1=i) :
    ∃q,Chain (mapSlot (unpack g i) u) (children slots leaders business g i a) (mapSlot (unpack g i) q) ∧
      fits g i (NativeSoftBodyPacketStream.finish a.output) q ∧ (∀m,q=.resident m → m.1=i) ∧
      (∀z∈raw slots leaders business g i a,z.input.1=i) ∧
      ∀x∈children slots leaders business g i a,Real slots leaders business k (g.child i) x := by
  let sc := start g a
  let srv := NativeCappedChildService.dispatch slots leaders g business a.call.path
  let frames := (visit g a).frames
  let out := NativeCappedProgram.frames slots leaders g.gaps g.directory srv frames sc
  have input : NativeSoftBodyPacketStarts.used sc.opened i=u.used ∧ sc.items.filterMap (NativeSoftBodyPacketReturns.read i)=u.memo := by
    change NativeSoftBodyPacketStarts.used a.input.opened i=u.used ∧ a.input.items.filterMap _=u.memo
    cases s with
    | virgin =>
      obtain rfl := link
      obtain ⟨z,eq⟩ := real.2 use_
      rw [eq];simp [fresh,NativeSoftBodyPacketStarts.used,NativeSoftBodyPacketReturns.read,Slot.used,Slot.memo,Vector.get]
    | retired => contradiction
    | resident old => rw [use_.2];exact link
  obtain ⟨q,sequence,closed,stored⟩ := NativeSoftBodyPacketStream.stream slots leaders g.gaps g.directory srv i frames sc u input.1 input.2
  have selected := NativeSoftBodyPacketStream.actual slots leaders g.gaps g.directory srv i frames sc
  obtain ⟨consistent,end_⟩ := pins (fun z : M => z.1) i sequence source (by
    intro z h born
    obtain ⟨pv,id,same⟩ := (selected z h).2.2.2 born
    exact (congrArg Sigma.fst same).trans id) (by
    intro z h m returned
    have ok := (selected z h).2.2.1
    rw [ok] at returned
    change (Option.map (fun v : Saved k (g.child z.input.1) => (⟨z.input.1,v⟩ : M)) _)=some m at returned
    obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp returned
    rfl)
  refine ⟨q,translate (unpack g i) (context g i a) sequence,?_,end_,consistent,?_⟩
  · let latest := NativeCappedProgram.refresh g.range a.input.cursor a.input.first a.call.window.2.lo a.call.before
    let cache : NativeColdProgram.Local h g.count M := ⟨latest.1,(visit g a).saved,out.opened,out.items⟩
    have ended : a.output=(if NativeColdProgram.retain (visit g a).saved then some cache else none) := real.1
    rw [ended]
    split
    · exact ⟨closed,stored⟩
    · trivial
  · intro x mem
    obtain ⟨z,seen,rfl⟩ := List.mem_map.mp mem
    have aligned := consistent z seen
    have physical := selected z seen
    obtain ⟨born,⟨j,data⟩,returned,at_⟩ := z
    change j=i at aligned;subst j
    obtain ⟨_,_,produced,new_⟩ := physical
    constructor
    · change returned.map (unpack g i)=_
      change returned=((srv at_.1).visit i ⟨i,data⟩ at_.2.before).2 at produced
      rw [produced]
      let run := NativeCappedKernel.run slots leaders business k (g.child i) ⟨_,.localCell at_.1⟩
        (NativeColdTerminal.descend at_.1 (g.route i) a.call.path) data at_.2.before
      simp only [mapTurn,context,unpack]
      change (run.2.map (fun v => (⟨i,v⟩ : M))).map (unpack g i)=run.2
      cases stored : run.2 <;> simp [unpack]
    · intro yes
      obtain ⟨pv,id_,same⟩ := new_ yes
      refine ⟨pv.key,?_⟩
      change unpack g i ⟨i,data⟩=_
      change (⟨i,data⟩ : M)=⟨pv.index,fresh k (g.child pv.index) pv.key⟩ at same
      obtain ⟨ix,key⟩ := pv
      change ix=i at id_;subst ix
      exact (congrArg (unpack g i) same).trans (by simp [unpack])

theorem walk (i : Fin (g.count+1)) (s : Slot (Saved (k+1) P)) (xs : List (Call (k+1) P T full))
    (run : Chain s xs dest) (all : ∀a∈xs,Real slots leaders business (k+1) P a)
    (child : Slot M) (valid : fits g i s child) (pin : ∀m,child=.resident m → m.1=i) :
    (∃q,Chain (mapSlot (unpack g i) child) (xs.flatMap (children slots leaders business g i)) q) ∧
      (∀a∈xs,∀z∈raw slots leaders business g i a,z.input.1=i) ∧
      ∀x∈xs.flatMap (children slots leaders business g i),Real slots leaders business k (g.child i) x := by
  induction run generalizing child with
  | stop => exact ⟨⟨_,.stop _⟩,by simp,by simp⟩
  | @next old a xs dst rule _ ih =>
    obtain ⟨q,first,next,stamped,ids,typed⟩ := advance slots leaders business g i a (all a List.mem_cons_self) old child valid rule pin
    obtain ⟨⟨end_,tail⟩,aligned,rest⟩ := ih (fun b h => all b (List.mem_cons_of_mem _ h)) q next stamped
    refine ⟨⟨end_,first.join tail⟩,?_,?_⟩
    · intro b hit
      exact (List.mem_cons.mp hit).elim (fun eq => eq ▸ ids) (aligned b)
    · intro x member;exact (List.mem_append.mp member).elim (typed x) (rest x)

theorem project (i : Fin (g.count+1)) (xs : List (Call (k+1) P T full)) (ok : Stream slots leaders business (k+1) P xs) :
    Stream slots leaders business k (g.child i) (xs.flatMap (children slots leaders business g i)) := by
  obtain ⟨⟨s,r⟩,real⟩ := ok
  have got := walk slots leaders business g i _ xs r real .virgin rfl (by simp)
  exact ⟨got.1,got.2.2⟩

theorem aligned (i : Fin (g.count+1)) (xs : List (Call (k+1) P T full)) (ok : Stream slots leaders business (k+1) P xs)
    (a : Call (k+1) P T full) (issued : a∈xs) :
    ∀z∈raw slots leaders business g i a,z.input.1=i := by
  obtain ⟨⟨s,r⟩,real⟩ := ok
  exact (walk slots leaders business g i _ xs r real .virgin rfl (by simp)).2.1 a issued

end UndirectedSSSP.NativeSoftBodyPacketDescent
