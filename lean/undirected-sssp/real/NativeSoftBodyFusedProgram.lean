import NativeSoftBodyPacketAncestry
import NativeSoftBodyPacketRanges
import NativeSoftBodyFusedFrames
import NativeCappedProgramRanges
import NativeCappedPhysicalOrigins

/-! The actual packet compiler checks each direct child's clock identifier.
The runtime can use that stored word to enter the child and write one
shared frame register, including across a long equal-unit route. -/
noncomputable section
namespace UndirectedSSSP.NativeSoftBodyFusedProgram
open scoped NNReal
open NativeColdGeometry (Tree View)
open NativeColdFrontier (Head Child children emit)
open NativeClockGaps (Anchors)
open NativeColdBuild (Packet Edge Prepared)
open NativeColdIntervals (Range)
open NativeColdProgram (Program Group Terminal)
open NativeColdOffsets (Bank)
open NativeColdRegistration (Valid)
open NativeCappedFrameQuery (Live)
open NativeCappedPatchedPaths (Position down)
open NativeCutTable (Face fromCell)
open NativeClockMachine (Frame)
open NativeColdTerminal (Route)
open NativeClockBlueprint (size)
open OriginalOutput (Graph)
variable {A V I : Type} {G : Graph V ℝ≥0 I} {pts : Anchors A V}
variable (table : Array (Option (Packet G pts)))

def childId (id row : Nat) : Nat :=
  ((table[id]?.join).bind fun pack => pack.ids.toArray[row]?).getD 0

private theorem childId_eq {n id} (ids : Vector Nat (n+1)) (c : NativeGapRelease.Children G pts n)
    (hit : Packet.get table id ids=some c) (i : Fin (n+1)) : childId table id i.val=ids.get i := by
  cases row : table[id]?.join with
  | none => simp [Packet.get,row] at hit
  | some pack =>
    by_cases count : pack.count=n
    · let known : Vector Nat (n+1) := count ▸ pack.ids
      have same : known.toArray=ids.toArray := by
        by_contra absent
        have no : (known.toArray==ids.toArray)=false := beq_eq_false_iff_ne.mpr absent
        simp [Packet.get,row,count,known] at no hit
        exact no hit.1
      have raw : pack.ids.toArray=known.toArray := by
        unfold known;cases count;rfl
      change (((table[id]?.join).bind fun p => p.ids.toArray[i.val]?).getD 0)=_
      rw [row,Option.bind_some,raw,same]
      simp [Vector.get]
    · simp [Packet.get,row,count] at hit

private theorem after {read : Nat→Option A} {reserve : Nat→ℝ} {id lo}
    (v : View A (some w) t) (route : Route w parent t) (good : Valid read reserve id lo v)
    (c : Child A w parent) (mem : c∈emit v route []) : id≤c.head.id := by
  induction t generalizing id lo with
  | vertex b => cases v with
    | quiet => simp [emit] at mem
    | real => rw [emit] at mem;obtain rfl := List.mem_singleton.mp mem;exact good.1.ge
  | join l u r il ir => cases v with
    | quiet => simp [emit] at mem
    | clock => rw [emit] at mem;obtain rfl := List.mem_singleton.mp mem;exact good.1.ge
    | share w j b left right =>
      rw [emit,←List.nil_append (emit right (.right route) []),NativeColdFrontier.suffix] at mem
      rcases List.mem_append.mp mem with a|b
      · exact (Nat.le_succ id).trans (il left (.left route) good.2.2.1 a)
      · exact (Nat.le_add_right id (1+size l)).trans (Nat.add_assoc .. ▸ ir right (.right route) good.2.2.2 b)

private theorem child_after {read : Nat→Option A} {reserve : Nat→ℝ} {id lo}
    (left : View A (some w) l) (right : View A (some w) r)
    (okL : Valid read reserve (id+1) lo left) (okR : Valid read reserve (id+1+size l) (lo+OrderedCuts.rank.lpack l) right)
    (c : Child A w (.join l w r)) (mem : c∈children left right) : id<c.head.id := by
  let base : Route w (.join l w r) (.join l w r) := .here _
  change c∈emit left (.left base) (emit right (.right base) []) at mem
  rw [←List.nil_append (emit right (.right base) []),NativeColdFrontier.suffix] at mem
  rcases List.mem_append.mp mem with a|b
  · exact after left (.left base) okL c a
  · exact (Nat.le_add_right _ _).trans (after right (.right base) okR c b)

def TerminalAt : {t : Tree} → Terminal t → View A tag t → Nat → Prop
  | _,.quiet _,_,_ => True
  | _,.leaf b,v,id => ∃rank a,v=.real b id rank a

structure Bridge (v : View A tag t) (head : Head A u) (route : Route w t u) (id parent : Nat) : Prop where
  frames : ∀(full : Tree) (f : Frame w) (p : Position full t) (data : Array Face) (q : NativeCutPatches.Path u),
    data[id]?=some (fromCell f.slice) → Live data (head.view (p:=some w)) q id →
    ∃path,Live data v path parent ∧ (down f route p).frame.wrap q=p.frame.wrap path
  ancestry : ∀x,NativeSoftBodyPacketAncestry.signs v (NativeCappedShape.embed route x)=
    ((id,w)::(NativeSoftBodyPacketAncestry.signs (head.view (p:=some w)) x).1,
      (NativeSoftBodyPacketAncestry.signs (head.view (p:=some w)) x).2)

def unit : Tree → Option ℝ
  | .vertex _ => none
  | .join _ w _ => some w

structure Layout (room id : Nat) {t : Tree} (g : Group G pts h (Program G pts h k) t)
    (v : View A tag t) (nested : Prop) : Prop where
  space : id<room
  children : nested
  bounds : ∀i,childId table id i.val+size (g.target i)≤id+size t
  disjoint : ∀(i j : Fin (g.count+1)),i<j → childId table id i.val+size (g.target i)≤childId table id j.val
  width : unit t=some g.width
  head : ∀x : MarkTree.Site t,(id,g.width)∈(NativeSoftBodyPacketAncestry.signs v x).1

def Matches (room : Nat) : (k : Nat) → {t : Tree} → Program G pts h k t → {tag : Option ℝ} → View A tag t → Nat → Nat → Prop
  | 0,_,t,_,v,id,_ => id<room ∧ TerminalAt t v id
  | _+1,_,.inl t,_,v,id,_ => id<room ∧ TerminalAt t v id
  | k+1,_,.inr g,_,v,id,parent => Layout table room id g v (∀i,∃head : Head A (g.target i),
      childId table id i.val=head.id ∧ id<head.id ∧ Bridge v head (g.route i) id parent ∧
      Matches room k (g.child i) (head.view (p:=some g.width)) head.id id)

variable (bank : Bank h)
theorem node {read : Nat→Option A} {reserve : Nat→ℝ} (k : Nat) {t : Tree} (head : Head A t) (scope : Range h)
    {p : Option ℝ} {id lo room} (valid : Valid read reserve id lo (head.view (p:=p)))
    (high : id+size t≤room) (parent : Nat) {code : Program G pts h k t}
    (compiled : NativeColdBuild.node table bank k head scope=some code) : Matches table room k code (head.view (p:=p)) id parent := by
  induction k generalizing t p id lo scope parent with
  | zero =>
    cases head with
    | real b j rank a =>
      rw [NativeColdBuild.node] at compiled;obtain rfl := Option.some.inj compiled
      exact ⟨by simp only [size] at high;omega,rank,a,by rw [←valid.1];rfl⟩
    | clock => cases compiled
  | succ k ih =>
    cases head with
    | real b j rank a =>
      rw [NativeColdBuild.node] at compiled;obtain rfl := Option.some.inj compiled
      exact ⟨by simp only [size] at high;omega,rank,a,by rw [←valid.1];rfl⟩
    | @clock l r w pos rad j band left right =>
      have label : j=id := valid.1
      subst j
      cases stop : bank.stops[id]?.join with
      | none => simp [NativeColdBuild.node,stop] at compiled
      | some sentinel =>
        cases child : children left right with
        | nil => simp [NativeColdBuild.node,stop,child] at compiled
        | cons hd tail =>
          let t := MarkTree.Tree.join l w r
          let xs : Vector (Child A w t) (tail.length+1) := ⟨(hd::tail).toArray,by simp⟩
          let ord : Vector (Fin (tail.length+1)) (tail.length+1) := Vector.ofFn fun i => i
          let first := fun i => (xs.get i).head.segment.first
          let f (i : Fin (tail.length+1)) : Option (Edge G pts h k w t) := do
            let sub := xs.get i
            let part ← NativeColdBuild.range? scope first i
            let nested ← NativeColdBuild.node table bank k sub.head part
            pure ⟨sub.tree,sub.route,nested,part⟩
          simp only [NativeColdBuild.node,stop,child] at compiled
          change (do
            let gaps ← Packet.get table id (xs.map (fun x => x.head.id))
            let edges ← ord.mapM f
            pure (Sum.inr (⟨w,pos,rad,tail.length,scope,gaps,⟨bank.index,bank.leaves,sentinel,edges.map Edge.interval⟩,
              fun i => (edges.get i).target,fun i => (edges.get i).route,fun i => (edges.get i).cell⟩ :
              Group G pts h (Program G pts h k) t)) : Option (Program G pts h (k+1) t))=some code at compiled
          cases gaps : Packet.get table id (xs.map (fun x => x.head.id)) with
          | none => simp [gaps] at compiled
          | some paths =>
            cases done_ : ord.mapM f with
            | none => simp [gaps,done_] at compiled
            | some edges =>
              rw [gaps,done_] at compiled
              obtain rfl := Option.some.inj compiled
              have targets (i : Fin (tail.length+1)) : (edges.get i).target=(xs.get i).tree := by
                have found := NativeCappedBuilderReadback.get f ord edges done_ i
                have ordAt : ord.get i=i := Vector.getElem_ofFn i.isLt
                rw [ordAt] at found
                cases sub : NativeColdBuild.range? scope first i with
                | none => simp [f,sub] at found
                | some part =>
                  cases ok : NativeColdBuild.node table bank k (xs.get i).head part with
                  | none => simp [f,sub,ok] at found
                  | some below =>
                    have eq : (⟨(xs.get i).tree,(xs.get i).route,below,part⟩ : Edge G pts h k w t)=edges.get i := by
                      simpa [f,sub,ok] using found
                    exact congrArg Edge.target eq.symm
              have range := NativeSoftBodyPacketRanges.direct left right valid.2.2.2.2.1 valid.2.2.2.2.2
              have listEq : children left right=xs.toList := by simp [xs,child]
              rw [listEq] at range
              have ids (i : Fin (tail.length+1)) : childId table id i.val=(xs.get i).head.id :=
                (childId_eq table _ paths gaps i).trans (Vector.getElem_map ..)
              refine ⟨by simp only [size] at high;omega,?_,?_,?_,rfl,?_⟩
              · intro i
                have found := NativeCappedBuilderReadback.get f ord edges done_ i
                have ordAt : ord.get i=i := Vector.getElem_ofFn i.isLt
                rw [ordAt] at found
                have mem : xs.get i∈children left right := by
                  rw [child,←show xs.toList=hd::tail from by simp [xs]]
                  exact Vector.mem_toList_iff.mpr (Vector.getElem_mem i.isLt)
                cases sub : NativeColdBuild.range? scope first i with
                | none => simp [f,sub] at found
                | some part =>
                  cases ok : NativeColdBuild.node table bank k (xs.get i).head part with
                  | none => simp [f,sub,ok] at found
                  | some below =>
                    have eq : (⟨(xs.get i).tree,(xs.get i).route,below,part⟩ : Edge G pts h k w t)=edges.get i := by
                      simpa [f,sub,ok] using found
                    change ∃hd : Head A (edges.get i).target, childId table id i.val=hd.id ∧ id<hd.id ∧
                      Bridge _ hd (edges.get i).route id parent ∧ Matches table room k (edges.get i).cell (hd.view (p:=some w)) hd.id id
                    rw [←eq]
                    let c := xs.get i
                    have num := (childId_eq table _ paths gaps i).trans (Vector.getElem_map ..)
                    have past := child_after left right valid.2.2.2.2.1 valid.2.2.2.2.2 c mem
                    obtain ⟨cid,below_ok,limit⟩ := NativeCappedPhysicalOrigins.direct left right valid.2.2.2.2.1 valid.2.2.2.2.2 c mem
                    have named := NativeCappedPhysicalOrigins.id_eq c.head below_ok
                    exact ⟨c.head,num,past,⟨fun _ frame stack data q now live =>
                      NativeSoftBodyFusedFrames.selected frame stack left right id parent band pos rad data now c mem q live,
                      NativeSoftBodyPacketAncestry.direct left right id pos rad band c mem⟩,
                      named.symm ▸ ih c.head part below_ok (limit.trans high) id ok⟩
              · intro i
                change childId table id i.val+size (edges.get i).target≤id+size t
                rw [targets,ids]
                exact (range.bounds _ (Vector.mem_toList_iff.mpr (Vector.getElem_mem i.isLt))).2
              · intro i j order
                change childId table id i.val+size (edges.get i).target≤childId table id j.val
                rw [targets,ids,ids]
                have ord := List.pairwise_iff_getElem.mp range.ordered i.val j.val
                  (by simp) (by simp) order
                change NativeSoftBodyPacketRanges.Before (xs.get i) (xs.get j)
                have I : xs.toList[i.val]'(by simp)=xs.get i := Vector.getElem_toList _
                have J : xs.toList[j.val]'(by simp)=xs.get j := Vector.getElem_toList _
                rwa [I,J] at ord
              · intro x;cases x <;> exact List.mem_cons_self

theorem fromView {read : Nat→Option A} {reserve : Nat→ℝ} (k : Nat) {t : Tree} (v : View A none t)
    (good : Valid read reserve 0 0 v) {prog : Program G pts h k t}
    (compiled : NativeColdBuild.fromView table bank k v=some prog) : Matches table (size t) k prog v 0 0 := by
  cases v with
  | quiet t =>
    have positive : 0<size t := by cases t <;> simp [size]
    cases k <;> unfold NativeColdBuild.fromView at compiled <;> obtain rfl := Option.some.inj compiled <;> exact ⟨positive,trivial⟩
  | real b j idx a => exact node table bank k (.real b j idx a) _ good (by simp) 0 compiled
  | clock w pos rad id span left right => exact node table bank k (.clock w pos rad id span left right) _ good (by simp) 0 compiled

theorem build (reserve : Nat→ℝ) (names : Vector (Option A) (2^h)) (t : Tree) (positive : CompleteNativeGrid.PositiveWidths t)
    {code : Prepared G pts h t} (got : NativeColdBuild.build table reserve names t positive=some code) :
    Matches table (size t) code.depth code.program (NativeColdGeometry.build reserve (NativeColdGeometry.read names) none 0 0 t positive).view 0 0 := by
  let view := NativeColdGeometry.build reserve (NativeColdGeometry.read names) none 0 0 t positive
  let bank := NativeColdOffsets.build h view.nextNode (NativeColdAuxiliary.root view.view)
  change (do let prog ← NativeColdBuild.fromView table bank view.nextNode view.view
             pure (⟨view.nextNode,bank.leaders,prog⟩ : Prepared G pts h t))=some code at got
  cases issued : NativeColdBuild.fromView table bank view.nextNode view.view with
  | none => simp [issued] at got
  | some prog =>
    rw [issued] at got;obtain rfl := Option.some.inj got
    exact fromView table bank view.nextNode view.view (NativeColdRegistration.registered ..) issued

end UndirectedSSSP.NativeSoftBodyFusedProgram
