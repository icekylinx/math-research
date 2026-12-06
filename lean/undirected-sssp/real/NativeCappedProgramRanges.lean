import NativeCappedBuilderReadback
import NativeCappedPrepared

/-! The stored child interval is exactly the initial interval of the
compiled child. This property is read from the returned vector of
physical edges and holds for every accepted packet table. -/

noncomputable section
set_option maxHeartbeats 1600000
namespace UndirectedSSSP.NativeCappedProgramRanges

open scoped NNReal
open NativeColdGeometry (Tree View)
open NativeColdFrontier (Head Child children)
open NativeClockGaps (Anchors)
open NativeColdBuild (Packet Edge Prepared)
open NativeColdIntervals (Range)
open NativeColdProgram (Program Group)
open NativeColdOffsets (Bank)
open OriginalOutput (Graph)
variable {A V I : Type} {G : Graph V ℝ≥0 I} {pts : Anchors A V}

def Matches : (k : Nat) → {t : Tree} → Program G pts h k t → Range h → Prop
  | 0,_,_,_ => True
  | _+1,_,.inl _,_ => True
  | k+1,_,.inr g,r => g.range=r ∧ ∀i,Matches k (g.child i) (g.directory.bounds.get i)

variable (table : Array (Option (Packet G pts))) (bank : Bank h)

theorem node (k : Nat) {t : Tree} (head : Head A t) (scope : Range h) {code : Program G pts h k t}
    (compiled : NativeColdBuild.node table bank k head scope=some code) : Matches k code scope := by
  induction k generalizing t scope with
  | zero => trivial
  | succ k ih =>
    cases head with
    | real b j idx a => rw [NativeColdBuild.node] at compiled;obtain rfl := Option.some.inj compiled;trivial
    | @clock l r w pos rad j band left right =>
      cases stop : bank.stops[j]?.join with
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
            let gaps ← Packet.get table j (xs.map (fun x => x.head.id))
            let edges ← ord.mapM f
            pure (Sum.inr (⟨w,pos,rad,tail.length,scope,gaps,⟨bank.index,bank.leaves,sentinel,edges.map Edge.interval⟩,
              fun i => (edges.get i).target,fun i => (edges.get i).route,fun i => (edges.get i).cell⟩ :
              Group G pts h (Program G pts h k) t)) : Option (Program G pts h (k+1) t))=some code at compiled
          cases gaps : Packet.get table j (xs.map (fun x => x.head.id)) with
          | none => simp [gaps] at compiled
          | some paths =>
            cases done_ : ord.mapM f with
            | none => simp [gaps,done_] at compiled
            | some edges =>
              rw [gaps,done_] at compiled
              obtain rfl := Option.some.inj compiled
              refine ⟨rfl,?_⟩
              intro i
              have found := NativeCappedBuilderReadback.get f ord edges done_ i
              have ordAt : ord.get i=i := Vector.getElem_ofFn i.isLt
              rw [ordAt] at found
              have projection : (edges.map Edge.interval).get i=(edges.get i).interval := Vector.getElem_map ..
              change Matches k (edges.get i).cell ((edges.map Edge.interval).get i)
              rw [projection]
              cases sub : NativeColdBuild.range? scope first i with
              | none => simp [f,sub] at found
              | some part =>
                cases ok : NativeColdBuild.node table bank k (xs.get i).head part with
                | none => simp [f,sub,ok] at found
                | some below =>
                  have eq : (⟨(xs.get i).tree,(xs.get i).route,below,part⟩ : Edge G pts h k w t)=edges.get i := by
                    simpa [f,sub,ok] using found
                  rw [←eq];exact ih (xs.get i).head part ok

theorem fromView (k : Nat) {t : Tree} (v : View A none t) {p : Program G pts h k t}
    (run : NativeColdBuild.fromView table bank k v=some p) : Matches k p (NativeColdBuild.full h) := by
  cases v with
  | quiet t => cases k with
    | zero => trivial
    | succ k => unfold NativeColdBuild.fromView at run;obtain rfl := Option.some.inj run;trivial
  | real b j idx a => exact node table bank k (.real b j idx a) _ run
  | clock w pos rad id span left right => exact node table bank k (.clock w pos rad id span left right) _ run

theorem build (reserve : Nat → ℝ) (names : Vector (Option A) (2^h)) (t : Tree) (positive : CompleteNativeGrid.PositiveWidths t)
    {code : Prepared G pts h t} (got : NativeColdBuild.build table reserve names t positive=some code) :
    Matches code.depth code.program (NativeColdBuild.full h) := by
  let view := NativeColdGeometry.build reserve (NativeColdGeometry.read names) none 0 0 t positive
  let bank := NativeColdOffsets.build h view.nextNode (NativeColdAuxiliary.root view.view)
  change (do let p ← NativeColdBuild.fromView table bank view.nextNode view.view
             pure (⟨view.nextNode,bank.leaders,p⟩ : Prepared G pts h t))=some code at got
  cases issued : NativeColdBuild.fromView table bank view.nextNode view.view with
  | none => simp [issued] at got
  | some p =>
    rw [issued] at got;obtain rfl := Option.some.inj got
    exact fromView table bank view.nextNode view.view issued

end UndirectedSSSP.NativeCappedProgramRanges
