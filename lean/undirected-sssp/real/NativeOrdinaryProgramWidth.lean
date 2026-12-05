import NativeCappedBuilderReadback
import NativeOrdinaryService
import NativeClippedRowPayments

/-! A clipped ordinary service compiles only groups whose actual physical
width fits within the exterior unit, at every depth of its prepared code. -/
noncomputable section
namespace UndirectedSSSP.NativeOrdinaryProgramWidth
set_option quotPrecheck false
open scoped NNReal
open NativeColdGeometry (Tree View)
open NativeColdFrontier (Head Child children)
open NativeColdProgram (Program Group)
open NativeClockGaps (Anchors)
open NativeColdBuild (Packet Edge Prepared)
open NativeColdIntervals (Range)
open NativeColdOffsets (Bank)
open OriginalOutput (Graph)

variable {A V I : Type} {G : Graph V ℝ≥0 I} {pts : Anchors A V} {h : Nat} {cap : ℝ}

def Fits (cap : ℝ) : (k : Nat) → {t : Tree} → Program G pts h k t → Prop
  | 0,_,_ => True
  | _+1,_,.inl _ => True
  | k+1,_,.inr g => g.width≤cap ∧ ∀i,Fits cap k (g.child i)

private theorem descend {t u : Tree} (route : NativeColdTerminal.Route w t u) (below : OrderedCuts.Below cap t) :
    OrderedCuts.Below cap u := by
  induction route with
  | here => exact below
  | left _ ih => exact (ih below).2.1
  | right _ ih => exact (ih below).2.2

variable (table : Array (Option (Packet G pts))) (bank : Bank h)
theorem node (k : Nat) {t : Tree} (head : Head A t) (scope : Range h) {code : Program G pts h k t}
    (bounded : OrderedCuts.Below cap t) (compiled : NativeColdBuild.node table bank k head scope=some code) : Fits cap k code := by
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
              refine ⟨bounded.1,?_⟩
              intro i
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
                  change Fits cap k (edges.get i).cell
                  rw [←eq]
                  exact ih (xs.get i).head part (descend (xs.get i).route bounded) ok

theorem fromView (k : Nat) {t : Tree} (v : View A none t) {p : Program G pts h k t}
    (bounded : OrderedCuts.Below cap t) (run : NativeColdBuild.fromView table bank k v=some p) : Fits cap k p := by
  cases v with
  | quiet t => cases k with
    | zero => trivial
    | succ k => unfold NativeColdBuild.fromView at run;obtain rfl := Option.some.inj run;trivial
  | real b j idx a => exact node table bank k (.real b j idx a) _ bounded run
  | clock w pos rad id span left right => exact node table bank k (.clock w pos rad id span left right) _ bounded run

theorem build (reserve : Nat → ℝ) (names : Vector (Option A) (2^h)) (t : Tree) (positive : CompleteNativeGrid.PositiveWidths t)
    (bounded : OrderedCuts.Below cap t) {code : Prepared G pts h t} (got : NativeColdBuild.build table reserve names t positive=some code) :
    Fits cap code.depth code.program := by
  let view := NativeColdGeometry.build reserve (NativeColdGeometry.read names) none 0 0 t positive
  let bank := NativeColdOffsets.build h view.nextNode (NativeColdAuxiliary.root view.view)
  change (do let p ← NativeColdBuild.fromView table bank view.nextNode view.view
             pure (⟨view.nextNode,bank.leaders,p⟩ : Prepared G pts h t))=some code at got
  cases issued : NativeColdBuild.fromView table bank view.nextNode view.view with
  | none => simp [issued] at got
  | some p =>
    rw [issued] at got;obtain rfl := Option.some.inj got
    exact fromView table bank view.nextNode view.view bounded issued

open OriginalSSSP (Edges)
open TruncatedPrim (Connected)
open NativeOrdinaryAddresses (mark)
variable {n m : Nat} (es : Edges n m) (conn : Connected (OriginalLocal.tagged es))
  (s : Fin n) (j C : Nat) (pos : 0<C) (q : ℝ≥0) (qp : 0<q) (light : NativeOrdinarySpanningHeader.Spans es q)
local notation "tree" => NativeClippedDiscovery.tree es q conn s j C pos qp
local notation "widths" => NativeClippedDiscovery.widths es q conn s j C pos qp
local notation "code" => NativeOrdinaryService.compile es conn s j C pos q qp light

theorem ordinary : Fits (q:ℝ) (code).depth (code).program := by
  have bound : OrderedCuts.Below (q:ℝ) ((tree).erase mark) := NativeClippedRowPayments.bounded _ _
    (NativeOrdinaryCappedTree.positive _ _ (show (0:ℝ)<q from qp) _ _)
  apply build _ _ _ _ widths bound
  exact (Option.some_get _).symm

end UndirectedSSSP.NativeOrdinaryProgramWidth
