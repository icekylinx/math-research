import NativeCappedProgramRanges
import NativeCappedGridResidency

/-! Read back the actual recursively compiled grid ratios. Shared
binary wrappers preserve the parent's unit across the direct child
enumeration. -/
noncomputable section
namespace UndirectedSSSP.NativeRetimeNormalBuild
open scoped NNReal
open NativeColdGeometry (Tree View)
open NativeColdFrontier (Head Child children)
open NativeClockGaps (Anchors)
open NativeColdBuild (Packet Edge Prepared)
open NativeColdIntervals (Range)
open NativeColdProgram (Program Group)
open NativeColdOffsets (Bank)
open NativeCappedGridResidency (Normal)
open OriginalOutput (Graph)
variable {A V I : Type} {G : Graph V ℝ≥0 I} {pts : Anchors A V}

def Ratio (p : Option ℝ) (width reserve : ℝ) : Prop :=
  ∀v,p=some v → (∃m:Nat,v=(m:ℝ)*width) ∨ 2*reserve<v

def Good : {p : Option ℝ} → {t : Tree} → View A p t → Prop
  | _,_,.quiet _ => True
  | _,_,.real .. => True
  | p,_,.clock w _ r _ _ l u => Ratio p w r ∧ Good l ∧ Good u
  | _,_,.share _ _ _ l u => Good l ∧ Good u

theorem emit {w : ℝ} {t full : Tree} (v : View A (some w) t) (r : NativeColdTerminal.Route w full t)
    (ok : Good v) (tail : List (Child A w full)) (rest : ∀u∈tail,Good (u.head.view (p:=some w))) :
    ∀u∈NativeColdFrontier.emit v r tail,Good (u.head.view (p:=some w)) := by
  induction t generalizing tail with
  | vertex b =>
    cases v with
    | quiet => simpa only [NativeColdFrontier.emit] using rest
    | real b id row a =>
      intro u mem
      rw [NativeColdFrontier.emit] at mem
      rcases List.mem_cons.mp mem with rfl|h
      · trivial
      · exact rest _ h
  | join l h u il ir =>
    cases v with
    | quiet => simpa only [NativeColdFrontier.emit] using rest
    | clock _ _ _ _ _ _ _ =>
      intro a mem
      rw [NativeColdFrontier.emit] at mem
      rcases List.mem_cons.mp mem with rfl|past
      · exact ok
      · exact rest _ past
    | share w id band a b =>
      rw [NativeColdFrontier.emit]
      exact il a (.left r) ok.1 _ (ir b (.right r) ok.2 tail rest)

theorem children_ok {w : ℝ} {l r : Tree} (a : View A (some w) l) (b : View A (some w) r)
    (left : Good a) (right : Good b) : ∀c∈children a b,Good (c.head.view (p:=some w)) :=
  emit a _ left _ (emit b _ right [] (by simp))

variable (table : Array (Option (Packet G pts))) (bank : Bank h)

theorem node (k : Nat) {t : Tree} (head : Head A t) (scope : Range h) {code : Program G pts h k t}
    {p : Option ℝ} (good : Good (head.view (p:=p)))
    (compiled : NativeColdBuild.node table bank k head scope=some code) : Normal k code p := by
  induction k generalizing t scope p with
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
              refine ⟨good.1,?_⟩
              intro i
              have found := NativeCappedBuilderReadback.get f ord edges done_ i
              have ordAt : ord.get i=i := Vector.getElem_ofFn i.isLt
              rw [ordAt] at found
              have member : xs.get i∈children left right := by
                rw [child,←show xs.toList=hd::tail from by simp [xs]]
                exact Vector.mem_toList_iff.mpr (Vector.getElem_mem i.isLt)
              have nested := children_ok left right good.2.1 good.2.2 _ member
              change Normal k (edges.get i).cell (some w)
              cases sub : NativeColdBuild.range? scope first i with
              | none => simp [f,sub] at found
              | some part =>
                cases ok : NativeColdBuild.node table bank k (xs.get i).head part with
                | none => simp [f,sub,ok] at found
                | some below =>
                  have eq : (⟨(xs.get i).tree,(xs.get i).route,below,part⟩ : Edge G pts h k w t)=edges.get i := by
                    simpa [f,sub,ok] using found
                  rw [←eq];exact ih (xs.get i).head part nested ok

theorem fromView (k : Nat) {t : Tree} (v : View A none t) {p : Program G pts h k t}
    (good : Good v) (run : NativeColdBuild.fromView table bank k v=some p) : Normal k p none := by
  cases v with
  | quiet t => cases k with
    | zero => trivial
    | succ k => unfold NativeColdBuild.fromView at run;obtain rfl := Option.some.inj run;trivial
  | real b j idx a => exact node table bank k (.real b j idx a) _ good run
  | clock w pos rad id span left right => exact node table bank k (.clock w pos rad id span left right) _ good run

theorem build (reserve : Nat → ℝ) (names : Vector (Option A) (2^h)) (t : Tree) (positive : CompleteNativeGrid.PositiveWidths t)
    (good : Good (NativeColdGeometry.build reserve (NativeColdGeometry.read names) none 0 0 t positive).view)
    {code : Prepared G pts h t} (got : NativeColdBuild.build table reserve names t positive=some code) :
    Normal code.depth code.program none := by
  let view := NativeColdGeometry.build reserve (NativeColdGeometry.read names) none 0 0 t positive
  let bank := NativeColdOffsets.build h view.nextNode (NativeColdAuxiliary.root view.view)
  change (do let p ← NativeColdBuild.fromView table bank view.nextNode view.view
             pure (⟨view.nextNode,bank.leaders,p⟩ : Prepared G pts h t))=some code at got
  cases issued : NativeColdBuild.fromView table bank view.nextNode view.view with
  | none => simp [issued] at got
  | some p =>
    rw [issued] at got;obtain rfl := Option.some.inj got
    exact fromView table bank view.nextNode view.view good issued

end UndirectedSSSP.NativeRetimeNormalBuild
