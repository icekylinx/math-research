import NativeCappedMetricProgram
import NativeCappedRecursiveCredit

/-! Read the all-depth failed-probe allowance back from the actual packet
table. Shared wrappers add no local income: their children are forwarded
to the owning clock. This identity uses the successful compiler output,
including its checked child IDs and actual packet radii and paths. -/
noncomputable section
set_option maxHeartbeats 1800000
namespace UndirectedSSSP.NativePhysicalProgramIncome
open scoped NNReal BigOperators
open NativeColdGeometry (Tree View)
open NativeColdFrontier (Head Child children emit)
open NativeClockGaps (Anchors Leg)
open NativeColdBuild (Packet Edge)
open NativeColdIntervals (Range)
open NativeColdProgram (Program Group)
open NativeColdOffsets (Bank)
open NativePacketReady (Ready)
open NativeCappedWaitingCash (income)
open NativeCappedRecursiveCredit (budget)
variable {A V I : Type} {G : OriginalOutput.Graph V ℝ≥0 I} {pts : Anchors A V}
variable (read : Nat→Option A) (fallback : A) (spare : Nat→ℝ≥0) (roads : ∀a b,Leg G pts a b)

def charge : {p : Option ℝ}→{t : Tree}→View A p t→ℝ
  | _,_,.quiet _ => 0
  | _,_,.real .. => 0
  | _,_,.share _ _ _ l r => charge l+charge r
  | _,_,.clock w _ rad _ _ l r =>
    (match children l r with
      | [] => 0
      | head::rest => income (NativePhysicalPackets.packet read fallback spare roads head rest).paths w rad/w)+
    charge l+charge r

def headCharge {t : Tree} (head : Head A t) : ℝ := charge read fallback spare roads (head.view (p:=none))

theorem head_charge {t : Tree} (head : Head A t) (p : Option ℝ) :
    charge read fallback spare roads (head.view (p:=p))=headCharge read fallback spare roads head := by
  cases head <;> rfl

theorem emitted {w : ℝ} {full t : Tree} (view : View A (some w) t)
    (route : NativeColdTerminal.Route w full t) (tail : List (Child A w full)) :
    ((emit view route tail).map (fun x => headCharge read fallback spare roads x.head)).sum=
      charge read fallback spare roads view+(tail.map (fun x => headCharge read fallback spare roads x.head)).sum := by
  induction t generalizing tail with
  | vertex b => cases view <;> simp [emit,charge,headCharge,Head.view]
  | join l u r il ir =>
    cases view with
    | quiet => simp [emit,charge]
    | clock => simp [emit,charge,headCharge,Head.view]
    | share w id band left right =>
      rw [emit,il left (.left route),ir right (.right route)]
      simp only [charge,add_assoc]

theorem children_charge {w : ℝ} {l r : Tree} (left : View A (some w) l) (right : View A (some w) r) :
    ((children left right).map (fun x => headCharge read fallback spare roads x.head)).sum=
      charge read fallback spare roads left+charge read fallback spare roads right := by
  rw [children,emitted,emitted]
  simp

variable (table : Array (Option (Packet G pts)))

theorem emitted_ready {w : ℝ} {full t : Tree} (view : View A (some w) t)
    (route : NativeColdTerminal.Route w full t) (good : Ready read fallback spare roads table view)
    (tail : List (Child A w full))
    (rest : ∀x∈tail,Ready read fallback spare roads table (x.head.view (p:=some w))) :
    ∀x∈emit view route tail,Ready read fallback spare roads table (x.head.view (p:=some w)) := by
  induction t generalizing tail with
  | vertex b =>
    cases view with
    | quiet => simpa only [emit] using rest
    | real b id row a =>
      intro x mem
      rw [emit] at mem
      rcases List.mem_cons.mp mem with rfl|old
      · trivial
      · exact rest _ old
  | join l u r il ir =>
    cases view with
    | quiet => simpa only [emit] using rest
    | clock =>
      intro x mem
      rw [emit] at mem
      rcases List.mem_cons.mp mem with rfl|old
      · exact good
      · exact rest _ old
    | share w id band left right =>
      rw [emit]
      exact il left (.left route) good.1 _ (ir right (.right route) good.2 tail rest)

theorem children_ready {w : ℝ} {l r : Tree} (left : View A (some w) l) (right : View A (some w) r)
    (goodL : Ready read fallback spare roads table left) (goodR : Ready read fallback spare roads table right) :
    ∀x∈children left right,Ready read fallback spare roads table (x.head.view (p:=some w)) :=
  emitted_ready read fallback spare roads table left _ goodL _
    (emitted_ready read fallback spare roads table right _ goodR [] (by simp))

theorem vector_sum {X : Type} {n : Nat} (xs : Vector X n) (f : X→ℝ) :
    (∑i,f (xs.get i))=(xs.toList.map f).sum := by
  have list : (List.finRange n).map xs.get=xs.toList := by
    apply List.ext_getElem
    · simp
    · intro i hi hj
      simp only [List.getElem_map,List.getElem_finRange,Vector.getElem_toList]
      rfl
  rw [←list,List.map_map,←List.sum_toFinset _ (List.nodup_finRange _),List.toFinset_finRange]
  rfl

variable (bank : Bank h)

theorem node (k : Nat) {t : Tree} (head : Head A t) (scope : Range h) {code : Program G pts h k t}
    {p : Option ℝ} (ready : Ready read fallback spare roads table (head.view (p:=p)))
    (compiled : NativeColdBuild.node table bank k head scope=some code) :
    budget k code=headCharge read fallback spare roads head := by
  induction k generalizing t scope p with
  | zero =>
    cases head with
    | real => rfl
    | clock => simp [NativeColdBuild.node] at compiled
  | succ k ih =>
    cases head with
    | real b j idx a => rw [NativeColdBuild.node] at compiled;obtain rfl := Option.some.inj compiled;rfl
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
              have picked : Packet.get table j (xs.map fun v => v.head.id)=some (NativePhysicalPackets.packet read fallback spare roads hd tail).paths := by
                have get := ready.2.2;rw [child] at get;exact get
              obtain rfl := Option.some.inj (gaps.symm.trans picked)
              have recursive (i : Fin (tail.length+1)) :
                  budget k (edges.get i).cell=headCharge read fallback spare roads (xs.get i).head := by
                have found := NativeCappedBuilderReadback.get f ord edges done_ i
                rw [show ord.get i=i from Vector.getElem_ofFn i.isLt] at found
                have member : xs.get i∈children left right := by
                  rw [child,←show xs.toList=hd::tail from by simp [xs]]
                  exact Vector.mem_toList_iff.mpr (Vector.getElem_mem i.isLt)
                have good := children_ready read fallback spare roads table left right ready.1 ready.2.1 _ member
                cases sub : NativeColdBuild.range? scope first i with
                | none => simp [f,sub] at found
                | some part =>
                  cases ok : NativeColdBuild.node table bank k (xs.get i).head part with
                  | none => simp [f,sub,ok] at found
                  | some below =>
                    have eq : (⟨(xs.get i).tree,(xs.get i).route,below,part⟩ : Edge G pts h k w t)=edges.get i := by
                      simpa [f,sub,ok] using found
                    rw [←eq];exact ih (xs.get i).head part good ok
              simp only [budget]
              rw [Finset.sum_congr rfl (fun i _ => recursive i),
                vector_sum xs (fun x => headCharge read fallback spare roads x.head)]
              have total := children_charge read fallback spare roads left right
              rw [child] at total
              change _+((hd::tail).map (fun x => headCharge read fallback spare roads x.head)).sum=_
              rw [total]
              simp only [headCharge,Head.view,charge,child]
              exact (add_assoc _ _ _).symm

theorem fromView (k : Nat) {t : Tree} (view : View A none t) {code : Program G pts h k t}
    (ready : Ready read fallback spare roads table view)
    (compiled : NativeColdBuild.fromView table bank k view=some code) :
    budget k code=charge read fallback spare roads view := by
  cases view with
  | quiet t =>
    cases k with
    | zero => rfl
    | succ k => unfold NativeColdBuild.fromView at compiled;obtain rfl := Option.some.inj compiled;rfl
  | real b j idx a => exact node read fallback spare roads table bank k (.real b j idx a) _ ready compiled
  | clock w pos rad id band left right => exact node read fallback spare roads table bank k (.clock w pos rad id band left right) _ ready compiled

end UndirectedSSSP.NativePhysicalProgramIncome
