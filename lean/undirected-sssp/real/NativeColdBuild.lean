import NativeColdAtlas
import NativeColdOffsets
import NativeCappedValidity

/-! Assemble the cap-exhausting recursive program from one original
physical tree. Each parent reads its certificate packet by preorder ID
and checks the cached child IDs against the actual filtered roster. The
program stores child programs, routes, and leaf intervals in one flat
vector per parent, with a single global child-selection RMQ. -/

noncomputable section
namespace UndirectedSSSP.NativeColdBuild

open scoped NNReal
open NativeColdGeometry (Tree View)
open NativeColdFrontier (Head Child children)
open NativeColdIntervals (Range)
open NativeColdTerminal (Route)
open NativeColdProgram (Program Terminal)
open NativeClockGaps (Anchors)
open NativeGapRelease (Children)
open NativeColdOffsets (Bank)
open NativeSplitBlocks (Index)
open OriginalOutput (Graph)

variable {A T V I : Type} {G : Graph V ℝ≥0 I} {pts : Anchors A V}

structure Packet (G : Graph V ℝ≥0 I) (pts : Anchors A V) where
  count : Nat
  ids : Vector Nat (count+1)
  paths : Children G pts count

def Packet.get (v : Array (Option (Packet G pts))) (id : Nat) (ids : Vector Nat (m+1)) : Option (Children G pts m) := do
  let p : Packet G pts ← v[id]?.join
  if same : p.count=m then
    let known : Vector Nat (m+1) := same ▸ p.ids
    if known.toArray==ids.toArray then some (same ▸ p.paths) else none
  else none

theorem Packet.found (v : Array (Option (Packet G pts))) (id : Nat) (ids : Vector Nat (m+1))
    (paths : Children G pts m) (source : v[id]?.join=some ⟨m,ids,paths⟩) : Packet.get v id ids=some paths := by
  simp [Packet.get,source]

def range? (r : Range h) (first : Fin (m+1) → Nat) (i : Fin (m+1)) : Option (Range h) := do
  let a := if i.val=0 then r.first.val else first i
  let z := if ok : i.val+1<m+1 then first ⟨i.val+1,ok⟩-1 else r.last.val
  if enough : a≤z ∧ z<2^h then some ⟨⟨a,enough.1.trans_lt enough.2⟩,⟨z,enough.2⟩,enough.1⟩ else none

theorem range_exact (r : Range h) (kids : NativeColdBands.Children r m) (i : Fin (m+1)) :
    range? r (fun j => (kids.first.get j).val) i=some (kids.row i) := by
  let a := (kids.row i).first
  let z := (kids.row i).last
  have l : (if i.val=0 then r.first.val else (kids.first.get i).val)=a.val := by
    unfold a NativeColdBands.Children.row NativeColdBands.Children.lower;split <;> rfl
  have u : (if ok : i.val+1<m+1 then (kids.first.get ⟨i.val+1,ok⟩).val-1 else r.last.val)=z.val := by
    unfold z NativeColdBands.Children.row NativeColdBands.Children.upper;split <;> rfl
  have enough : a.val≤z.val ∧ z.val<2^h := ⟨(kids.row i).ordered,z.isLt⟩
  simp only [range?,l,u,dite_eq_left enough]
  rfl

structure Edge (G : Graph V ℝ≥0 I) (pts : Anchors A V) (h k : Nat) (w : ℝ) (t : Tree) where
  target : Tree
  route : Route w t target
  cell : Program G pts h k target
  interval : Range h

def node (packets : Array (Option (Packet G pts))) (bank : Bank h) :
    (k : Nat) → {t : Tree} → Head A t → Range h → Option (Program G pts h k t)
  | 0,_,.real b _ _ _,_ => some (.leaf b)
  | 0,_,.clock ..,_ => none
  | _+1,_,.real b _ _ _,_ => some (.inl (.leaf b))
  | k+1,_,@Head.clock _ left right w pos spare id _ l r,scope => do
    let t := MarkTree.Tree.join left w right
    let sentinel ← bank.stops[id]?.join
    match children l r with
    | [] => none
    | head::rest =>
      let group : Vector (Child A w t) (rest.length+1) := ⟨(head::rest).toArray,by simp⟩
      let paths ← Packet.get packets id (group.map (fun x => x.head.id))
      let ordinals : Vector (Fin (rest.length+1)) (rest.length+1) := Vector.ofFn id_
      let edges ← ordinals.mapM (fun i => do
        let child := group.get i
        let part ← range? scope (fun j => (group.get j).head.segment.first) i
        let below ← node packets bank k child.head part
        pure (⟨child.tree,child.route,below,part⟩ : Edge G pts h k w t))
      let directory : NativeColdPivot.Directory h rest.length := ⟨bank.index,bank.leaves,sentinel,edges.map Edge.interval⟩
      pure (.inr ⟨w,pos,spare,rest.length,scope,paths,directory,(fun i => (edges.get i).target),(fun i => (edges.get i).route),
        (fun i => (edges.get i).cell)⟩)
where
  id_ {n : Nat} (i : Fin n) := i

def full (h : Nat) : Range h := ⟨NativeSplitBase.origin h,NativeSplitBlocks.last h,Nat.zero_le _⟩

def fromView (packets : Array (Option (Packet G pts))) (bank : Bank h) (k : Nat) {t : Tree}
    (v : View A none t) : Option (Program G pts h k t) := by
  cases v with
  | quiet t =>
    cases k with
    | zero => exact some (.quiet t)
    | succ k => exact some (.inl (.quiet t))
  | real b id rank a => exact node packets bank k (.real b id rank a) (full h)
  | clock w pos spare id band left right => exact node packets bank k (.clock w pos spare id band left right) (full h)

structure Prepared (G : Graph V ℝ≥0 I) (pts : Anchors A V) (h : Nat) (t : Tree) where
  depth : Nat
  leaders : Array (Index h)
  program : Program G pts h depth t

def build (packets : Array (Option (Packet G pts))) (reserve : Nat → ℝ) (names : Vector (Option A) (2^h))
    (t : Tree) (positive : CompleteNativeGrid.PositiveWidths t) : Option (Prepared G pts h t) := do
  let geom := NativeColdGeometry.build reserve (NativeColdGeometry.read names) none 0 0 t positive
  let cube := NativeColdAuxiliary.root geom.view
  let bank := NativeColdOffsets.build h geom.nextNode cube
  let program ← fromView packets bank geom.nextNode geom.view
  pure ⟨geom.nextNode,bank.leaders,program⟩

end UndirectedSSSP.NativeColdBuild
