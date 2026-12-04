import NativeClockOffsets

/-! A numbered Euler tour whose runtime records contain only interval
endpoints, the frame-owner slot, and the node's unit. All sibling widths
are cached in a single bottom-up traversal. -/
namespace UndirectedSSSP.NativeSoftBodyEulerWords
open AffordablePlacement (Container front rear span)
open NativeClockLCA (size entries)
open MarkTree (Site)

structure Word where
  enter : Nat
  leave : Nat
  ownerSlot : Nat
  unit : ℝ
deriving Inhabited

inductive Layout : MarkTree.Tree ℝ → Type where
  | leaf (m : _) : Layout (.vertex m)
  | fork {l r} (a : Layout l) (w : ℝ) (b : Layout r) (interval tour : Nat) : Layout (.join l w r)

def interval : Layout g → Nat
  | .leaf _ => 2
  | .fork _ _ _ k _ => k

def tour : Layout g → Nat
  | .leaf _ => 1
  | .fork _ _ _ _ k => k

def prepare : (g : MarkTree.Tree ℝ) → Layout g
  | .vertex m => .leaf m
  | .join l w r =>
    let a := prepare l
    let b := prepare r
    .fork a w b (interval a+interval b+3) (tour a+tour b+3)

@[simp] theorem interval_exact (g : MarkTree.Tree ℝ) : interval (prepare g)=span g := by
  induction g with
  | vertex => rfl
  | join l w r il ir => change interval (prepare l)+interval (prepare r)+3=_; rw [il,ir]; rfl

@[simp] theorem tour_exact (g : MarkTree.Tree ℝ) : tour (prepare g)=size g := by
  induction g with
  | vertex => rfl
  | join l w r il ir => change tour (prepare l)+tour (prepare r)+3=_; rw [il,ir]; rfl

/-- The middle visit is the slot owned by a binary clock. A leaf owns its sole visit. -/
def owner : {g : MarkTree.Tree ℝ} → Container g → Nat
  | .vertex _, .here => 0
  | .join l _ _, .here => size l+1
  | _, .left x => 1+owner x
  | .join l _ _, .right x => size l+2+owner x

def name (base euler : Nat) (c : Container g) : Word :=
  ⟨base+front c,base+rear c,euler+owner c,c.height⟩

private theorem left {l r : MarkTree.Tree ℝ} {w : ℝ} (base euler : Nat) :
    (fun c : Container l => name base euler (Container.left (w:=w) (r:=r) c))=name (base+1) (euler+1) := by
  funext c
  simp [name,front,rear,owner,Container.height,Nat.add_assoc,Nat.add_comm]

private theorem right {l r : MarkTree.Tree ℝ} {w : ℝ} (base euler : Nat) :
    (fun c : Container r => name base euler (Container.right (l:=l) (w:=w) c))=
      name (base+span l+2) (euler+size l+2) := by
  funext c
  simp [name,front,rear,owner,Container.height,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

abbrev Sample := Word × Int

def emit : Layout g → Nat → Nat → Int → List Sample → List Sample
  | .leaf _, base,euler,d,tail => (⟨base,base+2,euler,0⟩,d)::tail
  | .fork a w b width _,base,euler,d,tail =>
    let here : Sample := (⟨base,base+width,euler+tour a+1,w⟩,d)
    here :: emit a (base+1) (euler+1) (d+1)
      (here :: emit b (base+interval a+2) (euler+tour a+2) (d+1) (here::tail))

theorem emit_exact (g : MarkTree.Tree ℝ) (base euler : Nat) (d : Int) (tail : List Sample) :
    emit (prepare g) base euler d tail=entries g (name base euler) d ++ tail := by
  induction g generalizing d base euler tail with
  | vertex m => simp [emit,prepare,entries,name,front,rear,span,owner,Container.height,BarrierOrder.unit]
  | join l w r il ir =>
    simp only [prepare,emit,interval_exact,tour_exact,il,ir,entries,left,right,List.cons_append,
      List.append_assoc,List.nil_append]
    simp [name,front,rear,span,owner,Container.height,BarrierOrder.unit,Nat.add_assoc]

/-- The leaf table is in DFS rank order, so a physical leaf read can use
the integer rank supplied at relocation. -/
def leaves : Layout g → Nat → Nat → List Word → List Word
  | .leaf _, base,euler,tail => ⟨base,base+2,euler,0⟩::tail
  | .fork a _ b _ _,base,euler,tail =>
    leaves a (base+1) (euler+1) (leaves b (base+interval a+2) (euler+tour a+2) tail)

theorem leaves_exact (g : MarkTree.Tree ℝ) (base euler : Nat) (tail : List Word) :
    leaves (prepare g) base euler tail=
      (NativeOldFibers.leaves g).map (fun x => name base euler (Container.leaf x)) ++ tail := by
  induction g generalizing base euler tail with
  | vertex m => simp [leaves,prepare,NativeOldFibers.leaves,Container.leaf,name,front,rear,span,owner,Container.height,BarrierOrder.unit]
  | join l w r il ir =>
    simp only [prepare,leaves,interval_exact,tour_exact,il,ir,NativeOldFibers.leaves,
      List.map_append,List.map_map,Function.comp_def,Container.leaf,List.append_assoc]
    have L (x : Site l) := congrFun (left (r:=r) (w:=w) base euler) (Container.leaf x)
    have R (x : Site r) := congrFun (right (l:=l) (w:=w) base euler) (Container.leaf x)
    simp only [←L,←R]

end UndirectedSSSP.NativeSoftBodyEulerWords
