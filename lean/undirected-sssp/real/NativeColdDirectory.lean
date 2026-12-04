import NativeFrameIndex

/-! A typed logical tree with arbitrary payloads on branch nodes compiles
to one packed Euler array of integer depths and branch records. Once
leaf offsets have been stored, a lookup performs a single constant-size
Euler RMQ and one array read. No path-valued pointer is materialized. -/

noncomputable section
namespace UndirectedSSSP.NativeColdDirectory

open MarkTree (Site)
open AffordablePlacement (Container)
open NativeClockLCA (offset size)
open NativeVirtualRosters (lca)

inductive Tree (A : Type*) where
  | tip
  | fork (label : A) (left right : Tree A)

def erase : Tree A → MarkTree.Tree ℝ
  | .tip => .vertex false
  | .fork _ l r => .join (erase l) 0 (erase r)

def tag : (t : Tree A) → Container (erase t) → Option A
  | .tip,.here => none
  | .fork a _ _,.here => some a
  | .fork _ l _,.left p => tag l p
  | .fork _ _ r,.right p => tag r p

abbrev Entry (A : Type*) := Option A × Int

def emit : Tree A → Int → List (Entry A) → List (Entry A)
  | .tip,d,tail => (none,d)::tail
  | .fork a l r,d,tail =>
    let here : Entry _ := (some a,d)
    here::emit l (d+1) (here::emit r (d+1) (here::tail))

theorem emitted (t : Tree A) (d : Int) (tail : List (Entry A)) :
    emit t d tail=NativeClockLCA.entries (erase t) (tag t) d++tail := by
  induction t generalizing d tail with
  | tip => rfl
  | fork a l r il ir =>
    change _=(some a,d)::((NativeClockLCA.entries (erase l) (tag l) (d+1)++
      (some a,d)::(NativeClockLCA.entries (erase r) (tag r) (d+1)++[(some a,d)]))++tail)
    simp [emit,il,ir,List.append_assoc]

def data (t : Tree A) := (emit t 0 []).toArray

theorem count (t : Tree A) : (data t).size=size (erase t) := by
  simp [data,emitted,NativeClockLCA.length]

def at_ (v : Array (Entry A)) (i : Nat) := v[i]?.getD (none,0)
def depth (v : Array (Entry A)) (i : Nat) := (at_ v i).2

theorem read (t : Tree A) (i : Nat) (hit : i<size (erase t)) :
    at_ (data t) i=NativeClockLCA.visit (erase t) (tag t) 0 i := by
  have bound : i<(NativeClockLCA.entries (erase t) (tag t) 0).length := by rwa [NativeClockLCA.length]
  simpa [at_,data,emitted,List.getElem?_eq_getElem bound] using NativeClockLCA.entries_get (erase t) (tag t) 0 i hit

structure Index (A : Type*) where
  tape : Array (Entry A)
  ranges : EulerRMQ.Index tape.size (RMQSize.size tape.size)

def prepare (t : Tree A) : Index A :=
  let tape := data t
  ⟨tape,EulerRMQ.build (depth tape) tape.size (RMQSize.size tape.size)⟩

def lookup (p : Index A) (x y : Nat) :=
  (at_ p.tape (EulerRMQ.query (depth p.tape) p.ranges (min x y) (max x y))).1

theorem resolves (t : Tree A) (x y : Site (erase t)) :
    lookup (prepare t) (offset x) (offset y)=tag t (lca x y) := by
  let tape := data t
  let n := tape.size
  have sz : n=size (erase t) := count t
  let a := min (offset x) (offset y)
  let b := max (offset x) (offset y)
  have live : b<n := sz ▸ max_lt (NativeClockLCA.offset_lt x) (NativeClockLCA.offset_lt y)
  have steps : SignBlocks.UnitSteps (depth tape) n := by
    intro i h
    have hi : i+1<size (erase t) := sz ▸ h
    have here := congrArg Prod.snd (read t i (by omega))
    have next := congrArg Prod.snd (read t (i+1) hi)
    change _=depth tape i+1 ∨ _=depth tape i-1
    dsimp only [depth,tape];rw [here,next]
    exact NativeClockLCA.unit_steps (erase t) (tag t) 0 i hi
  let j := EulerRMQ.query (depth tape) (prepare t).ranges a b
  have pick : RangeMin.Attains (depth tape) a (b+1) j :=
    EulerRMQ.correct _ n _ a b steps (RMQSize.small n).1 (min_le_max ..) live
  have valid : j<size (erase t) := by have := pick.2.1;omega
  have smallest : RangeMin.Attains (fun i => (NativeClockLCA.visit (erase t) (tag t) 0 i).2) a (b+1) j := by
    refine ⟨pick.1,pick.2.1,?_⟩
    intro q l r
    have inBounds : q<size (erase t) := by omega
    have e := pick.2.2 q l r
    change (at_ (data t) j).2≤(at_ (data t) q).2 at e
    rwa [read t j valid,read t q inBounds] at e
  exact (congrArg Prod.fst (read t j valid)).trans (NativeClockLCA.interval (erase t) (tag t) 0 x y j smallest)

theorem setup (t : Tree A) :
    (prepare t).tape.size+RMQSize.setupCells (prepare t).tape.size≤41*(size (erase t)+1) := by
  change (data t).size+RMQSize.setupCells (data t).size≤_
  rw [count];have bound := RMQSize.linear (size (erase t));omega

end UndirectedSSSP.NativeColdDirectory
