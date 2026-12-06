import NativeSubatomInternalForest
import NativeSubatomShadowRoutes

/-! The complete unsorted event bank on four ordinary copies and one
silent shadow per physical vertex. Each event has its actual numbered
source or gate address. Admitting a row always preserves the local name. -/
noncomputable section
namespace UndirectedSSSP.NativeSubatomMergeEdges
open scoped NNReal
open OriginalSSSP (Edges)
open TruncatedPrim (Connected)
open NativeLocalGatePass (Price)
open NativeMergeHierarchy (Link Arc)
open NativeWideBlocks (decode)
open NativeSubatomCutOrder (ground)
open NativeBareComponents (block connected)
open NativeSubatomGateRows (edges E)
open NativeSubatomShadowLinks (gates corridors inherited)
open ReferenceShadows (GateLink CorridorLink TreeLink)
open Bottleneck (Path)
variable {n m : Nat} (es : Edges n m) (conn : Connected (OriginalLocal.tagged es)) (s : Fin n) (j : Nat)
set_option quotPrecheck false
local notation "net" => edges es conn s j
local notation "elist" => NativeSubatomInternalForest.selected es conn s j
abbrev Point (n : Nat) := Fin (4*n+n)
def real (x : Fin (4*n)) : Point n := x.castAdd n
def shadow (x : Fin n) : Point n := Fin.natAdd (4*n) x
def site : Point n→Fin n := Fin.addCases (fun x => (decode x).site) id

inductive Origin (n m e : Nat) where
  | inside (id : Fin e)
  | state (x : Fin (4*n))
  | corridor (id : Fin m)
  | arm (id : Fin m) (donor : Nat)
  deriving DecidableEq
abbrev Event := Link (4*n+n) (Origin n m (E es conn s j)) ℝ≥0

def inner (i : Fin (E es conn s j)) : Event es conn s j :=
  let e := (net).get i
  ⟨real e.left,real e.right,.inside i,e.weight⟩

def gate {k : Nat} (g : GateLink n (4*n)) : Link (4*n+n) (Origin n m k) ℝ≥0 :=
  ⟨real g.state,shadow g.shadow,.state g.state,g.price⟩

def corridor {k : Nat} (c : CorridorLink n m) : Link (4*n+n) (Origin n m k) ℝ≥0 :=
  ⟨shadow c.tail,shadow c.head,.corridor c.dart.1,c.price⟩

def arm {k : Nat} (t : TreeLink n m) : Link (4*n+n) (Origin n m k) ℝ≥0 :=
  ⟨shadow t.child,shadow t.parent,.arm t.edge (ofLex t.stamp).2,(ofLex t.stamp).1⟩

def events : List (Event es conn s j) :=
  let rows := net
  let innerRows := (elist).map (fun i => let e := rows.get i
    (⟨real e.left,real e.right,.inside i,e.weight⟩ : Event es conn s j))
  innerRows ++ (gates es conn s j).map gate ++ (corridors es conn s).map corridor ++ (inherited es conn s j).map arm

theorem sources : events es conn s j=(elist).map (inner es conn s j) ++ (gates es conn s j).map gate ++
    (corridors es conn s).map corridor ++ (inherited es conn s j).map arm := rfl

theorem count : (events es conn s j).length≤9*n+1+2*(n/NativeLocalPivots.limit n) := by
  simp only [sources,List.length_append,List.length_map]
  have one := NativeSubatomInternalForest.count es conn s j
  have two := NativeSubatomShadowLinks.count es conn s j
  omega

variable (allow : Price→Bool)
def name : Point n→NativeSubatomCutClasses.Class es conn s j allow :=
  Fin.addCases (NativeSubatomCutOrder.name es conn s j allow)
    (fun x => Sum.inl (block es (ground es allow) x))

theorem groundArc {x y : Fin n} {i : Fin m} (edge : LocalArms.Uses es x i y) (cheap : allow ((es.get i).weight:Price)=true) :
    block es (ground es allow) x=block es (ground es allow) y := by
  apply (connected ..).mpr
  exact .cons ⟨i,edge,(show (ground es allow).get i=allow ((es.get i).weight:Price) from Vector.getElem_map _ i.isLt) ▸ cheap⟩ (.nil _)

variable (down : ∀{a b},a≤b → allow b=true → allow a=true) (finite : allow ⊤=false)
include down finite in
theorem named (r : Event es conn s j) (mem : r∈events es conn s j) (cheap : allow (r.height:Price)=true) :
    name es conn s j allow r.tail=name es conn s j allow r.head := by
  rw [sources] at mem
  simp only [List.mem_append,List.mem_map] at mem
  rcases mem with (((⟨i,hit,rfl⟩|⟨g,found,rfl⟩)|⟨c,found,rfl⟩)|⟨t,found,rfl⟩)
  · have conn_ := (NativeSubatomInternalForest.cut es conn s j allow down _ _).mp
      (show Path (NativeSubatomInternalForest.Kept es conn s j allow) ((net).get i).left ((net).get i).right from
        .cons ⟨i,hit,⟨_,rfl,rfl,.inl ⟨rfl,rfl⟩⟩,cheap⟩ (.nil _))
    simpa only [name,inner,real,Fin.addCases_left] using (NativeSubatomCutClasses.component es conn s j allow down finite conn_).2.1
  · obtain ⟨p,stamp⟩ := (ReferenceShadows.gate_link_iff _ _ g).mp found
    have val_ : (NativeSubatomGateThreshold.theta es conn s j).get g.state=(g.price:Price) := stamp
    have on_ := (NativeSubatomCutOrder.opened es conn s j allow down finite g.state).mpr (val_.symm ▸ cheap)
    simp only [gate,real,shadow,name,Fin.addCases_left,Fin.addCases_right,NativeSubatomCutOrder.name,on_,↓reduceIte]
    exact congrArg Sum.inl (congrArg (block es (ground es allow)) p.symm)
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp found
    simp only [corridor,name,shadow,Fin.addCases_right,Sum.inl.injEq]
    exact groundArc es allow (i:=i) ⟨_,rfl,rfl,.inl ⟨rfl,rfl⟩⟩ cheap
  · obtain ⟨inc,smaller,_⟩ := NativeSubatomShadowLinks.physical es conn s j found
    simp only [arm,name,shadow,Fin.addCases_right,Sum.inl.injEq]
    exact groundArc es allow inc (down (WithTop.coe_le_coe.mpr smaller) cheap)

include down finite in
theorem path {x y : Point n} (p : Path (Arc (events es conn s j) (fun w => allow (w:Price)=true)) x y) :
    name es conn s j allow x=name es conn s j allow y := by
  induction p with
  | nil => rfl
  | cons edge _ ih =>
    obtain ⟨r,mem,cheap,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := edge
    · exact (named es conn s j allow down finite r mem cheap).trans ih
    · exact (named es conn s j allow down finite r mem cheap).symm.trans ih

end UndirectedSSSP.NativeSubatomMergeEdges
