import NativeDiscoveryMounted
import NativeNumericalNeighbors

/-! Register the numeric and certified versions of a finite parent
together. The certificate supplies the exact amount read by each
scalar message. The registered period comes from the actual ordinal
level of the parent. -/
noncomputable section
set_option quotPrecheck false
namespace UndirectedSSSP.NativeDiscoveryPacketCatalog
open scoped NNReal BigOperators
open NativeMergeHierarchy (Tree Link)
open NativeGroupKeys (Member)
open NativeGroupProjection (address)
open NativeClockGaps (Leg Anchors)
open NativeDiscoveryDirectory (Cache)
open NativeLocalGatePass (Price)
open NativeRosterDirectory (Compiled)
variable {n v w b : Nat} {I V J : Type*} {G : OriginalOutput.Graph V ℝ≥0 J} {pts : Anchors (Fin n) V}

structure Packet (G : OriginalOutput.Graph V ℝ≥0 J) (pts : Anchors A V) where
  count : Nat
  unit : ℝ≥0
  mass : ℝ≥0
  certified : NativeGapRelease.Children G pts count
  numeric : NativeNumericalNeighbors.Numeric A count
  messages : ∀{w} (f : NativeClockMachine.Frame w) bits i z,
    NativeNumericalNeighbors.messages numeric f bits i z=NativeColdPhysical.messages certified f bits i z
  bounded : (∑i,(certified.between i).cost)≤8*(mass:ℝ)+2*(unit:ℝ)*(count+1:Nat)

variable (rs : List (Link n I (Fin b))) (embed : Fin v→Fin n) (height : Fin (b+1)→Price)
  (planning : Vector (ShadowCompiler.Row (Fin v) Price) w) (price : Fin w→ℝ≥0) (fee : Link n I Nat→ℝ≥0)
variable (unit : Fin b→ℝ≥0)
def level (h : Nat) := if fits : h<b then unit ⟨h,fits⟩ else 0

theorem boundary (idx : Compiled rs) (a : Member rs) (l r : Tree n I Nat) (e : Link n I Nat)
    (stored : a.val.tree=.join l e r) (finite : ∀i,height i.castSucc=(unit i:Price))
    (i : Fin (idx.data.get (address rs a)).size) :
    height (NativeCatalogBoundaries.cut rs ((idx.kids (address rs a)).get i))=(level unit e.height:Price) := by
  let u := (idx.kids (address rs a)).get i
  let cut := NativeCatalogBoundaries.cut rs u
  obtain ⟨q,load,_,parent⟩ := idx.covered u
  have lab := Option.some.inj (load.symm.trans (idx.read (address rs a) i))
  have here := parent.symm.trans (congrArg Sigma.fst lab)
  have fit := NativeCatalogBoundaries.bounded rs u.val u.property _ ((NativeRosterChildren.parent_group rs u a l r e stored).mp here)
  have eq : cut.val=e.height := NativeRosterFinish.child_level rs idx a l r e stored i
  have loc : cut=(⟨e.height,fit⟩ : Fin b).castSucc := Fin.ext eq
  change height cut=_
  rw [loc,finite,level,dite_eq_left fit]

variable (cache : Cache rs embed height planning price fee)
local notation "idx" => cache.ready.idx
def parent (legs : NativeCertificateOrder.Edges (NativeIntegerRouting.state rs) G pts)
    (priced : ∀r t (found : (NativeIntegerRouting.state rs).trees.get r=some t) e (used : e∈t.links),(legs r t found e used).cost≤(fee e:ℝ))
    (physical : ∀i,∃edge : Leg G pts (embed (planning.get i).tail) (embed (planning.get i).head),edge.cost=(price i:ℝ))
    (full : (NativePhysicalPreorder.run (NativeIntegerRouting.state rs)).sites.Perm (List.finRange n))
    (finite : ∀i,height i.castSucc=(unit i:Price)) (cost : ∀i,(planning.get i).cost=(price i:Price))
    (a : Member rs) : Option (Packet G pts) :=
  match stored : a.val.tree with
  | .leaf _ => none
  | .join l e r => by
    let p := address rs a
    let d := ((idx).data.get p).size
    have pos : 0<d := NativeRosterFinish.size_positive rs idx a l r e stored
    let start := cache.label ⟨p,⟨0,pos⟩⟩
    let result := NativeDiscoveryDirectory.run rs embed height planning price fee cache p start
    let amounts := NativeDiscoveryMounted.funds rs embed height planning price fee cache a
    let certified := NativeDiscoveryMounted.packet rs embed height planning price fee cache a l r e stored legs priced physical full
    let size := NativeDiscoveryMounted.size rs embed height planning price fee cache a l r e stored full
    let numeric := NativeNumericalNeighbors.record result.marks size amounts
    have size_ : d-1+1=d := by omega
    have bill := NativeDiscoveryMounted.actual_bill rs embed height planning price fee cache a l r e stored legs priced physical full
      (level unit e.height) cost (boundary rs height unit idx a l r e stored finite)
    exact some ⟨d-1,level unit e.height,NativeDiscoveryLocalBills.mass fee a.val.tree,certified,numeric,
      fun f bits i z => NativeNumericalNeighbors.recorded _ size amounts _ f bits i z,bill.trans_eq (congrArg (fun k : Nat => 8*(NativeDiscoveryLocalBills.mass fee a.val.tree:ℝ)+2*(level unit e.height:ℝ)*k) size_.symm)⟩

end UndirectedSSSP.NativeDiscoveryPacketCatalog
