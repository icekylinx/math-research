import NativeLargeShellBank
import NativeLargeCutRows
import NativeShadowSweep

/-! Build the large local shadow problem from the actual filtered shell
arcs, their macro-free SCC numbers, and the sparse physical cut IDs.
With these inputs every gate threshold has the strict cycle property. -/
noncomputable section
namespace UndirectedSSSP.NativeLargeGateGeometry
open scoped NNReal
open OriginalSSSP (Edges)
open LocalArms (Uses)
open LocalCopies (Arc Copy)
open NativeWideBlocks (index decode reset price)
open NativeLargePivots (Stage)
open NativeLargeOwners (arms)
open NativeLargeOwnerPaths (host)
open NativeLargeBottlenecks (radius Cheap)
open TruncatedPrim (Connected)
open Bottleneck (Path)
variable {n m j : Nat} {es : Edges n m} {conn : Connected (OriginalLocal.tagged es)} {s : Fin n}
variable (p : Stage es conn s j) (pos : ∀i,0<(es.get i).weight)
variable (out : NativeSmallBranchInput.Result (NativeAuxiliaryForest.input p pos))

abbrev Price := WithTop ℝ≥0
abbrev mac := (NativeLargeShellBank.input p pos out).macros.get
abbrev bank := NativeLargeShellBank.rows p pos out

def net :=
  let mask := mac p pos out
  ((bank p pos out).filter (fun a => !(reset mask a))).map (NativeWideBlocks.link es)

abbrev blocks := (NativeRadialSCC.components (net p pos out)).1
abbrev Block := Fin (blocks p pos out)

def positions : Vector (Block p pos out) (4*n) := (NativeRadialSCC.components (net p pos out)).2.owner.map Fin.rev

theorem rank (x : Fin (4*n)) : (positions p pos out).get x=((NativeRadialSCC.components (net p pos out)).2.owner.get x).rev :=
  Vector.getElem_map _ x.isLt

def projected (classifier : Fin m→Bool) (a : Arc n m) : ShadowCompiler.Row (Fin (4*n)) Price :=
  ⟨index a.tail,index a.head,price es a,reset classifier a⟩

def corridor (i : Fin m) : ShadowCompiler.Row (Fin n) Price := ⟨host p (es.get i).left,host p (es.get i).right,(es.get i).weight,false⟩

def data (front back : Vector Price (blocks p pos out)) : ShadowCompiler.Input (4*n) (blocks p pos out) (Fin n) Price :=
  let r := positions p pos out
  let records := arms p
  let pivots := NativeLargeOwners.sites p
  let physical := fun (x : Fin n) => pivots.get (records x).owner
  let classifier := mac p pos out
  { owner := fun x => physical (decode x).site
    position := r.get
    radius := fun x => (records (decode x).site).bottleneck
    rows := (bank p pos out).map (projected (es:=es) classifier)
    corridors := (NativeLargeCutRows.ids p).map (fun i => ⟨physical (es.get i).left,physical (es.get i).right,(es.get i).weight,false⟩)
    front := front
    back := back }

theorem physical (a : Arc n m) (mem : a∈bank p pos out) :
    (a.id=none ∧ a.tail.site=a.head.site) ∨ ∃i,a.id=some i ∧ Uses es a.tail.site i a.head.site ∧
      (NativeLargeSecondTest.allowed p pos out).get i=true := by
  change a∈NativeLargeShellBank.rows p pos out at mem
  rw [NativeLargeShellBank.source_rows] at mem
  obtain ⟨real,allowed⟩ := List.mem_filter.mp mem
  have inc := ExecutionBridge.actual_arc real
  cases code : a.id with
  | none =>
    exact .inl ⟨rfl,(ExecutionBridge.turn_incidence (by simpa only [ExecutionBridge.augmentedId,code,ExecutionBridge.arcWeight] using inc)).2⟩
  | some i =>
    right
    refine ⟨i,rfl,?_,?_⟩
    · exact ExecutionBridge.numbered_incidence_iff.mp (by
        simpa only [ExecutionBridge.augmentedId,ExecutionBridge.arcWeight,code] using inc)
    · change a.id.elim true (NativeLargeSecondTest.allowed p pos out).get=true at allowed
      simpa only [code,Option.elim_some] using allowed

theorem macro_changes {i : Fin m} (allowed : (NativeLargeSecondTest.allowed p pos out).get i=true)
    (macro_ : mac p pos out i=true) : host p (es.get i).left≠host p (es.get i).right := by
  intro equal
  have a := NativeLargeOwners.address p (arms p (es.get i).left).owner
  have b := NativeLargeOwners.address p (arms p (es.get i).right).owner
  have same := Option.some.inj (a.symm.trans ((congrArg (NativeLargeOwners.positions p).get equal).trans b))
  have zero := NativeLargePrices.same p pos i same
  have live := ((NativeLargeSecondTest.test p pos out i).mp allowed).1
  have radial := (NativeLargePrices.eligible p pos i).mpr ⟨live,by rw [zero,mul_zero]; exact zero_le⟩
  exact Bool.noConfusion (((NativeLargeShellBank.radial p pos out i).mpr ⟨radial,allowed⟩).symm.trans macro_)

theorem endpoints (a : Arc n m) (mem : a∈bank p pos out)
    (changed : radius p a.tail.site≠radius p a.head.site ∨ reset (mac p pos out) a=true) :
    max (radius p a.tail.site) (radius p a.head.site)≤price es a := by
  rcases physical p pos out a mem with ⟨z,same⟩|⟨i,id,inc,allowed⟩
  · rcases changed with ne|reset_
    · exact False.elim (ne (congrArg (radius p) same))
    · simp [reset,z] at reset_
  · have pay := NativeLargeBottlenecks.paid p (b:=(es.get i).weight)
        (.cons ⟨i,le_rfl,inc⟩ (.nil _))
    have bound : max (radius p a.tail.site) (radius p a.head.site)≤(es.get i).weight := by
      apply pay
      rcases changed with ne|reset_
      · exact .inl ne
      · right
        have kind : mac p pos out i=true := by simpa [reset,id] using reset_
        have different := macro_changes p pos out allowed kind
        obtain ⟨_,look,_,dir⟩ := inc
        obtain rfl := Option.some.inj look
        rcases dir with ⟨l,r⟩|⟨l,r⟩
        · rwa [l,r] at different
        · exact Ne.symm (l ▸ r ▸ different)
    simpa only [price,id,Option.elim_some] using bound

theorem ordered {a : Arc n m} (mem : a∈bank p pos out) (ordinary : reset (mac p pos out) a=false) :
    (positions p pos out).get (index a.tail)≤(positions p pos out).get (index a.head) := by
  rw [rank,rank]
  apply Fin.rev_le_rev.mpr
  apply (NativeRadialSCC.valid (net p pos out)).sinkFirst (NativeWideBlocks.link es a)
  exact List.mem_map.mpr ⟨a,List.mem_filter.mpr ⟨mem,by simp [ordinary]⟩,rfl⟩

variable (front back : Vector Price (blocks p pos out))

theorem route (a : Arc n m) (mem : a∈bank p pos out) : ShadowCompiler.cheapPath (data p pos out front back)
    (price es a:Price) (host p a.tail.site) (host p a.head.site) := by
  rcases physical p pos out a mem with ⟨_,same⟩|⟨i,id,inc,_⟩
  · rw [same]; exact .nil _
  · have old := NativeLargeCutRows.oriented p inc
    apply old.mono
    rintro x y ⟨t,listed,cost,direction⟩
    refine ⟨corridor p t,List.mem_map.mpr ⟨t,listed,rfl⟩,?_,direction⟩
    change ((es.get t).weight:Price)≤(price es a:Price)
    apply WithTop.coe_le_coe.mpr
    simpa [price,id] using cost

theorem geometry : ShadowCompiler.Geometry (data p pos out front back) := by
  constructor
  · rintro e member normal
    obtain ⟨a,listed,rfl⟩ := List.mem_map.mp member
    exact ordered p pos out listed normal
  · rintro e member different
    obtain ⟨a,listed,rfl⟩ := List.mem_map.mp member
    change (radius p (decode (index a.tail)).site:Price)≠(radius p (decode (index a.head)).site:Price) at different
    simp only [NativeWideBlocks.decode_index,ne_eq,WithTop.coe_eq_coe] at different
    change max (radius p (decode (index a.tail)).site:Price) (radius p (decode (index a.head)).site:Price)≤(price es a:Price)
    simp only [NativeWideBlocks.decode_index,←WithTop.coe_max,WithTop.coe_le_coe]
    exact endpoints p pos out a listed (.inl different)
  · rintro e member macro_
    obtain ⟨a,listed,rfl⟩ := List.mem_map.mp member
    change (radius p (decode (index a.tail)).site:Price)≤(price es a:Price)
    rw [NativeWideBlocks.decode_index,WithTop.coe_le_coe]
    exact (le_max_left ..).trans (endpoints p pos out a listed (.inr macro_))
  · rintro e member
    obtain ⟨a,listed,rfl⟩ := List.mem_map.mp member
    change ShadowCompiler.cheapPath _ (price es a:Price) (host p (decode (index a.tail)).site) (host p (decode (index a.head)).site)
    simpa only [NativeWideBlocks.decode_index] using route p pos out front back a listed

theorem acyclic (cut : Price) {x y}
    (e : ShadowCompiler.quotientArc (data p pos out front back) cut x y)
    (path : Path (ShadowCompiler.quotientArc (data p pos out front back) cut) y x) : x=y :=
  ShadowCompiler.acyclic _ (geometry p pos out front back) cut e path

end UndirectedSSSP.NativeLargeGateGeometry
