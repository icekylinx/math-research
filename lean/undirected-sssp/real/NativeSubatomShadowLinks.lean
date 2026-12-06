import NativeSubatomShadowParents

/-! Ordinary local shadow links. Finite whole-path gates and the two
real endpoints of each pivot corridor seed one reverse discovery pass.
An inherited link retains both its physical ID and its cheapest donor. -/
noncomputable section
namespace UndirectedSSSP.NativeSubatomShadowLinks
open scoped NNReal
open OriginalSSSP (Edges)
open ReferenceShadows (Demand TreeLink CorridorLink GateLink)
open NativeSubatomGateGeometry (radius)
open NativeSubatomShadowParents (index)
open TruncatedPrim (Connected)
open NativeWideBlocks (decode)
variable {n m : Nat} (es : Edges n m) (conn : Connected (OriginalLocal.tagged es)) (s : Fin n) (j : Nat)
set_option quotPrecheck false

def gates :=
  let prices := NativeSubatomGateThreshold.theta es conn s j
  ReferenceShadows.gateLinks (fun x : Fin (4*n) => (decode x).site) prices.get

def cutIds :=
  let r := NativeLocalFastOwners.records es conn s
  let k := NativeLocalEntrance.keep es conn
  (List.finRange m).filter (fun i => let e := es.get i
    k.get i && decide ((r.get e.left).item.host≠(r.get e.right).item.host))

theorem cuts : cutIds es conn s=NativeLocalCorridorRows.ids es conn s := by
  unfold cutIds NativeLocalCorridorRows.ids
  apply List.filter_congr
  intro i _
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true,decide_eq_true_eq,NativeLocalFastOwners.owner]
  rfl

def corridors : List (CorridorLink n m) := (cutIds es conn s).map (fun i =>
  let e := es.get i
  ⟨e.left,e.right,(i,false),e.weight⟩)

def seeds := (gates es conn s j).map GateLink.demand ++
  (corridors es conn s).flatMap (CorridorLink.demands (4*n))

def inherited := ReferenceShadows.treeLinks (index es conn s) (seeds es conn s j)

theorem cost (r : Demand n) (mem : r∈seeds es conn s j) : radius es conn s r.anchor≤r.price := by
  rcases List.mem_append.mp mem with gate|corr
  · obtain ⟨g,member,rfl⟩ := List.mem_map.mp gate
    obtain ⟨anchor,entry⟩ := (ReferenceShadows.gate_link_iff _ _ g).mp member
    have at_ : (NativeSubatomGateThreshold.theta es conn s j).get g.state=(g.price:NativeLocalGatePass.Price) := entry
    have paid := NativeSubatomGateGeometry.pays es conn s j g.state
    rw [at_] at paid
    change radius es conn s g.shadow≤g.price
    rw [anchor]
    exact WithTop.coe_le_coe.mp paid
  · obtain ⟨c,member,at_⟩ := List.mem_flatMap.mp corr
    obtain ⟨i,used,rfl⟩ := List.mem_map.mp member
    rw [cuts] at used
    have different := ((NativeLocalCorridorRows.listed es conn s i).mp used).2
    have covers : OwnerForest.Covers es (NativeLocalEntrance.keep es conn).get := by
      rw [NativeLocalEntrance.keep_exact];exact OriginalLocal.covered es
    have paid := OwnerForest.different_pays covers (NativeLocalPivots.bits es conn s).get
      (show LocalArms.Uses es (es.get i).left i (es.get i).right from ⟨_,rfl,rfl,.inl ⟨rfl,rfl⟩⟩) different
    simp only [CorridorLink.demands,List.mem_cons,List.not_mem_nil,or_false] at at_
    rcases at_ with rfl|rfl
    · exact_mod_cast (le_max_left ..).trans paid
    · exact_mod_cast (le_max_right ..).trans paid

theorem physical {r : TreeLink n m} (mem : r∈inherited es conn s j) :
    LocalArms.Uses es r.child r.edge r.parent ∧ (es.get r.edge).weight≤(ofLex r.stamp).1 ∧
    ∃d∈seeds es conn s j,ReferenceShadows.Descends (index es conn s) d.anchor r.child ∧ d.stamp=r.stamp := by
  obtain ⟨actual,src⟩ := ReferenceShadows.tree_link_origin _ _ mem
  exact ⟨(NativeSubatomShadowParents.arm es conn s _ _ _ actual).1,
    ReferenceShadows.tree_link_paid _ _ (radius es conn s) (fun i => (es.get i).weight)
      (fun x y i par => (NativeSubatomShadowParents.arm es conn s x y i par).2) (cost es conn s j) mem,src⟩

theorem admitted {x y : Fin n} {i : Fin m} (par : (index es conn s).parents.get x=some (y,i))
    (allow : ℝ≥0→Prop) (down : ∀{a b},a≤b → allow b → allow a) :
    (∃p,(⟨x,y,i,p⟩ : TreeLink n m)∈inherited es conn s j ∧ allow (ofLex p).1) ↔
      ∃d∈seeds es conn s j,ReferenceShadows.Descends (index es conn s) d.anchor x ∧ allow d.price :=
  ReferenceShadows.tree_link_admits _ _ par allow down

theorem count : (gates es conn s j).length+(corridors es conn s).length+(inherited es conn s j).length≤
      5*n+1+2*(n/NativeLocalPivots.limit n) := by
  have ng : (gates es conn s j).length≤4*n := (List.length_filterMap_le ..).trans_eq List.length_finRange
  have nc : (corridors es conn s).length≤1+2*(n/NativeLocalPivots.limit n) := by
    rw [corridors,List.length_map,cuts]
    exact NativeLocalCorridorRows.local_size ..
  have nt : (inherited es conn s j).length≤n := ReferenceShadows.tree_links_count ..
  omega

end UndirectedSSSP.NativeSubatomShadowLinks
