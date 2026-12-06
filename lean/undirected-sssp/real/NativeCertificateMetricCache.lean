import NativeCertificateRetraction

/-! Build one indexed numerical tree for an entire genuine certificate
forest. Every same-component quote has an original-graph physical leg
with exactly that cost. The numerical index is shared by all physical
components; its artificial root never supplies a fictitious path. -/

noncomputable section
set_option maxHeartbeats 2200000
set_option quotPrecheck false
namespace UndirectedSSSP.NativeCertificateMetricCache
open scoped NNReal
open NativeMergeHierarchy (Tree Link State Valid forest)
open NativeCertificateGraph (entries edges)
open NativeCertificateOrder (start Edges)
open NativeClockGaps (Anchors Leg)
open OriginalOutput (Graph)
variable {n : Nat} {I W V J : Type*} {G : Graph V ℝ≥0 J} {points : Anchors (Fin n) V}
variable (state : State n I W) (valid : Valid state) (fee : Link n I W→ℝ≥0)

include valid in
theorem joined (t : Tree n I W) (listed : t∈forest state) : t.Joined := by
  obtain ⟨r,read⟩ := (NativeMergeHierarchy.mem_forest state t).mp listed
  exact valid.joined r t read

def rooted := NativeCertificateGraph.rooted fee (forest state) (joined state valid) (NativeForestVolume.all_names state valid)

def query : Fin n→Fin n→ℝ≥0 :=
  let input := edges fee (entries (forest state))
  let root := rooted state valid fee
  let cached := NativeTreeMetricIndex.query input root.tree
  fun x y => cached x.castSucc y.castSucc

include valid in
theorem count : (entries (forest state)).length=n :=
  NativeCertificateGraph.count _ (NativeForestVolume.all_names state valid)

theorem all_ids (i : Fin (entries (forest state)).length) : i∈(rooted state valid fee).tree.ids :=
  NativeSpanningIds.every (rooted state valid fee).valid (rooted state valid fee).allSites
    (by rw [count state valid]) i

variable (legs : Edges state G points)
    (paid : ∀r t (read : state.trees.get r=some t) e (inside : e∈t.links),(legs r t read e inside).cost≤(fee e:ℝ))
    (root : Fin n) (t : Tree n I W) (read : state.trees.get root=some t)
local notation "base" => (start t).val
local notation "pts" => NativeCertificateRetraction.anchors state root base points
local notation "input" => edges fee (entries (forest state))

def lower {x y : Fin n} (path : Leg G pts x.castSucc y.castSucc)
    (left : x∈t.leaves) (right : y∈t.leaves) : Leg G points x y where
  horizontal := path.horizontal
  path := by
    have realized := path.path
    change NativeClockGaps.Route G
      (points.site (NativeCertificateRetraction.project state root base x.castSucc))
      (points.site (NativeCertificateRetraction.project state root base y.castSucc)) path.horizontal at realized
    rw [NativeCertificateRetraction.at_member state valid root t read x left,
      NativeCertificateRetraction.at_member state valid root t read y right] at realized
    exact realized
  vertical := path.vertical
  shift := by
    have allowed := path.shift
    change |points.offset (NativeCertificateRetraction.project state root base y.castSucc)-
      points.offset (NativeCertificateRetraction.project state root base x.castSucc)|≤(path.vertical:ℝ) at allowed
    rw [NativeCertificateRetraction.at_member state valid root t read x left,
      NativeCertificateRetraction.at_member state valid root t read y right] at allowed
    exact allowed

theorem lower_cost {x y : Fin n} (path : Leg G pts x.castSucc y.castSucc)
    (left : x∈t.leaves) (right : y∈t.leaves) :
    (lower state valid root t read path left right).cost=path.cost := rfl

include paid read in
theorem realized (x y : Fin n) (left : x∈t.leaves) (right : y∈t.leaves) :
    ∃path : Leg G points x y,path.cost=(query state valid fee x y:ℝ) := by
  let rows := NativeCertificateRetraction.rows state valid legs fee paid root t read
  have costs := NativeCertificateRetraction.row_cost state valid legs fee paid root t read
  let tree := rooted state valid fee
  have all (v : Fin (n+1)) : v∈tree.tree.sites := tree.allSites ▸ Finset.mem_univ _
  obtain ⟨path,priced⟩ := NativeMetricRealization.exists_quote input rows costs tree.valid x.castSucc y.castSucc (all _) (all _)
  exact ⟨lower state valid root t read path left right,priced⟩

def route (x y : Fin n) (left : x∈t.leaves) (right : y∈t.leaves) : Leg G points x y :=
  Classical.choose (realized state valid fee legs paid root t read x y left right)

theorem route_cost (x y : Fin n) (left : x∈t.leaves) (right : y∈t.leaves) :
    (route state valid fee legs paid root t read x y left right).cost=(query state valid fee x y:ℝ) :=
  Classical.choose_spec (realized state valid fee legs paid root t read x y left right)

end UndirectedSSSP.NativeCertificateMetricCache
