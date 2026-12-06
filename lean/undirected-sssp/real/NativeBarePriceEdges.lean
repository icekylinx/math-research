import NativeBareVolume

/-! The cached fine-bare radii are the exact minimax values from the
source. A raw edge that changes radius pays the larger endpoint radius.
Every strictly cheaper replacement lies in one actual root-deleted
branch, even for an input row joining two different root branches. -/
noncomputable section
namespace UndirectedSSSP.NativeBarePriceEdges

open scoped NNReal
open OriginalSSSP (Edges)
open ReferenceFineMetrics (Entry Trail)
open LocalArms (Uses)
open Bottleneck (Path)
open NativeFundamentalPrices (Cut)
variable {n m : Nat}

def Link (E : Edges n m) (b : ℝ≥0) (x y : Fin n) := ∃i,Uses E x i y ∧ (E.get i).weight≤b

private theorem cut_lower {E : Edges n m} {ids : List (Fin m)} {i x y b} (c : Cut E ids i)
    (p : Path (Link E b) x y) (different : c.side x≠c.side y) : (E.get i).weight≤b := by
  induction p with
  | nil => contradiction
  | @cons a v y edge tail ih =>
    obtain ⟨j,⟨r,read,_,inc⟩,low⟩ := edge
    obtain rfl := Option.some.inj read
    by_cases constant : c.side a=c.side v
    · exact ih (fun eq => different (constant.trans eq))
    · apply (c.lower j ?_).trans low
      rcases inc with ⟨l,r⟩|⟨l,r⟩ <;> rw [l,r] <;> first | exact constant | exact Ne.symm constant

private theorem route {E : Edges n m} {ids mark r vs ds} (t : Trail E ids mark r vs ds) :
    Path (Link E r.radius) r.item.host r.item.record.site := by
  induction t with
  | root => exact .nil _
  | @step old _ _ x i _ edge _ _ ih =>
    exact (ih.mono (fun ⟨j,inc,bound⟩ => ⟨j,inc,bound.trans (le_max_left _ _)⟩)).append
      (.cons ⟨i,edge,le_max_right _ _⟩ (.nil _))

private theorem least {E : Edges n m} {ids mark r vs ds b} (t : Trail E ids mark r vs ds) (nd : vs.Nodup)
    (cuts : ∀ i∈ids,Nonempty (Cut E ids i)) (p : Path (Link E b) r.item.host r.item.record.site) : r.radius≤b := by
  apply t.radius_le
  intro i mem
  obtain ⟨c⟩ := cuts i (t.all_edges mem).1
  exact cut_lower c p (NativeFundamentalPrices.cut_used t nd c mem)

variable {k : Nat} {s : Fin n} {es : OriginalMarks.Original n m}
    {p : OriginalMarks.Prepared es s k} {g : HardeningPipeline.Geometry es p}
    {included : ∀ v,OriginalMarks.selected p v=true → g.stage.hard.get v=true}
variable (out : ReferencePivots.Result g included) (eta : ℝ≥0) (positive : ∀ i,0<(es i).cost) (limit : Nat) (nonzero : 0<limit)
set_option quotPrecheck false
local notation "F" => ReferenceFineScales.fine out eta positive limit nonzero
local notation "Q" => (ReferenceFinePhysical.index out eta positive limit nonzero).size
local notation "src" => (F).host 0
local notation "bare" => (F).bare
local notation "mask" => ExecutableFrontend.sourceMask bare src
local notation "marks" => NativeBareMetrics.seeds out eta positive limit nonzero
local notation "kept" => NativeBareCorridors.handles out eta positive limit nonzero

def data := (NativeBareMetrics.table out eta positive limit nonzero).map
    (fun r => r.getD (ReferenceFineMetrics.seed ⟨⟨src,none,0⟩,src⟩))
local notation "datum" => data out eta positive limit nonzero

theorem read (x : Fin Q) : (NativeBareMetrics.table out eta positive limit nonzero).get x=some ((datum).get x) := by
  obtain ⟨r,h⟩ := NativeBareMetrics.complete out eta positive limit nonzero x
  have get : (datum).get x=((NativeBareMetrics.table out eta positive limit nonzero).get x).getD _ := Vector.getElem_map _ x.isLt
  rw [get,h]; rfl

def radius (x : Fin Q) := ((datum).get x).radius
def length (x : Fin Q) := ((datum).get x).length
local notation "rad" => radius out eta positive limit nonzero
local notation "len" => length out eta positive limit nonzero

private theorem traced (x : Fin Q) : ((datum).get x).item.record.site=x ∧
    ∃vs ds,Trail bare kept marks ((datum).get x) vs ds ∧ vs.Nodup := by
  have found := read out eta positive limit nonzero x
  rw [NativeBareMetrics.table_eq] at found
  exact (ReferenceFineMetrics.table_read found).2

theorem span (x : Fin Q) : rad x≤len x ∧ len x≤(ReferencePivots.cap n:ℝ≥0)*rad x := by
  obtain ⟨_,_,_,w,_⟩ := traced out eta positive limit nonzero x
  have lo {r vs ds} (t : Trail bare kept marks r vs ds) : r.radius≤r.length := by
    induction t with
    | root => rfl
    | step _ _ _ _ ih =>
      exact max_le (ih.trans (le_add_of_nonneg_right zero_le)) (le_add_of_nonneg_left zero_le)
  have dep : (((datum).get x).item.record.depth:ℝ≥0)≤(ReferencePivots.cap n:ℝ≥0) := by
    exact_mod_cast (NativeBareVolume.depth out eta positive limit nonzero (read out eta positive limit nonzero x)).le
  exact ⟨lo w,w.length_le.trans (mul_le_mul_of_nonneg_right dep zero_le)⟩

private theorem at_seed (x : Fin Q) (seed : marks x=true) : rad x=0 := by
  obtain ⟨hit,_,_,w,_⟩ := traced out eta positive limit nonzero x
  have none {r vs ds} (t : Trail bare kept marks r vs ds) (h : marks r.item.record.site=true) : r.radius=0 := by
    cases t with
    | root => rfl
    | step _ _ _ away => exact False.elim (Bool.noConfusion (away.symm.trans h))
  apply none w
  rw [hit]
  exact seed

theorem zero : rad src=0 := at_seed out eta positive limit nonzero _ (by simp [NativeBareMetrics.seeds])

private theorem rooted {x : Fin Q} (live : (mask).active x) : ((datum).get x).item.host=src := by
  obtain ⟨atX,_,_,w,_⟩ := traced out eta positive limit nonzero x
  have back := ZeroContraction.reverse_walk w.walk
  rw [atX] at back
  have seen := (mask).forward live back
  simpa only [NativeBareMetrics.seeds,show (mask).bits.get _=true from seen,Bool.not_true,Bool.or_false,decide_eq_true_eq] using w.marked

theorem minimax {x : Fin Q} {b : ℝ≥0} : Path (Link bare b) src x ↔ (mask).active x ∧ rad x≤b := by
  obtain ⟨atX,vs,ds,w,nd⟩ := traced out eta positive limit nonzero x
  constructor
  · intro path
    have follow {u v} (p : Path (Link bare b) u v) (starts : (mask).active u) : (mask).active v := by
      induction p with
      | nil => exact starts
      | cons edge _ ih => exact ih ((mask).edge_forward starts edge.choose_spec.1)
    have live := follow path (mask).source_active
    have atS := rooted out eta positive limit nonzero live
    exact ⟨live,least w nd (NativeBareMetrics.cuts out eta positive limit nonzero) (atS.symm ▸ atX.symm ▸ path)⟩
  · rintro ⟨live,cost⟩
    have before := route w
    rw [rooted out eta positive limit nonzero live,atX] at before
    exact before.mono (fun ⟨i,inc,cheap⟩ => ⟨i,inc,cheap.trans cost⟩)

theorem across {x y : Fin Q} {i} (edge : Uses bare x i y) : rad y≤max (rad x) ((bare).get i).weight := by
  by_cases live : (mask).active x
  · have p := (minimax out eta positive limit nonzero).mpr ⟨live,le_rfl (a:=rad x)⟩
    apply ((minimax out eta positive limit nonzero).mp ?_).2
    exact (p.mono (fun ⟨j,u,w⟩ => ⟨j,u,w.trans (le_max_left _ _)⟩)).append (.cons ⟨i,edge,le_max_right _ _⟩ (.nil _))
  · have dead : (mask).bits.get y=false := Bool.eq_false_iff.mpr (fun reached => live ((mask).edge_forward reached edge.reverse))
    rw [at_seed out eta positive limit nonzero y (by simp [NativeBareMetrics.seeds,dead])]
    exact zero_le

theorem change {x y : Fin Q} {i} (edge : Uses bare x i y) (different : rad x≠rad y) :
    max (rad x) (rad y)≤((bare).get i).weight := by
  rcases lt_or_gt_of_ne different with rise|fall
  · rw [max_eq_right rise.le]
    exact (le_max_iff.mp (across out eta positive limit nonzero edge)).resolve_left (not_le_of_gt rise)
  · rw [max_eq_left fall.le]
    exact (le_max_iff.mp (across out eta positive limit nonzero edge.reverse)).resolve_left (not_le_of_gt fall)

theorem cheaper {x y : Fin Q} {i} (edge : Uses bare x i y) (low : ((bare).get i).weight<rad x) :
    rad x=rad y ∧ Path (NativeBareBranches.Edge out eta positive limit nonzero) x y := by
  let threshold := rad x
  have cheapEdge : Path (fun a b => ∃j,Uses bare a j b ∧ ((bare).get j).weight<threshold) x y := .cons ⟨i,edge,low⟩ (.nil _)
  have tree := (NativeBareCorridors.threshold out eta positive limit nonzero (·<threshold) (fun l h => lt_of_le_of_lt l h) x y).mpr cheapEdge
  have traversed {a b : Fin Q} (p : Path (NativeBareCorridors.Step out eta positive limit nonzero (·<threshold)) a b)
      (same : rad a=threshold) : rad b=threshold ∧ Path (NativeBareBranches.Edge out eta positive limit nonzero) a b := by
    induction p with
    | nil => exact ⟨same,.nil _⟩
    | @cons u v z first _ ih =>
      obtain ⟨j,mem,inc,lt⟩ := first
      have eq : rad u=rad v := by
        by_contra h
        exact (not_lt_of_ge ((le_max_left (rad u) (rad v)).trans (change out eta positive limit nonzero inc h))) (same ▸ lt)
      have away (t : Fin Q) (equ : rad t=threshold) : t≠src := by
        intro bad
        rw [bad,zero] at equ
        exact (not_lt_of_ge (zero_le : (0:ℝ≥0)≤((bare).get j).weight)) (equ ▸ lt)
      have nv := eq.symm.trans same
      obtain ⟨endAt,trail⟩ := ih nv
      exact ⟨endAt,.cons ⟨away u same,away v nv,j,mem,inc⟩ trail⟩
  have result := traversed tree rfl
  exact ⟨result.1.symm,result.2⟩

end UndirectedSSSP.NativeBarePriceEdges
