import NativeSubatomMeshCut
import NativeSubatomShadowLinks

/-! Invert the compact corridor catalog by one integer bucket scatter.
Both endpoints of each real cut use its original edge ID as the
shadow donor. Gates use the true state ID. Thus an inherited edge
needs no further price search. -/
noncomputable section
namespace UndirectedSSSP.NativeSubatomDonorSlots
open scoped NNReal
open OriginalSSSP (Edges)
open TruncatedPrim (Connected)
open NativeSubatomCorridorNames (rows Slot)
open NativeSubatomBandQueries (queries anchors)
open NativeSubatomBandGrid (grid)
open NativeSubatomMeshCut (locate)
open NativeLocalGatePass (Price)
open ReferenceGateWindows (GlobalPred)
variable {n m : Nat} (es : Edges n m) (conn : Connected (OriginalLocal.tagged es)) (s : Fin n) (j : Nat)
set_option quotPrecheck false
local notation "fees" => NativeSubatomGateThreshold.theta es conn s j
local notation "names" => NativeSubatomWindowOrigins.feeNames es conn s j
local notation "g" => grid es conn s j

def ordinals :=
  let source := (rows es conn s).toArray.toVector
  (BusinessIndex.bucketed (fun i => some (source.get i).id) (List.finRange (rows es conn s).length)).map List.head?

theorem address (i : Fin m) (cut : i∈NativeSubatomShadowLinks.cutIds es conn s) :
    ∃c,(ordinals es conn s).get i=some c ∧ (anchors es conn s).get c=(es.get i).weight := by
  rw [NativeSubatomShadowLinks.cuts] at cut
  have actual := (NativeSubatomCorridorNames.perm es conn s).mem_iff.mpr
    (List.mem_map.mpr ⟨i,cut,rfl⟩ : NativeLocalCorridorRows.link es conn s i∈NativeLocalCorridorRows.rows es conn s)
  obtain ⟨j,eq⟩ := List.mem_iff_get.mp actual
  let src := (rows es conn s).toArray.toVector
  let xs := (BusinessIndex.bucketed (fun k => some (src.get k).id) (List.finRange (rows es conn s).length)).get i
  have atId (k : Slot es conn s) : k∈xs ↔ (src.get k).id=i := by
    dsimp only [xs];rw [BusinessIndex.bucketed_at,List.mem_filter]
    simp only [List.mem_finRange,true_and,decide_eq_true_eq,Option.some.injEq]
  have same : (src.get j).id=i := congrArg (fun a => a.id) eq
  have hit := (atId j).mpr same
  have rd : (ordinals es conn s).get i=xs.head? := Vector.getElem_map _ i.isLt
  cases e : xs with
  | nil => rw [e] at hit;contradiction
  | cons a as =>
    have name := (atId a).mp (e ▸ List.mem_cons_self)
    exact ⟨a,rd.trans (by rw [e];rfl),(show (anchors es conn s).get a=_ from Vector.getElem_map _ a.isLt).trans
      (congrArg (fun z => (es.get z).weight) name)⟩

structure Bucket where
  key : Nat
  work : Nat

def stamp {k : Nat} (windows : ReferenceGateWindows.Windows k) (name : Option (Fin k)) (p : ℝ≥0) : Option Bucket :=
  if p=0 then some ⟨0,1⟩ else do
    let c ← name
    let r ← locate windows c p
    return ⟨r.index+1,r.comparisons+1⟩

def Fits (h : Bucket) (p : ℝ≥0) : Prop :=
  (p=0 ∧ h.key=0) ∨ (∃i,h.key=i+1 ∧ GlobalPred g i p ∧ p<2*(g).value i)

theorem registered (c : Slot es conn s) (p : ℝ≥0) (pos : 0<p)
    (inQ : (⟨c,p,p⟩ : NativeGateRangeAssembly.Query _)∈queries es conn s j) :
    ∃ b,stamp g (some c) p=some b ∧ Fits es conn s j b p ∧
      ∃d≤2*NativeSubatomBandGrid.height es conn s j+1,b.work≤DyadicTable.bits d+3 := by
  obtain ⟨band,r,_,at_,pred,half,width,work⟩ := NativeSubatomBandGrid.locate es conn s j _ inQ p le_rfl le_rfl
  change locate g c p=some r at at_
  refine ⟨⟨r.index+1,r.comparisons+1⟩,?_,.inr ⟨r.index,rfl,pred,half⟩,_,width,?_⟩
  · simp [stamp,pos.ne',at_]
  · change r.comparisons+1≤_
    omega

def gateTable :=
  let prices := fees
  let tags := names
  let grid_ := g
  Vector.ofFn (fun x : Fin (4*n) => (prices.get x).bind fun p => stamp grid_ (tags.get x) p)

def corridorTable :=
  let tags := ordinals es conn s
  let grid_ := g
  let raw := es
  Vector.ofFn (fun i : Fin m => (tags.get i).bind (fun c => stamp grid_ (some c) (raw.get i).weight))

def Registered (read : Option Bucket) (p : ℝ≥0) : Prop :=
  ∃b,read=some b ∧ Fits es conn s j b p ∧
      ∃d≤2*NativeSubatomBandGrid.height es conn s j+1,b.work≤DyadicTable.bits d+3

theorem zero (name : Option (Slot es conn s)) : Registered es conn s j (stamp g name 0) 0 :=
  ⟨⟨0,1⟩,by simp [stamp],.inl ⟨rfl,rfl⟩,0,Nat.zero_le _,by decide⟩

theorem gate (x : Fin (4*n)) (p : ℝ≥0) (at_ : (fees).get x=(p:Price)) :
    Registered es conn s j ((gateTable es conn s j).get x) p := by
  rw [gateTable,show (Vector.ofFn _).get x=_ from Vector.getElem_ofFn x.isLt,at_]
  change Registered es conn s j (stamp g ((names).get x) p) p
  by_cases z : p=0
  · subst p;exact zero es conn s j _
  · obtain ⟨c,found,_,_⟩ := NativeSubatomWindowOrigins.complete es conn s j x at_
    rw [found]
    apply registered es conn s j c p (pos_iff_ne_zero.mpr z)
    apply List.mem_append_left
    apply List.mem_append_left
    apply List.mem_filterMap.mpr
    refine ⟨x,List.mem_finRange _,?_⟩
    rw [at_,found]
    exact ite_eq_right z

theorem corridor (i : Fin m) (cut : i∈NativeSubatomShadowLinks.cutIds es conn s) :
    Registered es conn s j ((corridorTable es conn s j).get i) (es.get i).weight := by
  obtain ⟨c,at_,eq⟩ := address es conn s i cut
  rw [corridorTable,show (Vector.ofFn _).get i=_ from Vector.getElem_ofFn i.isLt,at_]
  change Registered es conn s j (stamp g (some c) _) _
  by_cases z : (es.get i).weight=0
  · rw [z];exact zero es conn s j _
  · apply registered es conn s j c _ (pos_iff_ne_zero.mpr z)
    apply List.mem_append_right
    apply List.mem_filterMap.mpr
    refine ⟨c,List.mem_finRange _,?_⟩
    change NativeSubatomBandQueries.singleton c ((anchors es conn s).get c)=_
    rw [eq]
    exact ite_eq_right z

end UndirectedSSSP.NativeSubatomDonorSlots
