import NativeSubatomMergeEdges

/-! The sparse event bank realizes the true cut classes. Admitted states
ascend their seeded arms, cross the sparse pivot tree, and descend at the
other state. Closed states use only the retained internal forest. -/
noncomputable section
namespace UndirectedSSSP.NativeSubatomMergeCuts
open scoped NNReal
open OriginalSSSP (Edges)
open TruncatedPrim (Connected)
open NativeLocalGatePass (Price)
open NativeWideBlocks (decode)
open NativeSubatomMergeEdges (Point real shadow inner gate arm corridor events)
open NativeSubatomCutOrder (states ground)
open NativeMergeHierarchy (Arc)
open NativeSubatomShadowLinks (gates corridors inherited seeds)
open NativeSubatomShadowRoutes (ascent)
open NativeLocalArmBounds (owner)
open NativeBareComponents (block connected)
open ReferenceShadows (CorridorLink GateLink TreeLink Demand)
open Bottleneck (Path)
variable {n m : Nat} (es : Edges n m) (conn : Connected (OriginalLocal.tagged es)) (s : Fin n) (j : Nat)
variable (allow : Price→Bool)
set_option quotPrecheck false
local notation "bank" => events es conn s j
local notation "step" => Arc bank (fun w => allow (w:Price)=true)
local notation "state" => states es conn s j allow
local notation "grp" => NativeSubatomCutOrder.name es conn s j allow
local notation "net" => NativeSubatomGateRows.edges es conn s j

private theorem seedArm {d : Demand n} (member : d∈seeds es conn s j)
    (down : ∀{u v},u≤v → allow v=true → allow u=true) (small : allow (d.price:Price)=true) :
    Path step (shadow d.anchor) (shadow (owner es conn s d.anchor)) := by
  have walk := ascent es conn s j (fun w => allow (w:Price)=true) (fun h => down (WithTop.coe_le_coe.mpr h)) member small
  have lift {x y} (p : Path (NativeSubatomShadowRoutes.Step es conn s j (fun w => allow (w:Price)=true)) x y) :
      Path step (shadow x) (shadow y) := by
    induction p with
    | nil => exact .nil _
    | cons edge _ ih =>
      obtain ⟨t,found,cheap,rfl,rfl⟩ := edge
      have named : arm t∈bank := by
        rw [NativeSubatomMergeEdges.sources]
        exact List.mem_append_right _ (List.mem_map.mpr ⟨t,found,rfl⟩)
      exact .cons ⟨arm t,named,cheap,.inl ⟨rfl,rfl⟩⟩ ih
  exact lift walk

variable (down : ∀{u v},u≤v → allow v=true → allow u=true) (finite : allow ⊤=false)
include down finite in
theorem outlet (x : Fin (4*n)) (active : (state x).opened=true) :
    Path step (real x) (shadow (owner es conn s (decode x).site)) := by
  have price := (NativeSubatomCutOrder.opened es conn s j allow down finite x).mp active
  cases val_ : (NativeSubatomGateThreshold.theta es conn s j).get x with
  | none => rw [val_] at price;exact False.elim (Bool.noConfusion (finite.symm.trans price))
  | some p =>
    let g : GateLink n (4*n) := ⟨x,(decode x).site,p⟩
    have has_ : g∈gates es conn s j := (ReferenceShadows.gate_link_iff _ _ g).mpr ⟨rfl,val_⟩
    have listed : gate g∈bank := by
      rw [NativeSubatomMergeEdges.sources]
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨g,has_,rfl⟩)))
    have seed : g.demand∈seeds es conn s j := List.mem_append_left _ (List.mem_map.mpr ⟨_,has_,rfl⟩)
    have small : allow (p:Price)=true := by rw [val_] at price;exact price
    exact .cons ⟨gate g,listed,small,.inl ⟨rfl,rfl⟩⟩ (seedArm es conn s j allow seed down small)

include down in
theorem crossing {x y : Fin n}
    (e : Arc (NativeLocalCorridorRows.rows es conn s) (fun w => allow (Real.toNNReal w:Price)=true) x y) :
    Path step (shadow x) (shadow y) := by
  obtain ⟨r,found,cheap,orient⟩ := e
  obtain ⟨i,kept,rfl⟩ := List.mem_map.mp found
  let c : CorridorLink n m := ⟨(es.get i).left,(es.get i).right,(i,false),(es.get i).weight⟩
  have h : c∈corridors es conn s := List.mem_map.mpr ⟨i,NativeSubatomShadowLinks.cuts es conn s ▸ kept,rfl⟩
  have listed : corridor c∈bank := by
    rw [NativeSubatomMergeEdges.sources]
    exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨_,h,rfl⟩))
  have price : allow (c.price:Price)=true := by simpa only [NativeLocalCorridorRows.link,Real.toNNReal_coe] using cheap
  let d (u : Fin n) : Demand n := ⟨u,c.price,4*n+c.dart.1.val⟩
  have seeded (u : Fin n) (side : u=c.tail ∨ u=c.head) : d u∈seeds es conn s j := by
    apply List.mem_append_right
    apply List.mem_flatMap.mpr
    refine ⟨c,h,?_⟩
    rcases side with rfl|rfl <;> simp [CorridorLink.demands,d]
  have left_ := seedArm es conn s j allow (seeded _ (.inl rfl)) down price
  have right_ := seedArm es conn s j allow (seeded _ (.inr rfl)) down price
  have across : Path step (shadow (owner es conn s c.tail)) (shadow (owner es conn s c.head)) :=
    (Kruskal.reverse_path (fun e => e.symm) left_).append (.cons ⟨corridor c,listed,price,.inl ⟨rfl,rfl⟩⟩ right_)
  rcases orient with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact across
  · exact Kruskal.reverse_path (fun e => e.symm) across

private theorem groundRoute {x y : Fin n} (equal_ : block es (ground es allow) x=block es (ground es allow) y) :
    Path (NativeLocalCorridorRows.Raw es (fun w => allow (Real.toNNReal w:Price)=true)) x y := by
  apply ((connected ..).mp equal_).mono
  rintro u v ⟨i,inc,small⟩
  refine ⟨i,inc,?_⟩
  rw [show (ground es allow).get i=allow ((es.get i).weight:Price) from Vector.getElem_map _ i.isLt] at small
  simpa only [Real.toNNReal_coe] using small

include down finite in
theorem exact (x y : Fin (4*n)) : Path step (real x) (real y) ↔ grp x=grp y := by
  constructor
  · intro p
    simpa only [NativeSubatomMergeEdges.name,real,Fin.addCases_left] using NativeSubatomMergeEdges.path es conn s j allow down finite p
  · intro equal_
    change (if (state x).opened then Sum.inl (block es (ground es allow) (decode x).site) else Sum.inr (block net _ x))=
      (if (state y).opened then Sum.inl (block es (ground es allow) (decode y).site) else Sum.inr (block net _ y)) at equal_
    cases hx : (state x).opened <;> cases hy : (state y).opened <;> simp only [hx,hy,Bool.false_eq_true,↓reduceIte,Sum.inl.injEq,Sum.inr.injEq,reduceCtorEq] at equal_
    · have walk := (NativeSubatomInternalForest.cut es conn s j allow down x y).mpr equal_
      have lift {u v} (p : Path (NativeSubatomInternalForest.Kept es conn s j allow) u v) : Path step (real u) (real v) := by
        induction p with
        | nil => exact .nil _
        | cons e _ ih =>
          obtain ⟨i,kept,⟨r,read,_,oriented⟩,cheap⟩ := e
          obtain rfl := Option.some.inj read
          have found : inner es conn s j i∈bank := by
            rw [NativeSubatomMergeEdges.sources]
            exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨i,kept,rfl⟩)))
          refine .cons ⟨_,found,cheap,?_⟩ ih
          rcases oriented with ⟨l,h⟩|⟨l,h⟩
          · exact .inl ⟨congrArg real l.symm,congrArg real h.symm⟩
          · exact .inr ⟨congrArg real h.symm,congrArg real l.symm⟩
      exact lift walk
    · have ox := outlet es conn s j allow down finite x hx
      have oy := outlet es conn s j allow down finite y hy
      let p := owner es conn s (decode x).site
      let q := owner es conn s (decode y).site
      have hx' := NativeSubatomMergeEdges.path es conn s j allow down finite ox
      have hy' := NativeSubatomMergeEdges.path es conn s j allow down finite oy
      simp only [NativeSubatomMergeEdges.name,real,shadow,Fin.addCases_left,Fin.addCases_right] at hx' hy'
      change grp x=Sum.inl (block es (ground es allow) p) at hx'
      change grp y=Sum.inl (block es (ground es allow) q) at hy'
      have eq : block es (ground es allow) p=block es (ground es allow) q := by
        exact Sum.inl.inj (hx'.symm.trans ((by simpa only [NativeSubatomCutOrder.name,hx,hy,↓reduceIte,Sum.inl.injEq] using equal_ : grp x=grp y).trans hy'))
      have route := (NativeLocalCorridorRows.threshold es conn s (fun w => allow (Real.toNNReal w:Price)=true)
        (fun h => down (WithTop.coe_le_coe.mpr (Real.toNNReal_mono h))) p q
        (NativeLocalArmBounds.marked_owner ..) (NativeLocalArmBounds.marked_owner ..)).mpr (groundRoute es allow eq)
      have lift {u v} (p_ : Path (Arc (NativeLocalCorridorRows.rows es conn s) (fun w => allow (Real.toNNReal w:Price)=true)) u v) :
          Path step (shadow u) (shadow v) := by
        induction p_ with
        | nil => exact .nil _
        | cons edge _ ih => exact (crossing es conn s j allow down edge).append ih
      exact ox.append ((lift route).append (Kruskal.reverse_path (fun e => e.symm) oy))

end UndirectedSSSP.NativeSubatomMergeCuts
