import NativeSubatomTinyParts

/-! The stored reversible skeleton has at most one row per ordered
endpoint pair. Each selected edge has a unique-crossing cut in the
lexicographic forest, including in a multigraph with arbitrary
parallel input prices. Restricting its rows to a tiny component with
d vertices therefore gives at most d² records to sort. -/
noncomputable section
namespace UndirectedSSSP.NativeSubatomTreeRows
open scoped NNReal
open OriginalSSSP (Edges)
open TruncatedPrim (Connected)
open NativeSubatomTinyParts (graph mask)
variable {n m : Nat}

theorem numbered (es : Edges n m) (i : Fin m) (kept : i∈NativeTwoPass.selected es) :
    (PermanentBands.tagged es).edge i∈PermanentBands.forest es := by
  rw [NativeTwoPass.same_handles] at kept
  obtain ⟨e,stored,id⟩ := List.mem_map.mp ((HandledSpanningForest.mem_iff es i).mp kept)
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp (Kruskal.forest_in_input _ stored)
  change k=i at id
  exact id ▸ stored

theorem unique (es : Edges n m) {i k : Fin m} (left : i∈NativeTwoPass.selected es) (right : k∈NativeTwoPass.selected es)
    (x : (es.get i).left=(es.get k).left) (y : (es.get i).right=(es.get k).right) : i=k := by
  obtain ⟨side,diff,only⟩ := ForestCuts.all _ (numbered es i left)
  have same := only _ (numbered es k right) (by
    change side (es.get k).left≠side (es.get k).right
    rw [←x,←y]
    exact diff)
  exact congrArg (fun e => (ofLex e.cost).2) same.symm

variable (es : Edges n m) (conn : Connected (OriginalLocal.tagged es)) (s : Fin n) (j : Nat)
set_option quotPrecheck false
local notation "kept" => NativeSubatomInternalForest.selected es conn s j
local notation "bare" => NativeSubatomInternalForest.graph es conn s j
local notation "G" => graph es conn s j
local notation "sel" => mask es conn s j
abbrev Ord := Fin (NativeSubatomInternalForest.selected es conn s j).length

def earlier (k : Ord es conn s j) : Fin (NativeTwoPass.selected bare).length :=
  ⟨k.val,by simpa only [NativeSubatomInternalForest.selected,List.length_map] using k.isLt⟩

def raw (k : Ord es conn s j) := (NativeTwoPass.selected bare).get (earlier es conn s j k)

theorem aliasRow (k : Ord es conn s j) : (G).get k=(bare).get (raw es conn s j k) := by
  rw [show (G).get k=_ from Vector.getElem_map _ k.isLt,NativeSubatomInternalForest.read]
  apply congrArg
  change ((NativeSubatomInternalForest.selected es conn s j).toArray)[k.val]=_
  rw [List.getElem_toArray]
  exact List.getElem_map (NativeSubatomInternalForest.originals es conn s j).get

theorem simple {i k : Ord es conn s j} (x : ((G).get i).left=((G).get k).left) (y : ((G).get i).right=((G).get k).right) : i=k := by
  rw [aliasRow,aliasRow] at x y
  have eq := unique bare (List.get_mem _ (earlier es conn s j i)) (List.get_mem _ (earlier es conn s j k)) x y
  have single : (NativeTwoPass.selected bare).Nodup := (List.nodup_finRange _).filter _
  exact Fin.ext (congrArg (fun t : Fin (NativeTwoPass.selected bare).length => t.val) (single.get_inj_iff.mp eq))

def lows :=
  let flag := sel
  let g := G
  let parts := (NativeBareComponents.partition G sel).2.owner
  BusinessIndex.bucketed (fun i => if flag.get i then some (parts.get (g.get i).left) else none) (List.finRange (kept).length)

theorem lowAt (c : NativeSubatomTinyParts.Tiny es conn s j) (k : Ord es conn s j) :
    k∈(lows es conn s j).get c ↔ (sel).get k=true ∧ NativeBareComponents.block G sel ((G).get k).left=c := by
  rw [lows,BusinessIndex.bucketed_at,List.mem_filter]
  simp only [List.mem_finRange,true_and,decide_eq_true_eq]
  cases (sel).get k <;> simp [NativeBareComponents.block]

theorem size (c : NativeSubatomTinyParts.Tiny es conn s j) : ((lows es conn s j).get c).length≤
    (((NativeSubatomTinyParts.points es conn s j).get c).length)^2 := by
  let part := (NativeSubatomTinyParts.points es conn s j).get c
  let ls := (lows es conn s j).get c
  let idx := NativeInducedParts.index G sel c
  let key (z : Fin ls.length) : Fin part.length × Fin part.length :=
    let e := (G).get (ls.get z)
    (idx e.left,idx e.right)
  have sides (a : Fin ls.length) := (lowAt es conn s j c (ls.get a)).mp (List.get_mem ls a)
  have vertices (a : Fin ls.length) : NativeBareComponents.block G sel ((G).get (ls.get a)).right=c := by
    have connected := (NativeBareComponents.connected G sel _ _).mpr (show Bottleneck.Path (NativeBareComponents.Step G sel)
      ((G).get (ls.get a)).left ((G).get (ls.get a)).right from .cons ⟨ls.get a,⟨_,rfl,rfl,.inl ⟨rfl,rfl⟩⟩,(sides a).1⟩ (.nil _))
    exact connected.symm.trans (sides a).2
  have uniq : ls.Nodup := by
    dsimp only [ls,lows]
    rw [BusinessIndex.bucketed_at]
    exact (List.nodup_finRange _).filter _
  have inject : Function.Injective key := by
    intro a b eq
    have l := congrArg (fun p : Fin part.length × Fin part.length => NativeInducedParts.site G sel c p.1) eq
    have r := congrArg (fun p : Fin part.length × Fin part.length => NativeInducedParts.site G sel c p.2) eq
    simp only [key,idx,NativeInducedParts.site_index G sel (sides a).2,NativeInducedParts.site_index G sel (sides b).2,
      NativeInducedParts.site_index G sel (vertices a),NativeInducedParts.site_index G sel (vertices b)] at l r
    exact uniq.get_inj_iff.mp (simple es conn s j l r)
  simpa only [Fintype.card_fin,Fintype.card_prod,pow_two] using Fintype.card_le_of_injective key inject

end UndirectedSSSP.NativeSubatomTreeRows
