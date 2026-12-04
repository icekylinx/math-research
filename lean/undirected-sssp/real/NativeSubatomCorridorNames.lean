import NativeSortedBottleneck
import NativeSubatomGateGeometry

/-! Read the attaining sparse corridor name of a genuine macro edge by
one integer LCA lookup. The sorted scaled prices are the same products
used by the local classifier. The reported ordinal names an original
cut, with σ ≤ w ≤ n³σ at that macro. -/
noncomputable section
namespace UndirectedSSSP.NativeSubatomCorridorNames
open scoped NNReal
open OriginalSSSP (Edges)
open LocalArms (Uses)
open TruncatedPrim (Connected)
open NativeMergeHierarchy (Link Arc)
open NativeLocalArmBounds (owner forest)
open Bottleneck (Path)
variable {n m : Nat} (es : Edges n m) (conn : Connected (OriginalLocal.tagged es)) (s : Fin n)
set_option quotPrecheck false
abbrev Row (n m : Nat) := Link n (Fin m) ℝ

def sorted :=
  let recs := NativeLocalFastOwners.records es conn s
  (NativeLocalFastStage.ordered (NativeLocalFastStage.crossings es (NativeLocalEntrance.keep es conn) (fun x => (recs.get x).item.host))).1

theorem sorted_source : sorted es conn s=(NativeLocalMacroIndex.order es conn s).1 := by
  dsimp only [sorted]
  rw [NativeLocalFastStage.rows_eq]
  rfl

def original (e : Row n m) : Row n m := {e with height := (es.get e.id).weight}
def rows := (sorted es conn s).map (original es)

theorem perm : (rows es conn s).Perm (NativeLocalCorridorRows.rows es conn s) := by
  rw [rows,sorted_source]
  apply ((NativeLocalMacroIndex.perm es conn s).map (original es)).trans
  rw [NativeLocalMacroIndex.input_exact,NativeLocalCorridorRows.rows,List.map_map,List.map_map]
  exact List.Perm.refl _

theorem prices (r : Row n m) (used : r∈sorted es conn s) : r.height=(es.get r.id).weight*(n:ℝ)^3 := by
  rw [sorted_source] at used
  have before := (NativeLocalMacroIndex.perm es conn s).mem_iff.mp used
  rw [NativeLocalMacroIndex.input_exact] at before
  obtain ⟨e,mem,rfl⟩ := List.mem_map.mp before
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp mem
  exact NativeLocalMacroIndex.scale_eq n _

theorem ordered : (rows es conn s).Pairwise (fun a b => a.height≤b.height) := by
  have old := NativeLocalMacroIndex.ordered es conn s
  rw [←sorted_source] at old
  rw [rows,List.pairwise_map]
  apply old.imp_of_mem
  intro x y hx hy le
  rw [prices es conn s x hx,prices es conn s y hy] at le
  have pos : (0:ℝ)<n := by exact_mod_cast Nat.zero_lt_of_lt s.isLt
  exact (mul_le_mul_iff_left₀ (pow_pos pos 3)).mp le

abbrev Slot := Fin (rows es conn s).length
def names : Fin m→Option (Slot es conn s) :=
  let cache := NativeSortedBottleneck.quote (rows es conn s)
  let recs := NativeLocalFastOwners.records es conn s
  fun i => let r := es.get i
    cache (recs.get r.left).item.host (recs.get r.right).item.host

theorem lookup (i : Fin m) : names es conn s i=NativeSortedBottleneck.quote (rows es conn s)
    (owner es conn s (es.get i).left) (owner es conn s (es.get i).right) := by
  simp only [names,NativeLocalFastOwners.owner]

theorem cut (i : Fin m) (different : NativeLocalCorridorRows.cross es conn s i)
    (allow : ℝ→Prop) (down : ∀{a b},a≤b → allow b → allow a) :
    Path (NativeLocalCorridorRows.Raw es allow) (owner es conn s (es.get i).left) (owner es conn s (es.get i).right) ↔
      ∃k,names es conn s i=some k ∧ allow ((rows es conn s).get k).height := by
  let x := owner es conn s (es.get i).left
  let y := owner es conn s (es.get i).right
  rw [lookup,←NativeSortedBottleneck.exact _ (ordered es conn s) allow down x y different,
    ←NativeLocalCorridorRows.threshold es conn s allow down x y (NativeLocalArmBounds.marked_owner ..) (NativeLocalArmBounds.marked_owner ..)]
  have paired (a b) : Arc (NativeLocalCorridorRows.rows es conn s) allow a b ↔ Arc (rows es conn s) allow a b := by
    constructor <;> rintro ⟨e,mem,cost,ends⟩
    · exact ⟨_,(perm es conn s).mem_iff.mpr mem,cost,ends⟩
    · exact ⟨_,(perm es conn s).mem_iff.mp mem,cost,ends⟩
  exact ⟨Path.mono (fun e => (paired _ _).mp e),Path.mono (fun e => (paired _ _).mpr e)⟩

theorem named (i : Fin m) (tag : (NativeLocalFastStage.physical es conn s).macros.get i=true) :
    ∃k,names es conn s i=some k ∧ ((rows es conn s).get k).height≤(es.get i).weight ∧
      ((es.get i).weight:ℝ)≤(n:ℝ)^3*((rows es conn s).get k).height := by
  let rx := (es.get i).left
  let ry := (es.get i).right
  let w : ℝ := (es.get i).weight
  have inc : Uses es rx i ry := ⟨_,rfl,rfl,.inl ⟨rfl,rfl⟩⟩
  have diff : NativeLocalCorridorRows.cross es conn s i := NativeSubatomGateGeometry.separates es conn s 0 inc tag
  have covers : OwnerForest.Covers es (NativeLocalEntrance.keep es conn).get := by
    rw [NativeLocalEntrance.keep_exact];exact OriginalLocal.covered es
  have paid := OwnerForest.different_pays covers (NativeLocalPivots.bits es conn s).get inc diff
  have reach (x : Fin n) (ok : (LocalArms.data es (forest es conn s) x).radius≤w) :
      Path (NativeLocalCorridorRows.Raw es (·≤w)) x (owner es conn s x) := by
    apply (LocalAdmission.arm_below (LocalArms.computed (forest es conn s) x)).mono
    rintro u v ⟨t,⟨a,edge,eq⟩,bound⟩
    exact ⟨a,edge,eq.le.trans (bound.trans ok)⟩
  have flip {x y} (e : NativeLocalCorridorRows.Raw es (·≤w) x y) : NativeLocalCorridorRows.Raw es (·≤w) y x := by
    obtain ⟨a,e,c⟩ := e;exact ⟨a,e.reverse,c⟩
  have path := (Kruskal.reverse_path (fun e => flip e) (reach rx ((le_max_left ..).trans paid))).append
    (.cons ⟨i,inc,le_refl _⟩ (reach ry ((le_max_right ..).trans paid)))
  obtain ⟨k,hit,weak⟩ := (cut es conn s i diff (·≤w) (fun a b => a.trans b)).mp path
  refine ⟨k,hit,weak,?_⟩
  by_contra! low
  have npos : (0:ℝ)<n := by exact_mod_cast Nat.zero_lt_of_lt s.isLt
  have strict : ((rows es conn s).get k).height<w/(n:ℝ)^3 := (lt_div_iff₀ (pow_pos npos 3)).mpr (by rwa [mul_comm])
  have run := (cut es conn s i diff (·<w/(n:ℝ)^3) (fun a b => a.trans_lt b)).mpr ⟨k,hit,strict⟩
  have clear_ := (LocalAdmission.macro_exact (forest es conn s) inc).mpr (run.mono (by
    rintro x y ⟨d,real,h⟩;exact ⟨_,⟨d,real,rfl⟩,h⟩))
  have same := congrFun (NativeLocalFastStage.mask es conn s) i
  rw [same,clear_] at tag
  contradiction

theorem count : (rows es conn s).length≤1+2*(n/NativeLocalPivots.limit n) := by
  rw [(perm es conn s).length_eq,NativeLocalCorridorRows.rows,List.length_map]
  exact NativeLocalCorridorRows.local_size ..

end UndirectedSSSP.NativeSubatomCorridorNames
