import NativeBranchAtomPrograms
import NativeBranchReserves

/-! Form the numbered inner graph used under a fixed exterior width.
Only strictly light rows enter the ordinary compiler. Connectivity
is witnessed by the atom's flagged rows, and the omitted rows can
never enter the sender's exterior cell. -/
noncomputable section
namespace UndirectedSSSP.NativeBranchLightGraph
open scoped NNReal
open OriginalSSSP (Edges)
open TruncatedPrim (Connected)
open NativeSmallBranchInput (Input)
open NativeBranchDispatch (Atom atom flags)
open LocalArms (Uses)
open Bottleneck (Path)
variable {n m h : Nat} (P : Input n m h)
set_option quotPrecheck false
local notation "G" => NativeBranchCalendarGeometry.ofInput P
local notation "win" => (NativeBranchWindows.windows G).get
local notation "V" => NativeBranchAtomPrograms.vertices P
local notation "E" => NativeBranchAtomPrograms.edges P
local notation "graph" => NativeBranchAtomPrograms.graphs P
local notation "site" => NativeBranchAtomPrograms.site P
local notation "idx" => NativeBranchAtomPrograms.index P
local notation "unit" => NativeBranchReserves.unit P
local notation "row" => NativeInducedParts.row P.edges (flags P)

theorem width {x y : Fin n} (same : atom P x=atom P y) : (win x).low=(win y).low := by
  have path := (NativeBareComponents.connected P.edges (flags P) x y).mp same
  clear same
  induction path with
  | nil => rfl
  | @cons u v z first _ ih =>
    obtain ⟨i,edge,yes⟩ := first
    have small := ((NativeBranchDispatch.internal P edge).mp yes).trans_le
      (max_le_max (NativeBranchWindows.low_le G u) (NativeBranchWindows.low_le G v))
    have eq : NativeBranchCalendarGeometry.radius G u=NativeBranchCalendarGeometry.radius G v := by
      by_contra no
      exact small.not_ge (((G).change edge no).trans (le_mul_of_one_le_left' (by norm_num)))
    have connected := (NativeBareComponents.connected P.edges (flags P) u v).mpr (.cons ⟨i,edge,yes⟩ (.nil _))
    exact ((NativeBranchWindows.equal_units G (NativeBranchDispatch.region P connected).1 eq).1).trans ih

theorem flag (a : Atom P) (i : Fin (E a)) : (flags P).get (row a i)=true ↔ ((graph a).get i).weight<2*unit a := by
  let e := P.edges.get (row a i)
  let rep := NativeBranchDispatch.representative P a
  have root : atom P rep=a := (NativeRadialSCC.valid _).root a
  have owners := NativeInducedParts.row_known P.edges (flags P) a i
  have l := width P (owners.1.trans root.symm)
  have r := width P (owners.2.trans root.symm)
  have inc : Uses P.edges e.left (row a i) e.right := ⟨e,rfl,rfl,.inl ⟨rfl,rfl⟩⟩
  rw [NativeBranchDispatch.internal P inc,NativeInducedParts.get]
  change 16*e.weight<max (win e.left).low (win e.right).low ↔ e.weight<2*((win rep).low/32)
  rw [l,r,max_self,show 2*((win rep).low/32)=(win rep).low/16 by ring,lt_div_iff₀ (by norm_num)]
  rw [mul_comm]

def ids (a : Atom P) :=
  let yes := flags P
  (List.finRange (E a)).filter (fun i => yes.get (row a i))

def input (a : Atom P) : Edges (V a) (ids P a).length :=
  let old := graph a
  let kept := (ids P a).toArray.toVector
  kept.map old.get

theorem get (a : Atom P) (i : Fin (ids P a).length) : (input P a).get i=((graph a).get ((ids P a).get i)) := Vector.getElem_map _ _

theorem light (a : Atom P) (i : Fin (ids P a).length) : ((input P a).get i).weight<2*unit a := by
  rw [get]
  exact (flag P a _).mp (List.mem_filter.mp (List.get_mem (ids P a) i)).2

theorem defer (a : Atom P) (i : Fin (E a)) (missing : i∉ids P a) : 2*unit a≤((graph a).get i).weight :=
  le_of_not_gt (fun small => missing (List.mem_filter.mpr ⟨List.mem_finRange _,(flag P a i).mpr small⟩))

theorem connected (a : Atom P) : Connected (OriginalLocal.tagged (input P a)) := by
  have lift {x y : Fin n} (walk : Path (NativeBareComponents.Step P.edges (flags P)) x y) (atX : atom P x=a) :
      Path (fun u v => ∃i,Uses (input P a) u i v) (idx a x) (idx a y) := by
    induction walk with
    | nil => exact .nil _
    | @cons x v z edge _ ih =>
      obtain ⟨i,uses,yes⟩ := edge
      have atV := ((NativeBareComponents.connected P.edges (flags P) x v).mpr (.cons ⟨i,uses,yes⟩ (.nil _))).symm.trans atX
      have belongs := NativeInducedParts.endpoints P.edges (flags P) uses atX atV
      let j := NativeInducedParts.ordinal P.edges (flags P) a i belongs
      have eq : row a j=i := NativeInducedParts.row_ordinal P.edges (flags P) a i belongs
      have listed : j∈ids P a := List.mem_filter.mpr ⟨List.mem_finRange j,eq.symm ▸ yes⟩
      obtain ⟨q,atQ⟩ := List.mem_iff_get.mp listed
      obtain ⟨r,read,u,f⟩ := NativeInducedParts.down P.edges (flags P) (a:=a) (j:=j) (eq ▸ uses)
      refine .cons ⟨q,r,?_,?_,f⟩ (ih atV)
      · change some ((input P a).get q)=some r
        rw [get,atQ];exact read
      · rw [get,atQ];exact u
  intro cut occupied proper
  obtain ⟨x,yes⟩ := occupied
  have away : ∃y,y∉cut := by by_contra! all;exact proper (Finset.eq_univ_iff_forall.mpr all)
  obtain ⟨y,no⟩ := away
  have ox := NativeInducedParts.site_owner P.edges (flags P) a x
  have oy := NativeInducedParts.site_owner P.edges (flags P) a y
  have path := lift ((NativeBareComponents.connected P.edges (flags P) _ _).mp (ox.trans oy.symm)) ox
  change Path _ (NativeInducedParts.index P.edges (flags P) a (NativeInducedParts.site P.edges (flags P) a x)) (NativeInducedParts.index P.edges (flags P) a (NativeInducedParts.site P.edges (flags P) a y)) at path
  rw [NativeInducedParts.index_site,NativeInducedParts.index_site] at path
  obtain ⟨u,v,left,right,⟨i,e⟩⟩ := Kruskal.path_crosses (s:=fun i => decide (i∈cut)) path (by simp [yes]) (by simp [no])
  obtain ⟨r,save,_,way⟩ := e
  obtain rfl := Option.some.inj save
  rcases way with ⟨one,two⟩|⟨one,two⟩
  · refine ⟨(i,false),?_,?_⟩
    · change ((input P a).get i).left∈cut;rw [one];exact of_decide_eq_true left
    · change ((input P a).get i).right∉cut;rw [two];exact of_decide_eq_false right
  · refine ⟨(i,true),?_,?_⟩
    · change ((input P a).get i).right∈cut;rw [two];exact of_decide_eq_true left
    · change ((input P a).get i).left∉cut;rw [one];exact of_decide_eq_false right

end UndirectedSSSP.NativeBranchLightGraph
