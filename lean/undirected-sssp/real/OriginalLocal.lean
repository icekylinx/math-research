import OwnerForest
import TruncatedPrim
import Mathlib.Data.List.OfFn

/-! From only the finite numbered undirected atom and its pivot mask to
the actual native-address graph and a lift of any true shortest named word.
The input MST is the ID-perturbed Kruskal forest; no tree certificate, radius,
component, shell index, or subword optimality oracle is supplied. -/
namespace UndirectedSSSP.OriginalLocal
open LocalArms LocalCopies LocalAdmission LocalWords
open OriginalSSSP (Edges)
open PathBound (Weighted)
open Bottleneck (Path)
open scoped NNReal
noncomputable section
variable {n m : Nat}

def tagged (es : Edges n m) := TruncatedPrim.tagged (NativeGrid.record es)
def input (es : Edges n m) := TruncatedPrim.input (tagged es)
def mstIds (es : Edges n m) : List (Fin m) :=
  (Kruskal.forest (input es)).map (fun e => (ofLex e.cost).2)

def active (es : Edges n m) (id : Fin m) := decide (id∈mstIds es)

theorem covered (es : Edges n m) : OwnerForest.Covers es (active es) := by
  intro x y id inc
  have present : (tagged es).edge id∈input es := TruncatedPrim.in_input _ _
  have p := Kruskal.path_for_edge (input es) present
  have convert : ∀ {u v : Fin n}, Bottleneck.Below (Kruskal.edges (Kruskal.forest (input es)))
      ((tagged es).edge id).cost u v → OwnerPrim.cheap es (active es) (Price es id) u v := by
    rintro u v ⟨_,⟨e,keep,rfl,ends⟩,le⟩
    have orig := Kruskal.forest_in_input (input es) keep
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp orig
    have inTree : j∈mstIds es := List.mem_map.mpr ⟨_,keep,rfl⟩
    refine ⟨j,decide_eq_true inTree,⟨es.get j,rfl,rfl,?_⟩,?_⟩
    · rcases ends with ⟨a,b⟩ | ⟨a,b⟩
      · exact .inl ⟨a.symm,b.symm⟩
      · exact .inr ⟨b.symm,a.symm⟩
    · have first := Prod.Lex.monotone_fst_ofLex le
      exact_mod_cast first
  have graphPath := p.mono convert
  obtain ⟨e,look,_,dir⟩ := inc
  have eq : es.get id=e := Option.some.inj look
  subst e
  change Path _ (es.get id).left (es.get id).right at graphPath
  rcases dir with ⟨a,b⟩ | ⟨a,b⟩
  · simpa only [a,b] using graphPath
  · exact Kruskal.reverse_path OwnerPrim.flip (by simpa only [a,b] using graphPath)

def forest (es : Edges n m) (marked : Fin n → Bool) := OwnerForest.build es (active es) marked

def exponent (h : Nat) := (8*h-1).log2+1

theorem span (h : Nat) : 8*(h:ℝ)≤(2:ℝ)^(exponent h) := by
  have cap : 8*h-1<2^(exponent h) := Nat.lt_log2_self
  have pos : 0<2^(exponent h) := by positivity
  exact_mod_cast (by omega : 8*h≤2^(exponent h))

def graph (es : Edges n m) (marked : Fin n → Bool) : Mesh n :=
  let f := forest es marked
  NativeGrid.mesh es (radii es f) (macroRow es f) (exponent (height es f)) (Nat.succ_pos _)

theorem compiled (es : Edges n m) (marked : Fin n → Bool) (large : 2≤n)
    (v : Nat → Fin n) (id : Nat → Fin m) (N : Nat) (steps : ∀ i<N, Uses es (v i) (id i) (v (i+1)))
    (minimal : ∀a, Weighted (physical es) (v 0) (v N) a → RadialPaths.total (fun i => Price es (id i)) 0 N≤a) :
    Emits es (graph es marked) (macroRow es (forest es marked)) v id 0 N :=
  shortest_word (OwnerForest.minimal (covered es) marked) large (exponent _) (Nat.succ_pos _) (span _)
    v id N steps minimal

structure Word (es : Edges n m) (N : Nat) where
  sites : Fin (N+1) → Fin n
  ids : Fin N → Fin m
  incident : ∀i, Uses es (sites i.castSucc) (ids i) (sites i.succ)

def cost {es : Edges n m} {N : Nat} (w : Word es N) : ℝ :=
  ((List.ofFn w.ids).map (Price es)).sum

theorem slice_array (id : Nat → Fin m) (s l : Nat) :
    slice id s l = List.ofFn (fun j : Fin l => id (s+j.val)) := by
  induction l with
  | zero => simp [slice]
  | succ l ih =>
    rw [List.ofFn_succ']
    change slice id s l++[id (s+l)]=(List.ofFn fun i : Fin l => id (s+i.val)).concat (id (s+l))
    rw [ih,List.concat_eq_append]

theorem slice_cost (es : Edges n m) (id : Nat → Fin m) (s l : Nat) :
    ((slice id s l).map (Price es)).sum = RadialPaths.total (fun i => Price es (id i)) s l := by
  induction l with
  | zero => simp [slice,RadialPaths.total]
  | succ l ih => simp [slice,RadialPaths.total,ih]

def vertex {es : Edges n m} {N} (w : Word es N) (i : Nat) := w.sites ⟨min i N,by omega⟩

def number {es : Edges n m} {N} (w : Word es N) (positive : 0<N) (i : Nat) :=
  if h : i<N then w.ids ⟨i,h⟩ else w.ids ⟨0,positive⟩

theorem number_all {es : Edges n m} {N} (w : Word es N) (positive : 0<N) :
    slice (number w positive) 0 N=List.ofFn w.ids := by
  rw [slice_array]
  congr 1
  funext i
  simp [number,i.isLt]

theorem named_shortest {es : Edges n m} (marked : Fin n → Bool) (large : 2≤n) {N : Nat} (w : Word es N)
    (minimal : ∀a, Weighted (physical es) (w.sites 0) (w.sites (Fin.last N)) a → cost w≤a) :
    ∃c, c.site=w.sites (Fin.last N) ∧ legal (graph es marked) c ∧
    Lift es (graph es marked) (macroRow es (forest es marked)) (native (w.sites 0) .inward) c (List.ofFn w.ids) := by
  by_cases nz : N=0
  · subst N
    refine ⟨native (w.sites 0) .inward,rfl,native_legal _ _ _,?_⟩
    rw [List.ofFn_zero]
    exact .nil
  · have positive : 0<N := Nat.pos_of_ne_zero nz
    let ids := number w positive
    have endpoints0 : vertex w 0=w.sites 0 := by
      unfold vertex
      congr 1
    have endpointsN : vertex w N=w.sites (Fin.last N) := by
      unfold vertex
      congr 1; apply Fin.ext; simp
    have original : ∀i<N, Uses es (vertex w i) (ids i) (vertex w (i+1)) := by
      intro i less
      simpa only [vertex, ids, number, dite_eq_left less, Nat.min_eq_left less.le,
        Nat.min_eq_left (show i + 1 ≤ N by omega), Fin.castSucc_mk, Fin.succ_mk]
        using w.incident ⟨i,less⟩
    have names := number_all w positive
    have price := slice_cost es ids 0 N
    change slice ids 0 N=List.ofFn w.ids at names
    rw [names] at price
    obtain ⟨c,site,ok,path⟩ := compiled es marked large (vertex w) ids N original (by
      intro a route
      rw [←price]
      exact minimal a (by simpa only [endpoints0,endpointsN] using route))
    exact ⟨c,by simpa only [Nat.zero_add,endpointsN] using site,ok,by simpa only [endpoints0,names] using path⟩

end
end UndirectedSSSP.OriginalLocal
