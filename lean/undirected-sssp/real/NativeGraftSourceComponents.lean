import NativeCertificateComponents
import NativeDefiningAtoms
import NativeCertificateOrder
/-! Build the union-find component table of a supplied physical forest
in one scan of its retained endpoint pairs. The merge counter and
component tests use a single common height; the physical hierarchy and
its link prices remain available for the preorder and LCA tables. -/
noncomputable section
namespace UndirectedSSSP.NativeGraftSourceComponents
open NativeMergeHierarchy (Tree Link State Class Arc)
open Bottleneck (Path)
open NativeCertificateOrder (start)
variable {n : Nat} {I W : Type*}
def row (e : Link n I W) : Link n Unit Nat := ⟨e.tail,e.head,(),0⟩
def scan : Tree n I W→List (Link n Unit Nat)→List (Link n Unit Nat)
  | .leaf _,rest => rest
  | .join l e r,rest => row e::scan l (scan r rest)

theorem scanned (t : Tree n I W) (xs) : scan t xs=t.links.map row++xs := by
  induction t generalizing xs with
  | leaf => rfl
  | join l e r il ir => simp [scan,Tree.links,il,ir,List.append_assoc]

def rows (ts : List (Tree n I W)) := ts.foldr scan []
theorem listed (ts : List (Tree n I W)) : rows ts=(ts.flatMap Tree.links).map row := by
  induction ts with
  | nil => rfl
  | cons t ts ih => change scan t (rows ts)=_;rw [scanned,ih,List.flatMap_cons,List.map_append]

variable (ts : List (Tree n I W))
def state := NativeMergeHierarchy.build (rows ts)
def bank := NativeCertificateComponents.table (state ts)
def tag (t : Tree n I W) := (bank ts).get (start t).val

private theorem steps (x y : Fin n) :
    (bank ts).get x=(bank ts).get y ↔ Path (Arc (rows ts) (fun _ => True)) x y := by
  have sorted : (rows ts).Pairwise (fun a b => a.height≤b.height) := by
    rw [listed,List.pairwise_map]
    exact List.pairwise_of_forall (fun _ _ => le_rfl)
  rw [←NativeMergeHierarchy.build_exact (rows ts) sorted _ (fun _ _ => trivial)]
  refine (NativeCertificateComponents.shared (state ts) (NativeMergeHierarchy.build_valid _) x y).trans ⟨?_,?_⟩
  · rintro ⟨r,t,held,left,right⟩
    exact ⟨r,t,held,t.cut_whole _ (fun _ _ => trivial) left right⟩
  · rintro ⟨r,t,held,cut⟩
    exact ⟨r,t,held,t.cut_inside _ cut⟩

theorem contains (t : Tree n I W) (held : t∈ts) (joined : t.Joined) {x : Fin n} (inside : x∈t.leaves) :
    (bank ts).get x=tag ts t := by
  apply (steps ts x (start t).val).mpr
  apply (NativeDefiningAtoms.connected t joined inside (start t).property).mono
  rintro a b ⟨e,member,ends⟩
  refine ⟨row e,?_,trivial,ends.imp (fun h => ⟨h.1.symm,h.2.symm⟩) (fun h => ⟨h.2.symm,h.1.symm⟩)⟩
  rw [listed];exact List.mem_map_of_mem (List.mem_flatMap.mpr ⟨t,held,member⟩)

private theorem unique (ts : List (Tree n I W)) (clean : (ts.flatMap Tree.leaves).Nodup)
    {t u} (ht : t∈ts) (hu : u∈ts) {x : Fin n} (left : x∈t.leaves) (right : x∈u.leaves) : t=u := by
  induction ts with
  | nil => contradiction
  | cons a ts ih =>
    obtain ⟨_,rest,apart⟩ := List.nodup_append.mp clean
    rcases List.mem_cons.mp ht with rfl|hit <;> rcases List.mem_cons.mp hu with rfl|hot
    · rfl
    · exact (apart _ left _ (List.mem_flatMap.mpr ⟨u,hot,right⟩) rfl).elim
    · exact (apart _ right _ (List.mem_flatMap.mpr ⟨t,hit,left⟩) rfl).elim
    · exact ih rest hit hot

theorem identify (clean : (ts.flatMap Tree.leaves).Nodup) (joined : ∀t∈ts,t.Joined)
    (t : Tree n I W) (held : t∈ts) (x : Fin n) :
    (bank ts).get x=tag ts t ↔ x∈t.leaves := by
  refine ⟨?_,fun inside => contains ts t held (joined t held) inside⟩
  intro eq
  have walk := (steps ts (start t).val x).mp eq.symm
  have closed {a y} (path : Path (Arc (rows ts) (fun _ => True)) a y) : a∈t.leaves → y∈t.leaves := by
    induction path with
    | nil => exact id
    | cons step _ ih =>
      intro ha
      obtain ⟨edge,inside,_,ends⟩ := step
      rw [listed] at inside
      obtain ⟨e,entry,rfl⟩ := List.mem_map.mp inside
      obtain ⟨u,atU,link⟩ := List.mem_flatMap.mp entry
      have endpoints (z : Tree n I W) (ok : z.Joined) (f : Link n I W) (inZ : f∈z.links) : f.tail∈z.leaves ∧ f.head∈z.leaves := by
        induction z with
        | leaf => cases inZ
        | join l e r il ir =>
          rcases List.mem_cons.mp inZ with rfl|below
          · exact ⟨List.mem_append_left _ ok.1,List.mem_append_right _ ok.2.1⟩
          · rcases List.mem_append.mp below with h|h
            · exact ⟨List.mem_append_left _ (il ok.2.2.1 h).1,List.mem_append_left _ (il ok.2.2.1 h).2⟩
            · exact ⟨List.mem_append_right _ (ir ok.2.2.2 h).1,List.mem_append_right _ (ir ok.2.2.2 h).2⟩
      obtain ⟨l,r⟩ := endpoints u (joined u atU) e link
      apply ih
      rcases ends with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact unique ts clean atU held l ha ▸ r
      · exact unique ts clean atU held r ha ▸ l
  exact closed walk (start t).property

theorem representative (clean : (ts.flatMap Tree.leaves).Nodup) (joined : ∀t∈ts,t.Joined)
    {t u : Tree n I W} (ht : t∈ts) (hu : u∈ts) (same : tag ts t=tag ts u) : t=u :=
  unique ts clean ht hu (start t).property ((identify ts clean joined u hu _).mp same)

end UndirectedSSSP.NativeGraftSourceComponents
