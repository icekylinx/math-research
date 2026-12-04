import NativeFinishSearch

/-! Store one direct-address rank per actual child, and retain the site
where its unique discovery finished. Comparing the stored integers
certifies every edge of the chosen cheap graph points forward. -/

noncomputable section
set_option maxHeartbeats 1600000
namespace UndirectedSSSP.NativeFinishRanks
open scoped NNReal
open NativeClockGaps (Anchors)
open NativeFinishProgram (Arc Program scan)
open NativeSCCDFS (State)
open OriginalOutput (Graph)
variable {A V I : Type*} {G : Graph V ℝ≥0 I} {pts : Anchors A V} {d : Nat} {home : Fin d→A→Prop} {Q : ℝ}
variable (P : Program G pts home Q)

theorem belongs (k : Nat) (s : State d) (todo : List (Arc G pts home Q)) (x : Fin d × A)
    (mem : x∈(scan P k s todo).finishes) : home x.1 x.2 := by
  induction k generalizing s todo with
  | zero => contradiction
  | succ k ih =>
    cases todo with
    | nil => contradiction
    | cons e es =>
      by_cases fresh : s.owner.get e.target=none
      · let below := scan P k (NativeSCCDFS.enter s e.target 0) (P.rows e.target)
        let rest := scan P k (NativeSCCDFS.leave below.state e.target) es
        have order : (scan P (k+1) s (e::es)).finishes=below.finishes++(e.target,e.head)::rest.finishes := by
          rw [scan,ite_eq_left fresh];rfl
        rw [order,List.mem_append,List.mem_cons] at mem
        rcases mem with left | eq | right
        · exact ih _ _ left
        · exact eq ▸ e.within
        · exact ih _ _ right
      · have order : (scan P (k+1) s (e::es)).finishes=(scan P k s es).finishes := by
          rw [scan,ite_eq_right fresh];rfl
        exact ih _ _ (order ▸ mem)

variable (roots : List (Arc G pts home Q))

def pairs := (NativeFinishSearch.outcome P roots).finishes.reverse

theorem subjects : (pairs P roots).map Prod.fst=NativeFinishSearch.order P roots := by simp [pairs,NativeFinishSearch.order]

theorem represented (x : Fin d × A) (inside : x∈pairs P roots) : home x.1 x.2 := belongs P _ _ _ x (List.mem_reverse.mp inside)

def table := NativeGroupedSlots.slots (Vector.replicate 1 (NativeFinishSearch.order P roots))

theorem read (small : roots.length≤d+1) (j : Fin (NativeFinishSearch.order P roots).length) :
    (table P roots).get ((NativeFinishSearch.order P roots).get j)=j.val := by
  let xs := NativeFinishSearch.order P roots
  let rosters := Vector.replicate 1 xs
  have same (i : Fin 1) : rosters.get i=xs := Vector.getElem_replicate _
  have unique (i : Fin 1) : (rosters.get i).Nodup := (same i).symm ▸ NativeFinishSearch.unique (NativeFinishSearch.traced P roots small)
  let i : Fin (rosters.get 0).length := ⟨j.val,by rw [same];exact j.isLt⟩
  have hit := NativeGroupedSlots.read rosters unique (fun _ _ _ _ _ => Subsingleton.elim ..) 0 i
  have cast (as bs : List (Fin d)) (h : as=bs) (u : Fin as.length) (v : Fin bs.length) (eq : u.val=v.val) :
      as.get u=bs.get v := by
    subst bs
    obtain rfl := Fin.ext eq
    rfl
  have eq := cast _ _ (same 0) i j rfl
  rw [eq] at hit
  exact hit

theorem forward (small : roots.length≤d+1) (all : ∀i,i∈roots.map Arc.target)
    (dag : NativeMergeHierarchy.Acyclic (NativeFinishProgram.ids P)) {i j : Fin d}
    (arc : NativeSCCDFS.Edge (NativeFinishProgram.ids P) i j) :
    (table P roots).get i<(table P roots).get j := by
  let xs := NativeFinishSearch.order P roots
  obtain ⟨u,ut⟩ := List.mem_iff_get.mp (NativeFinishSearch.covers P roots small all i)
  obtain ⟨v,vt⟩ := List.mem_iff_get.mp (NativeFinishSearch.covers P roots small all j)
  rw [←ut,←vt,read P roots small,read P roots small]
  rcases lt_trichotomy u v with yes | equal | back
  · exact yes
  · have ij : i=j := ut.symm.trans (equal ▸ vt)
    rw [←ij] at arc
    exact False.elim (dag i i arc (.nil i))
  · have forbidden := ((NativeFinishSearch.legal P roots small dag).2).rel_get_of_lt back
    exact False.elim (forbidden (ut ▸ vt ▸ arc))

end UndirectedSSSP.NativeFinishRanks
