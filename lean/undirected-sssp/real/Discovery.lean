import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Basic

/-! A depth-first search storing the original edge ID and the depth of the
first discovery. Each successful pop scans its row once. Repeated tasks are
discarded before any row is examined. -/
namespace UndirectedSSSP.Discovery
variable {V : Type u} {I : Type v} [DecidableEq V]

structure Record (V : Type u) (I : Type v) where
  site : V
  parent : Option (V × I)
  depth : Nat
  deriving Repr, DecidableEq

def children (adj : V → List (V × I)) (p : Record V I) : List (Record V I) :=
  (adj p.site).map (fun z => ⟨z.1,some (p.site,z.2),p.depth+1⟩)

def run (adj : V → List (V × I)) (unseen : Finset V) (todo : List (Record V I)) :
    List (Record V I) :=
  match todo with
  | [] => []
  | p::ps =>
    if _h : p.site ∈ unseen then
      p :: run adj (unseen.erase p.site) (children adj p ++ ps)
    else run adj unseen ps
termination_by (unseen.card,todo.length)
decreasing_by
  · exact Prod.Lex.left _ _ (Finset.card_erase_lt_of_mem _h)
  · exact Prod.Lex.right _ (by simp)

def sites (rs : List (Record V I)) : List V := rs.map Record.site

theorem fresh (adj : V → List (V × I)) (unseen : Finset V) (todo : List (Record V I)) :
    ∀ v ∈ sites (run adj unseen todo), v ∈ unseen := by
  induction unseen,todo using run.induct adj with
  | case1 => simp [run,sites]
  | case2 old p ps member ih =>
    intro v hv
    rw [run,dif_pos member] at hv
    rcases List.mem_cons.mp hv with rfl | earlier
    · exact member
    · exact Finset.mem_of_mem_erase (ih _ earlier)
  | case3 old p ps outside ih => simpa only [run,dif_neg outside] using ih

theorem unique (adj : V → List (V × I)) (unseen : Finset V) (todo : List (Record V I)) :
    (sites (run adj unseen todo)).Nodup := by
  induction unseen,todo using run.induct adj with
  | case1 => simp [run,sites]
  | case2 old p ps member ih =>
    rw [run,dif_pos member]
    refine List.nodup_cons.mpr ⟨?_,ih⟩
    intro existsLater
    have h := fresh adj (old.erase p.site) (children adj p++ps) _ existsLater
    exact (Finset.mem_erase.mp h).1 rfl
  | case3 old p ps outside ih => simpa only [run,dif_neg outside] using ih

theorem pending (adj : V → List (V × I)) (unseen : Finset V) (todo : List (Record V I)) :
    ∀ q ∈ todo, q.site ∈ unseen → q.site ∈ sites (run adj unseen todo) := by
  induction unseen,todo using run.induct adj with
  | case1 => simp
  | case2 old p ps member ih =>
    intro q hq available
    rw [run,dif_pos member]
    by_cases eq : q.site=p.site
    · exact List.mem_cons.mpr (.inl eq)
    · have inPs : q ∈ ps := (List.mem_cons.mp hq).resolve_left (fun h => eq (congrArg Record.site h))
      exact List.mem_cons.mpr (.inr (ih q (List.mem_append_right _ inPs)
        (Finset.mem_erase.mpr ⟨eq,available⟩)))
  | case3 old p ps outside ih =>
    intro q hq available
    rw [run,dif_neg outside]
    exact ih q ((List.mem_cons.mp hq).resolve_left (fun h => outside (h ▸ available))) available

theorem closed (adj : V → List (V × I)) (unseen : Finset V) (todo : List (Record V I)) :
    ∀ q ∈ run adj unseen todo, ∀ v id, (v,id) ∈ adj q.site → v ∈ unseen →
      v ∈ sites (run adj unseen todo) := by
  induction unseen,todo using run.induct adj with
  | case1 => simp [run]
  | case2 old p ps member ih =>
    intro q hq v id edge available
    rw [run,dif_pos member] at hq ⊢
    by_cases eq : v=p.site
    · exact List.mem_cons.mpr (.inl eq)
    · have avail := Finset.mem_erase.mpr ⟨eq,available⟩
      apply List.mem_cons.mpr
      apply Or.inr
      rcases List.mem_cons.mp hq with rfl | later
      · let next : Record V I := ⟨v,some (q.site,id),q.depth+1⟩
        have inChild : next ∈ children adj q := List.mem_map.mpr ⟨(v,id),edge,rfl⟩
        exact pending adj _ _ next (List.mem_append_left _ inChild) avail
      · exact ih q later v id edge avail
  | case3 old p ps outside ih => simpa only [run,dif_neg outside] using ih

theorem provenance (adj : V → List (V × I)) (unseen : Finset V) (todo : List (Record V I)) :
    ∀ q ∈ run adj unseen todo,
      q ∈ todo ∨ ∃ p ∈ run adj unseen todo, q ∈ children adj p := by
  induction unseen,todo using run.induct adj with
  | case1 => simp [run]
  | case2 old p ps member ih =>
    intro q hq
    rw [run,dif_pos member] at hq ⊢
    rcases List.mem_cons.mp hq with rfl | later
    · exact .inl List.mem_cons_self
    · rcases ih q later with offered | ⟨r,hr,hchild⟩
      · rcases List.mem_append.mp offered with fromP | fromPs
        · exact .inr ⟨p,List.mem_cons_self,fromP⟩
        · exact .inl (List.mem_cons_of_mem _ fromPs)
      · exact .inr ⟨r,List.mem_cons_of_mem _ hr,hchild⟩
  | case3 old p ps outside ih =>
    intro q hq
    rw [run,dif_neg outside] at hq ⊢
    exact (ih q hq).imp_left (List.mem_cons_of_mem _)

/-- The scan count records the whole current adjacency row exactly at the
successful pop and adds nothing for a stale task. -/
def scans (adj : V → List (V × I)) (unseen : Finset V) (todo : List (Record V I)) : Nat :=
  match todo with
  | [] => 0
  | p::ps =>
    if _h : p.site ∈ unseen then
      (adj p.site).length + scans adj (unseen.erase p.site) (children adj p++ps)
    else scans adj unseen ps
termination_by (unseen.card,todo.length)
decreasing_by
  · exact Prod.Lex.left _ _ (Finset.card_erase_lt_of_mem _h)
  · exact Prod.Lex.right _ (by simp)

theorem exact_scans (adj : V → List (V × I)) (unseen : Finset V) (todo : List (Record V I)) :
    scans adj unseen todo = ((sites (run adj unseen todo)).map (fun v => (adj v).length)).sum := by
  induction unseen,todo using run.induct adj with
  | case1 => simp [scans,run,sites]
  | case2 old p ps member ih => simpa only [scans,run,dif_pos member,sites,List.map_cons,List.sum_cons] using congrArg (fun k => (adj p.site).length+k) ih
  | case3 old p ps outside ih => simpa only [scans,run,dif_neg outside] using ih

end UndirectedSSSP.Discovery
