import NativeLocalGatePass
import IndexedLCA

/-! Root distances of the concrete local MST. The accumulator visits
one terminal per vertex and performs one real addition at every tree
join. A direct-address vector retains the original vertex numbering. -/
noncomputable section
namespace UndirectedSSSP.NativePlanningDepths
open scoped NNReal
open OriginalSSSP (Edges)
open MSTTreeBuilder (Named Good)
variable {n m : Nat} (es : Edges n m)
def value : Named n m → Fin n → ℝ≥0
  | .vertex _,_ => 0
  | .join l d r,x => if x∈r.sites then (es.get d.1).weight+value r x else value l x

def emit : Named n m → ℝ≥0 → List (Fin n × ℝ≥0) → List (Fin n × ℝ≥0)
  | .vertex x,h,tail => (x,h)::tail
  | .join l d r,h,tail => emit l h (emit r (h+(es.get d.1).weight) tail)

private def entries : Named n m → ℝ≥0 → List (Fin n × ℝ≥0)
  | .vertex x,h => [(x,h)]
  | .join l d r,h => entries l h++entries r (h+(es.get d.1).weight)

private theorem emitted (t : Named n m) (h : ℝ≥0) (xs : List (Fin n × ℝ≥0)) : emit es t h xs=entries es t h++xs := by
  induction t generalizing h xs with
  | vertex => rfl
  | join l d r il ir => simp [emit,entries,il,ir,List.append_assoc]

private theorem member {t : Named n m} (ok : EulerAncestors.Proper t) (h : ℝ≥0) (x : Fin n) (v : ℝ≥0) :
    (x,v)∈entries es t h ↔ x∈t.sites ∧ v=h+value es t x := by
  induction ok generalizing h with
  | leaf a => simp [entries,Named.sites,value,Prod.ext_iff]
  | @join l r d gl gr sep il ir =>
    simp only [entries,List.mem_append,il,ir,Named.sites,Finset.mem_union,value]
    by_cases atR : x∈r.sites
    · have outside : x∉l.sites := fun a => Finset.disjoint_left.mp sep a atR
      simp [atR,outside,add_assoc]
    · simp [atR]

def table (t : Named n m) : Vector ℝ≥0 n :=
  (emit es t 0 []).foldr (fun e v => v.set e.1.val e.2 e.1.isLt) (Vector.replicate n 0)

private theorem lookup {ls : List (Fin n × ℝ≥0)} (x : Fin n) (price : ℝ≥0) (present : (x,price)∈ls)
    (agree : ∀v,(x,v)∈ls → v=price) : (ls.foldr (fun e (v : Vector ℝ≥0 n) => v.set e.1.val e.2 e.1.isLt) (Vector.replicate n 0)).get x=price := by
  induction ls with
  | nil => contradiction
  | cons e ls ih =>
    obtain ⟨u,v⟩ := e
    by_cases eq : u=x
    · subst x; exact (Vector.getElem_set_self _).trans (agree v List.mem_cons_self)
    · have rest := (List.mem_cons.mp present).resolve_left (fun e => eq (Prod.mk.inj e).1.symm)
      exact (Vector.getElem_set_ne u.isLt x.isLt (fun k => eq (Fin.ext k))).trans (ih rest (fun v h => agree v (List.mem_cons_of_mem _ h)))

theorem read {t : Named n m} (ok : EulerAncestors.Proper t) {x : Fin n} (has : x∈t.sites) :
    (table es t).get x=value es t x := by
  have mem (v : ℝ≥0) : (x,v)∈emit es t 0 [] ↔ x∈t.sites ∧ v=value es t x := by
    rw [emitted,List.append_nil,member es ok]; simp
  exact lookup _ _ ((mem _).mpr ⟨has,rfl⟩) (fun v h => ((mem v).mp h).2)

def additions : Named n m → Nat
  | .vertex _ => 0
  | .join l _ r => additions l+additions r+1

theorem visits {t : Named n m} (ok : EulerAncestors.Proper t) (h : ℝ≥0) :
    (emit es t h []).length=t.sites.card ∧ additions t+1=t.sites.card := by
  rw [emitted,List.append_nil]
  induction ok generalizing h with
  | leaf a => simp [entries,Named.sites,additions]
  | @join l r d _ _ disjoint il ir =>
    obtain ⟨lx,la⟩ := il h
    obtain ⟨rx,ra⟩ := ir (h+(es.get d.1).weight)
    simp only [entries,List.length_append,Named.sites,Finset.card_union_of_disjoint disjoint,additions,lx,rx,true_and]
    omega

theorem root {t : Named n m} (ok : EulerAncestors.Proper t) : value es t t.root=0 := by
  induction ok with
  | leaf => rfl
  | @join l r d _ _ sep il ir =>
    have no : l.root∉r.sites := Finset.disjoint_left.mp sep (MSTTreeBuilder.root_mem l)
    simp only [Named.root,value,ite_eq_right no,il]

end UndirectedSSSP.NativePlanningDepths
