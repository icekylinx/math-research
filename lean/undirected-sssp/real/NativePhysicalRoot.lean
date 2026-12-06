import MSTTreeBuilder
import TightTreeRecovery
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! One physical DFS over selected dart IDs, followed by a reverse
discovery pass that joins the actual endpoint subtrees. The runtime
uses a shared selection bitmap, a visited array, and two direct reads
and one write per successful join. The returned named tree is precisely
the specification's physical tree for the same root and row order. -/
namespace UndirectedSSSP.NativePhysicalRoot
open scoped BigOperators
open TruncatedPrim (Graph Rows Dart Site Walk tail head)
open MSTTreeBuilder (Named Record)
variable {n m : Nat} {W : Type*} (g : Graph n m W) (A : Rows g) (ids : List (Fin m)) (s : Fin n)

def adjacency : Fin n → List (Fin n × Dart m) :=
  let selected := MSTTreeBuilder.flagIds m ids
  fun v => ((A.row v).filter (fun d => selected.get d.1)).map (fun d => (head g d,d))

theorem row (v : Fin n) : adjacency g A ids v=MSTTreeBuilder.physicalRow g A ids v := rfl

theorem mass : (∑x : Fin n,(A.row x).length)=2*m := by
  classical
  have each (x : Fin n) : (A.row x).length=∑d : Dart m,if tail g d=x then 1 else 0 := by
    rw [←List.toFinset_card_of_nodup (A.single x)]
    have eq : (A.row x).toFinset=Finset.univ.filter (fun d => tail g d=x) := by ext d; simp [A.belongs]
    rw [eq]
    simp
  simp_rw [each]
  rw [Finset.sum_comm]
  simp [Fintype.card_prod,Nat.mul_comm]

theorem kept_darts : (∑x : Fin n,(adjacency g A ids x).length)≤2*m := by
  rw [←mass g A]
  apply Finset.sum_le_sum
  intro x _
  simp only [adjacency,List.length_map]
  exact List.length_filter_le ..

def run :=
  let adj := adjacency g A ids
  TightTreeRecovery.runFor adj (1+2*m) (Vector.replicate n false) [⟨s,none,0⟩]

private theorem budget : TightTreeRecovery.pendingWork (adjacency g A ids) Finset.univ [⟨s,none,0⟩]≤1+2*m :=
  Nat.add_le_add_left (kept_darts g A ids) 1

theorem records : (run g A ids s).records=MSTTreeBuilder.search g A ids s :=
  (TightTreeRecovery.runFor_spec (adjacency g A ids) (1+2*m) (Vector.replicate n false) Finset.univ [⟨s,none,0⟩]
    (by intro x; simp [Vector.get]) (budget g A ids s)).1

def attach (r : Record n m) (trees : Vector (Named n m) n) :=
  match r.parent with
  | none => trees
  | some (p,d) => trees.set p.val (.join (trees.get p) d (trees.get r.site)) p.isLt

def bank (rs : List (Record n m)) := rs.foldr attach (Vector.ofFn Named.vertex)

theorem bank_eq (rs : List (Record n m)) (plan : MSTTreeBuilder.Plan g ids rs) :
    bank rs=(MSTTreeBuilder.assemble g ids rs plan).forest.bank := by
  induction rs with
  | nil => rw [MSTTreeBuilder.assemble]; rfl
  | cons r rest ih =>
    obtain ⟨x,par,depth⟩ := r
    cases par with
    | none =>
      rw [MSTTreeBuilder.assemble]
      dsimp [bank,attach]
      exact ih _
    | some pair =>
      obtain ⟨u,d⟩ := pair
      rw [MSTTreeBuilder.assemble]
      dsimp [bank,attach]
      generalize h : plan.outward ⟨x,some (u,d),depth⟩ List.mem_cons_self u d rfl = facts
      rcases facts with ⟨ne,src,dst,kept⟩
      dsimp [MSTTreeBuilder.joinSlot]
      change (bank rest).set u.val (.join ((bank rest).get u) d ((bank rest).get x)) u.isLt=_
      have cert : MSTTreeBuilder.Plan g ids rest := ⟨(List.nodup_cons.mp plan.distinct).2,(List.pairwise_cons.mp plan.ordered).2,fun r member => plan.outward r (List.mem_cons_of_mem _ member)⟩
      exact congrArg (fun b : Vector (Named n m) n => b.set u.val (.join (b.get u) d (b.get x)) u.isLt) (ih cert)

def named :=
  let r := run g A ids s
  (bank r.records).get s

theorem component_tree : named g A ids s=(MSTTreeBuilder.rootedComponent g A ids s).tree := by
  simp only [named,records,MSTTreeBuilder.rootedComponent,←bank_eq]
  rfl

def component : MSTTreeBuilder.RootedComponent g ids s :=
  let t := named g A ids s
  let spec := MSTTreeBuilder.rootedComponent g A ids s
  have eq : t=spec.tree := component_tree g A ids s
  ⟨t,eq ▸ spec.valid,eq ▸ spec.root,eq ▸ spec.covers⟩

def rooted (connected : ∀x,Walk g ids s x) : MSTTreeBuilder.Rooted g ids s :=
  let t := component g A ids s
  ⟨t.tree,t.valid,t.root,Finset.eq_univ_iff_forall.mpr (fun x => t.covers x (connected x))⟩

def writes (rs : List (Record n m)) := rs.countP (·.parent.isSome)

theorem work :
    (run g A ids s).pops≤1+2*m ∧ (run g A ids s).scans≤2*m ∧ writes (run g A ids s).records≤n := by
  refine ⟨TightTreeRecovery.pops_le ..,(TightTreeRecovery.scans_le _ _ _ Finset.univ _
    (by intro x; simp [Vector.get]) (budget g A ids s)).trans (kept_darts g A ids),?_⟩
  have unique := Discovery.unique (adjacency g A ids) Finset.univ [⟨s,none,0⟩]
  have cap := List.Nodup.length_le_card unique
  change (Discovery.sites (MSTTreeBuilder.search g A ids s)).length≤_ at cap
  simp only [Discovery.sites,List.length_map,Fintype.card_fin] at cap
  exact (List.countP_le_length).trans ((records g A ids s).symm ▸ cap)

end UndirectedSSSP.NativePhysicalRoot
