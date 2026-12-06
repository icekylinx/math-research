import NativeLocalSelected

/-! Recover the actual selected component by one cached root slot read.
Every local port keeps its original numbered vertex in that component;
the semantic names proof does not run a new tree search. -/
noncomputable section
namespace UndirectedSSSP.NativeAtomRoot
open scoped NNReal
open NativeAtomSnapshot (Raw)
open NativeAtomPorts (Atom)
open NativeLocalCenters (number stub)
open NativeRoles (Address)
open MarkTree (Site)
variable {n m k q : Nat} {s : Fin n} {es : OriginalMarks.Original n m}
    {p : OriginalMarks.Prepared es s k} {g : HardeningPipeline.Geometry es p}
    {ports : Fin q→Address n} {K factor : ℝ≥0}
    {one : 1≤K} {ε cap : ℝ≥0} {a : Atom g ports K factor}
set_option maxHeartbeats 2000000

theorem valid (c : Raw one ε cap a) : NativeMergeHierarchy.Valid c.state := by
  rw [c.state_exact]
  exact NativeMergeHierarchy.build_valid _

theorem named (c : Raw one ε cap a) (x : Fin (q+q)) :
    NativeBaseCuts.Names c.state x (c.places.get x) := by
  rw [c.places_exact]
  exact NativeBaseCuts.table_named _ (valid c) x

theorem root_present (c : Raw one ε cap a) :
    ∃(r : Fin (q+q)) (t : NativeLocalSelected.Tree q),r.val=c.root ∧ c.state.trees.get r=some t := by
  obtain ⟨r,t,read,u,_,same⟩ := named c (number (stub a.anchor))
  exact ⟨r,t,(congrArg OrderedCuts.Location.tree same).symm,read⟩

def id (c : Raw one ε cap a) : Fin (q+q) :=
  ⟨c.root,by obtain ⟨r,_,eq,_⟩ := root_present c;exact eq ▸ r.isLt⟩

theorem present (c : Raw one ε cap a) : (c.state.trees.get (id c)).isSome := by
  obtain ⟨r,t,eq,read⟩ := root_present c
  have same : r=id c := Fin.ext eq
  rw [←same,read]
  rfl

def tree (c : Raw one ε cap a) : NativeLocalSelected.Tree q :=
  (c.state.trees.get (id c)).get (present c)

theorem stored (c : Raw one ε cap a) : c.state.trees.get (id c)=some (tree c) :=
  (Option.some_get (present c)).symm

theorem erased (c : Raw one ε cap a) :
    NativeBaseCuts.family c.state c.root=(tree c).erase NativeBaseCuts.mark :=
  NativeBaseCuts.family_read _ (id c) (tree c) (stored c)

def site (c : Raw one ε cap a) (i : Fin q) : Site ((tree c).erase NativeBaseCuts.mark) :=
  erased c ▸ c.site i

theorem name (c : Raw one ε cap a) (i : Fin q) :
    (tree c).name NativeBaseCuts.mark (site c i)=number (c.point i) := by
  obtain ⟨r,t,read,u,name,place⟩ := named c (number (c.point i))
  have root : r.val=c.root := (congrArg OrderedCuts.Location.tree place).symm.trans (c.same i)
  have rid : r=id c := Fin.ext root
  subst r
  have eq : t=tree c := Option.some.inj (read.symm.trans (stored c))
  subst t
  have unroll : c.place i=NativeBaseCuts.embed c.state (id c) (tree c) read u := place
  have transport {F : Nat→MarkTree.Tree ℝ} (x y : OrderedCuts.Location F) {j : Nat}
      (hx : x.tree=j) (hy : y.tree=j) (eq : x=y) :
      NativeAtomSnapshot.atRoot x hx=NativeAtomSnapshot.atRoot y hy := by cases eq;rfl
  have located := transport (c.place i) (NativeBaseCuts.embed c.state (id c) (tree c) read u) (c.same i) rfl unroll
  change c.site i=_ at located
  rw [site,located]
  have cancel {X : Type} {F : X→Type} {x y : X} (eq : x=y) (z : F x) : eq.symm ▸ (eq ▸ z)=z := by
    cases eq;rfl
  change (tree c).name NativeBaseCuts.mark (erased c ▸ ((erased c).symm ▸ u))=number (c.point i)
  rw [cancel (F:=Site) (erased c).symm u]
  exact name

theorem joined (c : Raw one ε cap a) : (tree c).Joined := (valid c).joined _ _ (stored c)

theorem unique (c : Raw one ε cap a) : (tree c).leaves.Nodup := (valid c).unique _ _ (stored c)

theorem ordered (c : Raw one ε cap a) : (tree c).Ordered := by
  have read := stored c
  rw [c.state_exact] at read
  exact (NativeMergeHierarchy.build_history _ (NativeAtomMerges.sort_order (ε/5) c.links)).ordered _ _ read

end UndirectedSSSP.NativeAtomRoot
