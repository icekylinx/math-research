import MarkedMST
import PostorderMarks

/-! Source insertion and the actual postorder marks on the four-pass tree.
The only mathematical input is a connected original weighted edge array. -/
namespace UndirectedSSSP.AutomaticMarkedMST
open TruncatedPrim MSTTreeBuilder
open PostorderMarks
open Relation
abbrev F (V : Type*) := TreeMarks.Forest V

/-- Attach already assembled children and siblings. Each named vertex and
join is visited once, including when a root has arbitrarily many children. -/
def shape : Named n m→F (Fin n)→F (Fin n)→F (Fin n)
  | .vertex v,c,s => .node v c s
  | .join l _ r,c,s => shape l (shape r .nil c) s

def vertices : Named n m→List (Fin n)
  | .vertex v => [v]
  | .join l _ r => vertices l++vertices r

private theorem vertex_mem (t : Named n m) (x : Fin n) : x∈vertices t ↔ x∈t.sites := by
  induction t <;> simp_all [vertices,Named.sites]

private theorem vertex_unique {g : Graph n m W} {ids : List (Fin m)} {t : Named n m}
    (good : Good g ids t) : (vertices t).Nodup := by
  induction good with
  | vertex v => simp [vertices]
  | join _ _ d _ _ _ dis il ir =>
    apply List.pairwise_append.mpr
    refine ⟨il,ir,?_⟩
    intro x xin y yin eq
    subst y
    exact Finset.disjoint_left.mp dis ((vertex_mem _ _).mp xin) ((vertex_mem _ _).mp yin)

private theorem shape_counts (t : Named n m) (c s : F (Fin n)) (x : Fin n) :
    (labels id (shape t c s)).count x=(vertices t).count x+(labels id c).count x+(labels id s).count x := by
  induction t generalizing c s with
  | vertex v => simp [shape,labels,vertices,List.count_cons]; omega
  | join l d r il ir => simp only [shape,vertices,il,ir,labels,List.count_nil,List.count_append]; omega

private theorem shape_unique {g : Graph n m W} {ids : List (Fin m)} {t : Named n m} (good : Good g ids t) :
    (labels id (shape t .nil .nil)).Nodup := by
  apply List.nodup_iff_count_le_one.mpr
  intro x
  simpa only [shape_counts,labels,List.count_nil,Nat.add_zero] using List.nodup_iff_count_le_one.mp (vertex_unique good) x

private theorem shape_all {g : Graph n m W} {ids : List (Fin m)} {s : Site n} (r : Rooted g ids s) (x : Site n) :
    x∈labels id (shape r.tree .nil .nil) := by
  apply List.count_pos_iff.mp
  rw [shape_counts]
  simpa [labels] using List.count_pos_iff.mpr ((vertex_mem r.tree x).mpr (r.allSites ▸ Finset.mem_univ _))

private theorem size_labels (t : F A) : t.size=(labels id t).length := by
  induction t <;> simp_all [TreeMarks.Forest.size,labels]; omega

private theorem shape_size {g : Graph n m W} {ids : List (Fin m)} {s : Site n} (r : Rooted g ids s) :
    (shape r.tree .nil .nil).size=n := by
  let ls := labels id (shape r.tree .nil .nil)
  have all : ls.toFinset=Finset.univ := Finset.eq_univ_iff_forall.mpr (fun x => List.mem_toFinset.mpr (shape_all r x))
  rw [size_labels,←List.toFinset_card_of_nodup (shape_unique r.valid)]
  change ls.toFinset.card=n
  simp [all]

private theorem shape_roots (t : Named n m) (c s : F (Fin n)) :
    roots id (shape t c s)=t.root::roots id s := by
  induction t generalizing c s with
  | vertex => rfl
  | join l d r il ir => exact il _ _

/-- Forget weights on the actual binary joins but retain both orientations. -/
def adjacent : Named n m→Fin n→Fin n→Prop
  | .vertex _,_,_ => False
  | .join l _ r,x,y => adjacent l x y ∨ adjacent r x y ∨
      (x=l.root ∧ y=r.root) ∨ (y=l.root ∧ x=r.root)

private theorem in_shape (t : Named n m) (c s : F (Fin n)) (x y : Fin n)
    (h : adjacent t x y ∨ edge id c x y ∨ edge id s x y ∨ linked t.root (roots id c) x y) :
    edge id (shape t c s) x y := by
  induction t generalizing c s with
  | vertex v => simpa [shape,edge,adjacent,Named.root,or_assoc,or_comm,or_left_comm] using h
  | join l d r il ir =>
    apply il
    rcases h with (left|right|ab|ba)|child|sib|link
    · exact Or.inl left
    · exact Or.inr (Or.inl (ir _ _ (Or.inl right)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨ab.1,by simp [shape_roots,ab.2]⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨ba.1,by simp [shape_roots,ba.2]⟩)))
    · exact Or.inr (Or.inl (ir _ _ (Or.inr (Or.inr (Or.inl child)))))
    · exact Or.inr (Or.inr (Or.inl sib))
    · rcases link with ⟨a,b⟩|⟨a,b⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨a,by simp [shape_roots,b]⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨a,by simp [shape_roots,b]⟩)))

private theorem abstract_edge (es : MarkedMST.Original n m) (bits : Fin n→Bool) (t : Named n m)
    (x y : MarkedMST.Position es bits t) (w : TreeUpper.W) (h : TreeUpper.Edge x w y) :
    adjacent t (MarkedMST.location es bits t x) (MarkedMST.location es bits t y) := by
  induction t with
  | vertex => cases h
  | join l d r il ir =>
    cases h with
    | left e => exact Or.inl (il _ _ e)
    | right e => exact Or.inr (Or.inl (ir _ _ e))
    | forward =>
      exact Or.inr (Or.inr (Or.inl ⟨MarkedMST.at_root es bits l,MarkedMST.at_root es bits r⟩))
    | backward =>
      exact Or.inr (Or.inr (Or.inr ⟨MarkedMST.at_root es bits l,MarkedMST.at_root es bits r⟩))

/-- A single traversal writes marked IDs directly into the dense input slots.
The accumulator is shared across siblings. -/
def writeBits : F (Fin n×Bool)→Vector Bool n→Vector Bool n
  | .nil,a => a
  | .node (v,b) c s,a => writeBits s (writeBits c (if b then a.set v.val true v.isLt else a))

private theorem written (t : F (Fin n×Bool)) (a : Vector Bool n) (x : Fin n) :
    (writeBits t a)[x.val]'x.isLt=true ↔ a[x.val]'x.isLt=true ∨ x∈flags t := by
  induction t generalizing a with
  | nil => simp [writeBits,flags]
  | node z c s ic is =>
    obtain ⟨v,b⟩ := z
    cases b
    · simp only [writeBits,flags,Bool.false_eq_true,if_false,List.nil_append,List.mem_append,is,ic,or_assoc]
    · simp only [writeBits,flags,if_true,List.singleton_append,List.mem_append,List.mem_cons,is,ic,Vector.getElem_set]
      by_cases eq : x=v
      · subst v; simp
      · have ne : v.val≠x.val := fun h => eq (Fin.ext h.symm)
        simp [eq,ne,or_assoc]

structure Selection (t : F (Fin n)) (s : Fin n) (k : Nat) where
  bits : Vector Bool n
  source : bits[s.val]'s.isLt=true
  count : (Finset.univ.filter (fun v : Fin n => bits[v.val]'v.isLt=true)).card≤1+t.size/k
  agreement : ∀v : Fin n,bits[v.val]'v.isLt=true ↔ v=s ∨ v∈flags (TreeMarks.mark k t).1

/-- Apply the postorder threshold and then set the source bit. -/
def select (t : F (Fin n)) (s : Fin n) (k : Nat) (hk : 0<k) : Selection t s k := by
  let marked := (TreeMarks.mark k t).1
  let a := writeBits marked (Vector.replicate n false)
  let bits := a.set s.val true s.isLt
  have agree (v : Fin n) : bits[v.val]'v.isLt=true ↔ v=s ∨ v∈flags marked := by
    change (a.set s.val true s.isLt)[v.val]'v.isLt=true ↔ _
    rw [Vector.getElem_set]
    by_cases eq : v=s
    · subst v; simp
    · have ne : s.val≠v.val := fun h => eq (Fin.ext h.symm)
      simp only [ne,if_false,eq,false_or,a,written,Vector.getElem_replicate,Bool.false_eq_true]
  refine ⟨bits,(agree s).mpr (Or.inl rfl),?_,agree⟩
  let Q := Finset.univ.filter (fun v : Fin n => bits[v.val]'v.isLt=true)
  have eq : Q=insert s (flags marked).toFinset := by ext v; simp [Q,agree]
  calc
    Q.card = (insert s (flags marked).toFinset).card := congrArg Finset.card eq
    _ ≤ (flags marked).toFinset.card+1 := Finset.card_insert_le _ _
    _ ≤ (flags marked).length+1 := Nat.add_le_add_right (List.toFinset_card_le _) _
    _ ≤ 1+t.size/k := by rw [flag_count]; have h : TreeMarks.countMarks marked≤t.size/k := TreeMarks.count_le k hk t; omega

/-- Inserting any additional marks into the original postorder selection
preserves the strict deletion bound on every site, with the original edge IDs. -/
theorem surviving_size (es : MarkedMST.Original n m) {ids : List (Fin m)} {s : Fin n}
    (r : Rooted (tagged es) ids s) (k : Nat) (bits : Fin n→Bool)
    (above : ∀v∈flags (TreeMarks.mark k (shape r.tree .nil .nil)).1,bits v=true) :
    ∀x : MarkedMST.Position es bits r.tree,¬MarkTree.mark x → (NearestMarks.deleted x).card<k := by
  classical
  let t := shape r.tree .nil .nil
  let f := (TreeMarks.mark k t).1
  let pos := MarkedMST.location es bits r.tree
  have markSpec := TreeMarks.mark_spec k t
  have fshape : f.map Prod.fst=t := markSpec.1
  have allLabels : labels Prod.fst f=labels id t := by rw [←fshape,labels_map]; rfl
  have laws (x : MarkedMST.Position es bits r.tree) (marked : pos x∈flags f) :
      MarkTree.mark x := (MarkedMST.marking es bits r.tree x).mpr (above _ marked)
  have ordinary {x y : MarkedMST.Position es bits r.tree} (e : ∃w,TreeUpper.Edge x w y) :
      edge Prod.fst f (pos x) (pos y) := by
    obtain ⟨w,h⟩ := e
    have good := in_shape r.tree .nil .nil (pos x) (pos y)
      (Or.inl (abstract_edge es bits r.tree x y w h))
    change edge id t (pos x) (pos y) at good
    rw [←fshape] at good
    exact (edge_map id Prod.fst f _ _).mp good
  intro x clear
  have start : pos x∈labels Prod.fst f := allLabels ▸ shape_all r (pos x)
  have clean : pos x∉flags f := fun h => clear (laws x h)
  have nd : (labels Prod.fst f).Nodup := allLabels ▸ shape_unique r.valid
  obtain ⟨G,short,contains⟩ := component f markSpec.2.2.1 nd (fun _ => True)
    (pos x) start clean
  have every (y : MarkedMST.Position es bits r.tree) (hy : y∈NearestMarks.deleted x) : pos y∈G := by
    obtain ⟨_,_,walk⟩ := Finset.mem_filter.mp hy
    apply contains _ (walk.lift pos (by
      intro a b step
      obtain ⟨e,ca,cb⟩ := step
      exact ⟨ordinary e,(fun h => ca (laws a h)),(fun h => cb (laws b h)),True.intro,True.intro⟩))
  have inj : Function.Injective pos := (MarkedMST.permutation es bits r).injective
  exact (Finset.card_le_card_of_injOn (t:=G.toFinset) pos (fun y hy => List.mem_toFinset.mpr (every y hy)) inj.injOn).trans_lt
    ((List.toFinset_card_le _).trans_lt short)

structure Output (es : MarkedMST.Original n m) (s : Fin n) (k : Nat) where
  bits : Vector Bool n
  marked : MarkedMST.Output es (fun v => bits[v.val]'v.isLt) s
  source : bits[s.val]'s.isLt=true
  size : (Finset.univ.filter (fun v : Fin n => bits[v.val]'v.isLt=true)).card≤1+n/k
  strict : ∀x : MarkTree.Site marked.tree,¬MarkTree.mark x→(NearestMarks.deleted x).card<k

/-- One connected original weighted multigraph and source produce the actual
weighted marked tree, minimum-tree certificate, source mark, cardinal budget,
and strict bound on every connected component after all marks are deleted. -/
noncomputable def automatic (es : MarkedMST.Original n m) (conn : Connected (tagged es))
    (s : Fin n) (k : Nat) (hk : 0<k) : Output es s k := by
  let r := MarkedMST.selectedTree es conn s
  let pick := select (shape r.tree .nil .nil) s k hk
  let bits (v : Fin n) := pick.bits[v.val]'v.isLt
  let out := MarkedMST.withMarks es bits r (four (tagged es) conn).witnessed
  refine ⟨pick.bits,out,pick.source,?_,?_⟩
  · simpa only [←shape_size r] using pick.count
  · exact surviving_size es r k bits (fun v mem => (pick.agreement v).mpr (Or.inr mem))

theorem branches (out : Output es s k) : NearestMarks.BranchesSmall out.marked.tree k :=
  fun x clear => Nat.le_of_lt (out.strict x clear)

theorem source_marked (out : Output es s k) :
    NearGraph.marked out.marked.tree (out.marked.address s) := (out.marked.marks s).mpr out.source

end UndirectedSSSP.AutomaticMarkedMST
