import AutomaticMarkedMST
import MarkOctaves

/-! Full nearest-mark preprocessing in the original input numbering. The same
four-pass tree may be refilled with any superset of its initial marks. -/
namespace UndirectedSSSP.OriginalMarks
open TruncatedPrim MSTTreeBuilder
open scoped NNReal
open UndirectedSSSP.Hardening (Walk)

abbrev W := TreeUpper.W
abbrev Original := MarkedMST.Original

/-- Both physical directions retain their original record index. -/
def Arc (es : Original n m) (x : Fin n) (w : W) (y : Fin n) :=
  ∃i,(es i).cost=w ∧ (((es i).x=x ∧ (es i).y=y) ∨ ((es i).y=x ∧ (es i).x=y))

theorem reverse {es : Original n m} (e : Arc es x w y) : Arc es y w x := by
  obtain ⟨i,p,d⟩ := e; refine ⟨i,p,?_⟩; tauto

private theorem numbered (es : Original n m) (addr : Fin n ≃ Fin h) (x y : Fin n) (w : W) :
    Kruskal.edges (MarkedMST.reindex es addr) (addr x) w (addr y) ↔ Arc es x w y := by
  constructor
  · rintro ⟨e,member,p,dirs⟩
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp member
    refine ⟨i,p.symm,?_⟩
    rcases dirs with ⟨a,b⟩|⟨a,b⟩
    · exact Or.inl ⟨addr.injective a.symm,addr.injective b.symm⟩
    · exact Or.inr ⟨addr.injective a.symm,addr.injective b.symm⟩
  · rintro ⟨i,p,dirs⟩
    let e : Kruskal.Edge (Fin h) W := ⟨addr (es i).x,(es i).cost,addr (es i).y⟩
    refine ⟨e,List.mem_map.mpr ⟨i,by simp,rfl⟩,p.symm,?_⟩
    rcases dirs with ⟨a,b⟩|⟨a,b⟩
    · exact Or.inl ⟨congrArg addr a.symm,congrArg addr b.symm⟩
    · exact Or.inr ⟨congrArg addr a.symm,congrArg addr b.symm⟩

def Nearest (es : Original n m) (bits : Fin n→Bool) (x : Fin n) (p : W) :=
  (∃q,bits q=true ∧ Walk (Arc es) x q p) ∧
  ∀q w,bits q=true→Walk (Arc es) x q w→p≤w

private theorem backwards {es : Original n m} {x y : Fin n} (p : TreeUpper.Route (Arc es) x y l w) :
    Walk (Arc es) y x w := by
  induction p with
  | nil => exact .nil
  | cons edge before ih => simpa only [add_comm] using Walk.snoc ih (reverse edge)

private theorem forwards {es : Original n m} {x y : Fin n} (p : Walk (Arc es) x y w) :
    ∃l,TreeUpper.Route (Arc es) y x l w := by
  induction p with
  | nil => exact ⟨_,.nil _⟩
  | snoc _ edge ih =>
    obtain ⟨l,route⟩ := ih
    exact ⟨_,by simpa only [add_comm] using TreeUpper.Route.cons (reverse edge) route⟩

private theorem faithful {es : Original n m} {bits : Fin n→Bool} {s : Fin n}
    (out : MarkedMST.Output es bits s) (x : Fin n) (p : W) :
    NearGraph.MarkPath (MarkedMST.reindex es out.address) (out.address x) p ↔
      ∃q,bits q=true ∧ Walk (Arc es) x q p := by
  let f := out.address
  constructor
  · rintro ⟨q,marked,l,path⟩
    refine ⟨f.symm q,(out.marks _).mp (by simpa [f] using marked),?_⟩
    have convert {a b : NearGraph.V out.tree} {v : W}
        (e : Kruskal.edges (MarkedMST.reindex es f) a v b) : Arc es (f.symm a) v (f.symm b) :=
      (numbered es f _ _ _).mp (by simpa using e)
    have native := path.lift f.symm (fun {_ _ _} e => convert e)
    simpa [f] using backwards native
  · rintro ⟨q,marked,walk⟩
    obtain ⟨l,route⟩ := forwards walk
    exact ⟨f q,(out.marks q).mpr marked,l,route.lift f (fun {_ _ _} e => (numbered es f _ _ _).mpr e)⟩

/-- Each output price is read at the original vertex's cached tree address. -/
noncomputable def prices (es : Original n m) {bits : Fin n→Bool} {s : Fin n}
    (out : MarkedMST.Output es bits s) (k : Nat) : Fin n→W :=
  let edges := MarkedMST.reindex es out.address
  let done := NearCalendar.solve edges k (MarkOctaves.base edges k)
  fun v => done.label (out.address v)

/-- One concrete nearest-mark calendar, including its locally computed
numeric octaves, produces attained least prices on original edge IDs. -/
theorem prices_exact (es : Original n m) (pos : ∀i,0<(es i).cost) {bits : Fin n→Bool} {s : Fin n}
    (out : MarkedMST.Output es bits s) (source : bits s=true) (k : Nat) (hk : 0<k)
    (small : NearestMarks.BranchesSmall out.tree k) (x : Fin n) : Nearest es bits x (prices es out k x) := by
  have hasMark : ∃q : MarkTree.Site out.tree,MarkTree.mark q :=
    ⟨(NearGraph.number out.tree).symm (out.address s),(out.marks s).mpr source⟩
  have positive : NearCalendar.Positive (MarkedMST.reindex es out.address) := by
    intro e he; obtain ⟨i,_,rfl⟩ := List.mem_map.mp he; exact pos i
  have exactPrice := MarkOctaves.exact_nearest out.mst hasMark hk small positive (out.address x)
  refine ⟨(faithful out _ _).mp exactPrice.2.1,?_⟩
  intro q w marked walk
  exact exactPrice.2.2 w ((faithful out _ _).mpr ⟨q,marked,walk⟩)

structure Prepared (es : Original n m) (s : Fin n) (k : Nat) where
  ids : List (Fin m)
  tree : Rooted (tagged es) ids s
  cuts : ∀i∈ids,CutWitness (tagged es) i
  pick : AutomaticMarkedMST.Selection (AutomaticMarkedMST.shape tree.tree .nil .nil) s k

noncomputable def prepare (es : Original n m) (conn : Connected (tagged es)) (s : Fin n) (k : Nat) (hk : 0<k) :
    Prepared es s k := by
  let r := MarkedMST.selectedTree es conn s
  exact ⟨_,r,(four (tagged es) conn).witnessed,AutomaticMarkedMST.select _ s k hk⟩

def selected {es : Original n m} {s : Fin n} {k : Nat} (p : Prepared es s k) (v : Fin n) :=
  p.pick.bits[v.val]'v.isLt

structure Table (es : Original n m) (bits : Fin n→Bool) (k : Nat) (s : Fin n) where
  data : MarkedMST.Output es bits s
  branches : NearestMarks.BranchesSmall data.tree k
  label : Fin n→W
  exact : ∀v,Nearest es bits v (label v)

/-- Run the actual numeric-octave calendar after inserting any extra marks
on the *same* physical tree. The original source and old marks persist. -/
noncomputable def refill {es : Original n m} {s : Fin n} {k : Nat} (p : Prepared es s k)
    (pos : ∀i,0<(es i).cost) (hk : 0<k) (bits : Fin n→Bool) (keep : ∀v,selected p v=true→bits v=true) :
    Table es bits k s := by
  let out := MarkedMST.withMarks es bits p.tree p.cuts
  have small : NearestMarks.BranchesSmall out.tree k := fun x clear =>
    (AutomaticMarkedMST.surviving_size es p.tree k bits (fun v h =>
      keep v ((p.pick.agreement v).mpr (Or.inr h))) x clear).le
  exact ⟨out,small,prices es out k,prices_exact es pos out (keep s p.pick.source) k hk small⟩

noncomputable def first {es : Original n m} {s : Fin n} {k : Nat} (p : Prepared es s k)
    (pos : ∀i,0<(es i).cost) (hk : 0<k) : Table es (selected p) k s :=
  refill p pos hk _ (fun _ h => h)

end UndirectedSSSP.OriginalMarks
