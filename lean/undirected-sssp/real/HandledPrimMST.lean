import HandledPrimPass
import ForestCuts
import MSTTreeBuilder

/-! The four handled passes on successive quotient graphs. Each quotient
is numbered directly from the executed pass's representative list. Pass and
cut certificates are erased, and the original input ID indexes every edge
in every quotient. -/
namespace UndirectedSSSP.HandledPrimMST

open TruncatedPrim (Site Graph Walk CutWitness Contraction Connected quotient)
open Accounting (T iterBits)

variable {n m : Nat} {W : Type*} [LinearOrder W]

omit [LinearOrder W] in
def edgeRecords (g : Graph n m W) := Vector.ofFn g.edge

omit [LinearOrder W] in
/-- Cache the edge records by their original dense IDs. -/
def materialize (g : Graph n m W) : Graph n m W := by
  let table := edgeRecords g
  have read (i : Fin m) : table.get i = g.edge i := Vector.getElem_ofFn i.isLt
  refine ⟨table.get,?_⟩
  intro i j key
  exact g.unique (by simpa only [read] using key)

omit [LinearOrder W] in
private theorem graph_eq {g h : Graph n m W} (edgeEq : g.edge = h.edge) : g = h := by
  cases g
  cases h with
  | mk edge unique =>
    dsimp at edgeEq
    subst edge
    rfl

omit [LinearOrder W] in
theorem materialize_eq (g : Graph n m W) : materialize g = g := by
  apply graph_eq
  funext i
  exact Vector.getElem_ofFn i.isLt

structure PassCertificate (g : Graph n m W) (B : Nat) (s : HandledPrimPass.State n m W) : Prop where
  unique : s.representatives.Nodup
  label : ∀ x, s.labels.get x∈s.representatives
  fixed : ∀ x∈s.representatives, s.labels.get x=x
  walks : ∀ x, Walk g s.edges x (s.labels.get x)
  cuts : ∀ i∈s.edges, CutWitness g i
  unrestricted : n≤B → s.representatives.length≤1

theorem PassCertificate.of_valid {g : Graph n m W} {B : Nat} {s : HandledPrimPass.State n m W}
    {result : TruncatedPrim.PassState g B} (good : HandledPrimPass.Valid g s result)
    (full : result.seen=Finset.univ) : PassCertificate g B s := by
  have connected (x : Site n) := result.labels.connected x (full ▸ Finset.mem_univ x)
  refine ⟨good.unique,?_,?_,?_,?_,?_⟩
  · intro x
    apply List.mem_toFinset.mp
    rw [good.roots,good.names]
    exact (connected x).1
  · intro x root
    rw [good.names]
    exact result.labels.fixed x (good.roots ▸ List.mem_toFinset.mpr root)
  · intro x
    rw [good.edges,good.names]
    exact (connected x).2
  · rw [good.edges]
    exact result.witnessed
  · intro enough
    rw [←List.toFinset_card_of_nodup good.unique,good.roots]
    exact result.unrestricted enough

theorem PassCertificate.count_le {g : Graph n m W} {B : Nat} {s : HandledPrimPass.State n m W}
    (done : PassCertificate g B s) : s.representatives.length≤n := by
  rw [←List.toFinset_card_of_nodup done.unique]
  simpa using Finset.card_le_univ s.representatives.toFinset

/-- Read a representative through the dense address table. The native pass's
representative list supplies the reverse array. -/
def compress (g : Graph n m W) {B : Nat} (s : HandledPrimPass.State n m W) (done : PassCertificate g B s) :
    Contraction g s.representatives.length s.edges := by
  let roots := s.representatives
  let forward := TruncatedPrim.numberRoots (Vector.replicate n 0) 0 roots
  let reverse : Vector (Site n) roots.length := ⟨roots.toArray,by simp⟩
  have lookup (j : Fin roots.length) : reverse.get j=roots[j.val]'j.isLt := by simp [reverse,Vector.get]
  have index (x : Site n) (member : x∈roots) : forward.get x=roots.idxOf x := by
    change (TruncatedPrim.numberRoots (Vector.replicate n 0) 0 roots)[x.val]'x.isLt=roots.idxOf x
    rw [TruncatedPrim.numbered _ _ _ done.unique,ite_eq_left member,Nat.zero_add]
  let owner (x : Site n) : Site roots.length := ⟨forward.get (s.labels.get x),by
    rw [index _ (done.label x)]
    exact List.idxOf_lt_length_iff.mpr (done.label x)⟩
  have address (x : Site n) : (owner x).val=roots.idxOf (s.labels.get x) := index _ (done.label x)
  refine ⟨owner,reverse.get,?_,?_⟩
  · intro j
    have member : reverse.get j∈roots := by rw [lookup]; exact List.getElem_mem _
    apply Fin.ext
    rw [address,done.fixed _ member,lookup]
    exact List.Nodup.idxOf_getElem done.unique j.val j.isLt
  · intro x
    have read : reverse.get (owner x)=s.labels.get x := by
      rw [lookup]
      simp only [address,List.getElem_idxOf]
    exact read.symm ▸ done.walks x

structure State (g : Graph n m W) where
  count : Nat
  kept : List (Fin m)
  contract : Contraction g count kept
  witnessed : ∀ i∈kept, CutWitness g i

def initial (g : Graph n m W) : State g :=
  ⟨n,[],⟨id,id,fun _ => rfl,fun x => .nil x⟩,by simp⟩

def runPass (g : Graph n m W) (B : Nat) : HandledPrimPass.State n m W :=
  let cached := materialize g
  HandledPrimPass.pass cached (TruncatedPrim.rows cached) B (HeapDegreeHistory.bucketCapacity B)

theorem runPass_eq (g : Graph n m W) (B : Nat) :
    runPass g B = HandledPrimPass.pass g (TruncatedPrim.rows g) B (HeapDegreeHistory.bucketCapacity B) :=
  congrArg (fun cached => HandledPrimPass.pass cached (TruncatedPrim.rows cached) B
    (HeapDegreeHistory.bucketCapacity B)) (materialize_eq g)

theorem runPass_certified (g : Graph n m W) (conn : Connected g) (B : Nat) : PassCertificate g B (runPass g B) := by
  obtain ⟨_,valid,full⟩ := HandledPrimPass.checked_pass g (TruncatedPrim.rows g) conn B
  rw [runPass_eq]
  exact PassCertificate.of_valid valid full

def advance (g : Graph n m W) (connected : Connected g) (s : State g) (B : Nat) : State g := by
  let h := quotient g s.contract.owner
  have conn := TruncatedPrim.connected_quotient g connected s.contract.owner (fun j => ⟨_,s.contract.inverse j⟩)
  let run := runPass h B
  have done := runPass_certified h conn B
  let c := compress h run done
  let ids := run.edges++s.kept
  refine ⟨run.representatives.length,ids,⟨c.owner ∘ s.contract.owner,s.contract.rep ∘ c.rep,?_,?_⟩,?_⟩
  · intro j
    simp only [Function.comp_apply,s.contract.inverse,c.inverse]
  · intro x
    exact (TruncatedPrim.widen (List.subset_append_right run.edges s.kept) (s.contract.path x)).append
      (TruncatedPrim.lift_walk g s.contract (c.path (s.contract.owner x)))
  · intro i label
    rcases List.mem_append.mp label with here | earlier
    · exact TruncatedPrim.lift_cut g _ (done.cuts i here)
    · exact s.witnessed i earlier

theorem advance_count (g : Graph n m W) (connected : Connected g)
    (s : State g) (B : Nat) : (advance g connected s B).count≤s.count ∧
      (s.count≤B → (advance g connected s B).count≤1) := by
  let h := quotient g s.contract.owner
  have conn := TruncatedPrim.connected_quotient g connected s.contract.owner (fun j => ⟨_,s.contract.inverse j⟩)
  have done := runPass_certified h conn B
  exact ⟨done.count_le,done.unrestricted⟩

def four (g : Graph n m W) (connected : Connected g) : State g :=
  let a := advance g connected (initial g) (T n)
  let b := advance g connected a (iterBits 2 n)
  let c := advance g connected b (iterBits 1 n)
  advance g connected c n

theorem four_count (g : Graph n m W) (connected : Connected g) : (four g connected).count≤1 := by
  let a := advance g connected (initial g) (T n)
  let b := advance g connected a (iterBits 2 n)
  let c := advance g connected b (iterBits 1 n)
  have one := (advance_count g connected (initial g) (T n)).1
  have two := (advance_count g connected a (iterBits 2 n)).1
  have three := (advance_count g connected b (iterBits 1 n)).1
  exact (advance_count g connected c n).2 (three.trans (two.trans one))

omit [LinearOrder W] in
private theorem flip {g : Graph n m W} {ids : List (Fin m)} {x y : Site n} (p : Walk g ids x y) :
    Walk g ids y x := by
  apply Kruskal.reverse_path (r := TruncatedPrim.arc g ids) _ p
  rintro u v ⟨⟨i,dir⟩,mem,rfl,rfl⟩
  refine ⟨(i,!dir),mem,?_,?_⟩ <;> cases dir <;> rfl

theorem spanning (g : Graph n m W) (connected : Connected g) (x y : Site n) :
    Walk g (four g connected).kept x y := by
  let result := four g connected
  have atMost : result.count≤1 := four_count g connected
  have same : result.contract.owner x=result.contract.owner y := by
    apply Fin.ext
    have ax := (result.contract.owner x).isLt
    have ay := (result.contract.owner y).isLt
    omega
  have left := result.contract.path x
  rw [same] at left
  exact left.append (flip (result.contract.path y))

theorem exact_forest (g : Graph n m W) (connected : Connected g) (i : Fin m) :
    i∈(four g connected).kept ↔ g.edge i∈Kruskal.forest (TruncatedPrim.input g) := by
  let f := four g connected
  apply ForestCuts.fixed g f.kept _ (fun _ => spanning g connected _ _) i
  intro j used
  obtain ⟨S,p,rfl,cross,least⟩ := f.witnessed j used
  exact TruncatedPrim.safe_minimum g S p cross least

/-- Root the executed MST using the current graph's original incidence IDs. -/
def rooted (g : Graph n m W) (connected : Connected g) (source : Site n) :
    MSTTreeBuilder.Rooted g (four g connected).kept source :=
  let f := four g connected
  MSTTreeBuilder.rooted g (TruncatedPrim.rows g) f.kept source (spanning g connected source)

end UndirectedSSSP.HandledPrimMST
