import NativeGroupProjection
import NativeProjectedOrder

/-! The actual cheap graph: one LCA query per nontrivial occurrence,
one shared component sweep and sparse join, then a linear filter retaining
the original occurrence number and the two actual child pointers. -/
noncomputable section
namespace UndirectedSSSP.NativeSparseGroupGraph
open NativeMergeHierarchy (Link Class Acyclic)
open NativeCatalogBoundaries (catalog cut)
open NativeGroupKeys (Member)
open NativeGroupProjection (address owners place)
open NativeBucketQueries (Ask)
open NativeIntegerRouting (Request)
open NativeCheapSiblingOrder (CheapRow indexed)
variable {n v b d k : Nat} {I D : Type*} [LinearOrder D]

def requests (embed : Fin v → Fin n) (data : Vector (ShadowCompiler.Row (Fin v) D) d) :=
  (List.finRange d).map (fun i => (⟨i,embed (data.get i).tail,embed (data.get i).head⟩ : Request n (Fin d)))

omit [LinearOrder D] in
theorem numbered (embed : Fin v → Fin n) (data : Vector (ShadowCompiler.Row (Fin v) D) d) :
    ((requests embed data).map Request.id).Nodup := by
  simp only [requests,List.map_map]
  change ((List.finRange d).map (fun i : Fin d => i)).Nodup
  exact (List.nodup_finRange d).map (fun _ _ equal => equal)

omit [LinearOrder D] in
theorem ask_origin (idx : NativeForestLCA.Index n k) (r : Request n (Fin d)) (q : Ask n b (Fin d))
    (made : NativePreQueries.ask idx r=some q) : q.id=r.id ∧ q.tail=r.tail ∧ q.head=r.head := by
  by_cases eq : r.tail=r.head
  · simp [NativePreQueries.ask,eq] at made
  · cases found : NativeForestLCA.query idx r.tail r.head <;>
      simp only [NativePreQueries.ask,eq,ite_false,found,Option.some.injEq] at made <;>
      subst q <;> exact ⟨rfl,rfl,rfl⟩

omit [LinearOrder D] in
theorem query_origin (rows : List (Link n I (Fin b))) (embed : Fin v → Fin n)
    (data : Vector (ShadowCompiler.Row (Fin v) D) d) (q : Ask n b (Fin d))
    (present : q∈NativePreQueries.queries rows (requests embed data)) :
    q.tail=embed (data.get q.id).tail ∧ q.head=embed (data.get q.id).head := by
  obtain ⟨r,mem,made⟩ := List.mem_filterMap.mp present
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp mem
  obtain ⟨id,left,right⟩ := ask_origin (NativeIntegerRouting.index rows) _ q made
  simpa only [id] using And.intro left right

structure Arc (rows : List (Link n I (Fin b))) (d : Nat) where
  id : Fin d
  boundary : Fin (b+1)
  tail : Member rows
  head : Member rows

def cheap (rows : List (Link n I (Fin b))) (data : Vector (ShadowCompiler.Row (Fin v) D) d)
    (a : Arc rows d) : CheapRow v ((catalog rows).slots+1) D :=
  ⟨data.get a.id,address rows a.tail,address rows a.head⟩

def emit (rows : List (Link n I (Fin b))) (height : Fin (b+1) → D)
    (data : Vector (ShadowCompiler.Row (Fin v) D) d)
    (matched : Vector (Option (Member rows)) (d+d)) (q : Ask n b (Fin d)) : Option (Arc rows d) :=
  if (data.get q.id).cost<height q.cut then
    match matched.get (NativeRoutingIds.slot (q.id,false)),matched.get (NativeRoutingIds.slot (q.id,true)) with
    | some a,some z => if address rows a=address rows z then none else some ⟨q.id,q.cut,a,z⟩
    | _,_ => none
  else none

def run (rows : List (Link n I (Fin b))) (embed : Fin v → Fin n) (height : Fin (b+1) → D)
    (data : Vector (ShadowCompiler.Row (Fin v) D) d) : List (Arc rows d) :=
  let qs := NativePreQueries.queries rows (requests embed data)
  let matched := NativeGroupMatch.run rows qs
  qs.filterMap (emit rows height data matched)

def graph (rows : List (Link n I (Fin b))) (embed : Fin v → Fin n) (height : Fin (b+1) → D)
    (data : Vector (ShadowCompiler.Row (Fin v) D) d) :=
  (run rows embed height data).map (cheap rows data)

theorem retained (rows : List (Link n I (Fin b))) (embed : Fin v → Fin n) (height : Fin (b+1) → D)
    (data : Vector (ShadowCompiler.Row (Fin v) D) d) (a : Arc rows d) (present : a∈run rows embed height data) :
    (data.get a.id).cost<height a.boundary ∧ cut rows a.tail=a.boundary ∧ cut rows a.head=a.boundary ∧
      embed (data.get a.id).tail∈a.tail.val.tree.leaves ∧ embed (data.get a.id).head∈a.head.val.tree.leaves ∧
      address rows a.tail≠address rows a.head := by
  obtain ⟨q,mem,made⟩ := List.mem_filterMap.mp present
  obtain ⟨left,right,readL,readR,cutL,cutR,leafL,leafR⟩ :=
    NativeGroupMatch.complete rows (requests embed data) (numbered embed data) q mem
  obtain ⟨tailAt,headAt⟩ := query_origin rows embed data q mem
  by_cases low : (data.get q.id).cost<height q.cut
  · by_cases eq : address rows left=address rows right
    · simp [emit,low,readL,readR,eq] at made
    · have exact_ : (⟨q.id,q.cut,left,right⟩ : Arc rows d)=a := by
        simpa [emit,low,readL,readR,eq] using made
      subst a
      exact ⟨low,cutL,cutR,tailAt ▸ leafL,headAt ▸ leafR,eq⟩
  · simp [emit,low] at made

theorem count (rows : List (Link n I (Fin b))) (embed : Fin v → Fin n) (height : Fin (b+1) → D)
    (data : Vector (ShadowCompiler.Row (Fin v) D) d) : (graph rows embed height data).length≤d := by
  have bound := (List.length_filterMap_le (emit rows height data
    (NativeGroupMatch.run rows (NativePreQueries.queries rows (requests embed data))))
    (NativePreQueries.queries rows (requests embed data))).trans (NativePreQueries.count rows (requests embed data))
  simpa only [graph,run,List.length_map,requests,List.length_finRange] using bound

theorem sound (rows : List (Link n I (Fin b))) (embed : Fin v → Fin n) (height : Fin (b+1) → D)
    (data : Vector (ShadowCompiler.Row (Fin v) D) d) (qs : List (Ask n b Q))
    (e : CheapRow v ((catalog rows).slots+1) D) (present : e∈graph rows embed height data) :
    ∃i h,e.old=data.get i ∧ e.old.cost<height h ∧ (owners rows).get e.tail=h ∧ (owners rows).get e.head=h ∧
      place rows qs h (embed e.old.tail)=some e.tail ∧ place rows qs h (embed e.old.head)=some e.head ∧ e.tail≠e.head := by
  obtain ⟨a,mem,rfl⟩ := List.mem_map.mp present
  obtain ⟨low,cutL,cutR,leafL,leafR,different⟩ := retained rows embed height data a mem
  refine ⟨a.id,a.boundary,rfl,low,?_,?_,?_,?_,different⟩
  · exact (NativeGroupProjection.owner_at rows a.tail).trans cutL
  · exact (NativeGroupProjection.owner_at rows a.head).trans cutR
  · exact NativeGroupProjection.placed rows qs a.boundary _ a.tail cutL leafL
  · exact NativeGroupProjection.placed rows qs a.boundary _ a.head cutR leafR

theorem acyclic {C : Type*} [DecidableEq C] (rows : List (Link n I (Fin b)))
    (embed : Fin v → Fin n) (height : Fin (b+1) → D)
    (data : Vector (ShadowCompiler.Row (Fin v) D) d) (p : ShadowCompiler.Input v k C D)
    (geometry : ShadowCompiler.Geometry p) (original : ∀i,data.get i∈p.rows)
    (quotient : ∀h,(∃i,(data.get i).cost<height h) → ∀x y,
      Class (NativeIntegerRouting.state rows) (·<h.val) (embed x) (embed y) ↔
        ShadowCompiler.identify p (height h) x=ShadowCompiler.identify p (height h) y) :
    Acyclic (indexed (graph rows embed height data) false) := by
  let es := graph rows embed height data
  let owner := (owners rows).get
  let qs : List (Ask n b Unit) := []
  have exact_ := sound rows embed height data qs
  apply NativeProjectedOrder.together owner es
  · intro e present
    obtain ⟨i,h,old,low,left,right,_⟩ := exact_ e present
    exact left.trans right.symm
  · intro h x y edge back
    obtain ⟨first,seen,_,_⟩ := (NativeCheapSiblingOrder.indexed_exact _ false x y).mp edge
    have firstMem : first∈es ∧ owner first.tail=h := by
      simpa only [NativeProjectedOrder.group,List.mem_filter,decide_eq_true_eq] using seen
    obtain ⟨i,h₀,old,low,left,_,_⟩ := exact_ first firstMem.1
    have same : h₀=h := left.symm.trans firstMem.2
    have cheapAt : (data.get i).cost<height h := by rw [←old,←same];exact low
    apply NativeProjectedOrder.acyclic p geometry (height h)
      (fun x => place rows qs h (embed x)) (NativeProjectedOrder.group owner es h) _ _ x y edge back
    · intro e present
      have mem : e∈es ∧ owner e.tail=h := by
        simpa only [NativeProjectedOrder.group,List.mem_filter,decide_eq_true_eq] using present
      obtain ⟨j,h₁,old,low,left,right,atL,atR,different⟩ := exact_ e mem.1
      have same : h₁=h := left.symm.trans mem.2
      rw [same] at low atL atR
      exact ⟨old ▸ original j,low,atL,atR,different⟩
    · intro a z u w atA atZ
      exact (NativeGroupProjection.classes rows qs h (embed a) (embed z) u w atA atZ).trans
        (quotient h ⟨i,cheapAt⟩ a z)

end UndirectedSSSP.NativeSparseGroupGraph
