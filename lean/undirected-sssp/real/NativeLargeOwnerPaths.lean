import NativeLargeOwners

/-! The dense physical owner records are constant on every retained
edge of the marked quotient. Each such edge is an original MST edge
and both of its endpoint arms really terminate at the same pivot. -/
noncomputable section
namespace UndirectedSSSP.NativeLargeOwnerPaths
open scoped NNReal
open NativeLargePivots (Stage)
open NativeLargeOwners (arms sites kept positions)
open OriginalSSSP (Edges)
open TruncatedPrim (Connected Walk Dart)
open ReferenceFineMetrics (Trail)
variable {n m j : Nat} {es : Edges n m} {conn : Connected (OriginalLocal.tagged es)} {s : Fin n} (p : Stage es conn s j)

abbrev host (x : Fin n) := (sites p).get (arms p x).owner

private theorem trail {r vs ids} (path : Trail es (kept p) p.marked.get r vs ids) :
    Walk (OriginalLocal.tagged es) (kept p) r.item.host r.item.record.site := by
  induction path with
  | root => exact .nil _
  | @step q vs ds x i prior row keep off ih =>
    obtain ⟨_,look,_,ends⟩ := row
    obtain rfl := Option.some.inj look
    apply ih.append
    rcases ends with ⟨l,r⟩|⟨l,r⟩
    · exact .cons ⟨(i,false),keep,l,r⟩ (.nil _)
    · exact .cons ⟨(i,true),keep,r,l⟩ (.nil _)

theorem path (x : Fin n) :
    p.marked.get (host p x)=true ∧ Walk (OriginalLocal.tagged es) (kept p) (host p x) x := by
  let slots := ReferenceFineMetrics.table es (kept p) p.marked.get
  obtain ⟨r,where_,site,vs,ds,route,_⟩ := NativeLargeOwners.raw p x
  have read : slots.get x=some r := where_
  have exists_ : (slots.get x).isSome := by simp [read]
  let record := (slots.get x).get exists_
  have atR : record=r := Option.get_of_mem _ read
  obtain ⟨k,atK,lookup⟩ := NativeLargeOwners.present p route.marked
  have hit : (positions p).get record.item.host=some k := by rw [atR,lookup]
  have yes : ((positions p).get record.item.host).isSome := by simp [hit]
  have same : host p x=r.item.host := by
    change (sites p).get (((positions p).get record.item.host).get yes)=r.item.host
    rw [Option.get_of_mem yes hit,atK]
  exact ⟨same.symm ▸ route.marked,same.symm ▸ site ▸ trail p route⟩

private theorem reverse {x y} (w : Walk (OriginalLocal.tagged es) (kept p) x y) :
    Walk (OriginalLocal.tagged es) (kept p) y x := by
  apply Kruskal.reverse_path _ w
  rintro u v ⟨⟨i,b⟩,mem,rfl,rfl⟩; exact ⟨(i,!b),mem,by cases b <;> rfl,by cases b <;> rfl⟩

theorem marked {x : Fin n} (root : p.marked.get x=true) : host p x=x :=
  ReferenceFineMinimax.marked_walk_unique (ReferenceMarkedForest.first_connected es p.marked.get s conn)
    (path p x).1 root (path p x).2

theorem constant (i : Fin m) (member : i∈kept p) : (arms p (es.get i).left).owner=(arms p (es.get i).right).owner := by
  let x := (es.get i).left
  let y := (es.get i).right
  have edge : Walk (OriginalLocal.tagged es) (kept p) x y := .cons ⟨(i,false),member,rfl,rfl⟩ (.nil _)
  have out := (path p x).2.append (edge.append (reverse p (path p y).2))
  have eq := ReferenceFineMinimax.marked_walk_unique (ReferenceMarkedForest.first_connected es p.marked.get s conn)
    (path p x).1 (path p y).1 out
  have lhs := NativeLargeOwners.address p (arms p x).owner
  have rhs := NativeLargeOwners.address p (arms p y).owner
  exact Option.some.inj (lhs.symm.trans ((congrArg (positions p).get eq).trans rhs))

end UndirectedSSSP.NativeLargeOwnerPaths
