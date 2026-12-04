import NativePreQueries
import NativePairJoinIndex
import NativeRoutingIds

/-! Match the actual native component responses to the unique numbered
child descriptors. One sparse pair join answers both endpoints of every
planning request, including repeated parallel occurrences. -/
noncomputable section
namespace UndirectedSSSP.NativeGroupMatch
open NativeMergeHierarchy (Link)
open NativeBucketQueries (Ask)
open NativeCatalogBoundaries (catalog cut)
open NativeGroupKeys (Member)
open NativeRoutingIds (slot)
variable {n b d : Nat} {I : Type*}

abbrev Results (rows : List (Link n I (Fin b))) (d : Nat) :=
  Vector (Option (Fin n × Fin n)) ((catalog rows).slots+d)
abbrev Entry (rows : List (Link n I (Fin b))) (d : Nat) :=
  NativePairJoin.Entry (b+1) n (Member rows) (Fin (d+d))

def endpoint (q : Ask n b (Fin d)) (side : Bool) := if side then q.head else q.tail

def observed (rows : List (Link n I (Fin b))) (results : Results rows d) (q : Ask n b (Fin d)) (side : Bool) :=
  let found := (results.get (q.id.natAdd (catalog rows).slots)).getD (q.tail,q.head)
  if side then found.2 else found.1

def binding (rows : List (Link n I (Fin b))) (results : Results rows d) (a : Member rows) : Entry rows d :=
  ⟨NativeGroupRequests.groupKey rows results a,.inl a⟩

def request (rows : List (Link n I (Fin b))) (results : Results rows d) (q : Ask n b (Fin d)) (side : Bool) : Entry rows d :=
  ⟨(q.cut,observed rows results q side),.inr (slot (q.id,side))⟩

def entries (rows : List (Link n I (Fin b))) (results : Results rows d) (extra : List (Ask n b (Fin d))) :=
  (catalog rows).entries.attach.map (binding rows results)++
    extra.flatMap (fun q => [request rows results q false,request rows results q true])

theorem binding_mem (rows : List (Link n I (Fin b))) (results : Results rows d) (extra : List (Ask n b (Fin d))) (a : Member rows) :
    binding rows results a∈entries rows results extra :=
  List.mem_append_left _ (List.mem_map.mpr ⟨a,List.mem_attach _ _,rfl⟩)

theorem request_mem (rows : List (Link n I (Fin b))) (results : Results rows d) (extra : List (Ask n b (Fin d)))
    (q : Ask n b (Fin d)) (present : q∈extra) (side : Bool) : request rows results q side∈entries rows results extra := by
  apply List.mem_append_right
  apply List.mem_flatMap.mpr
  refine ⟨q,present,?_⟩
  cases side <;> simp

theorem origin (rows : List (Link n I (Fin b))) (results : Results rows d) (extra : List (Ask n b (Fin d)))
    (e : Entry rows d) (seen : e∈entries rows results extra) :
    (∃a,e=binding rows results a) ∨ (∃q∈extra,∃side,e=request rows results q side) := by
  rcases List.mem_append.mp seen with bound|asked
  · obtain ⟨a,_,rfl⟩ := List.mem_map.mp bound
    exact .inl ⟨a,rfl⟩
  · obtain ⟨q,present,one⟩ := List.mem_flatMap.mp asked
    rcases List.mem_cons.mp one with eq|one
    · exact .inr ⟨q,present,false,eq⟩
    · exact .inr ⟨q,present,true,List.mem_singleton.mp one⟩

theorem binding_origin (rows : List (Link n I (Fin b))) (results : Results rows d) (extra : List (Ask n b (Fin d)))
    (e : Entry rows d) (seen : e∈entries rows results extra) (a : Member rows) (tag : e.payload=.inl a) :
    e=binding rows results a := by
  rcases origin rows results extra e seen with ⟨v,rfl⟩|⟨q,_,side,rfl⟩
  · have same : v=a := Sum.inl.inj tag
    rw [same]
  · cases tag

theorem request_unique (rows : List (Link n I (Fin b))) (results : Results rows d) (extra : List (Ask n b (Fin d)))
    (numbered : (extra.map Ask.id).Nodup) (q : Ask n b (Fin d)) (present : q∈extra) (side : Bool)
    (e : Entry rows d) (seen : e∈entries rows results extra) (tag : e.payload=.inr (slot (q.id,side))) :
    e=request rows results q side := by
  rcases origin rows results extra e seen with ⟨v,rfl⟩|⟨r,atR,flag,rfl⟩
  · cases tag
  · have same := NativeRoutingIds.slot_injective (Sum.inr.inj tag)
    have ids := congrArg Prod.fst same
    have flags := congrArg Prod.snd same
    obtain rfl := List.inj_on_of_nodup_map numbered atR present ids
    obtain rfl := flags
    rfl

theorem coherent (rows : List (Link n I (Fin b))) (extra : List (Ask n b (Fin d)))
    (numbered : (extra.map Ask.id).Nodup) :
    NativePairJoin.Consistent (entries rows (NativeGroupRequests.build rows extra) extra) := by
  intro e seen f present a z atA atZ same
  rw [binding_origin rows _ extra e seen a atA,binding_origin rows _ extra f present z atZ] at same
  change NativeGroupRequests.groupKey rows (NativeGroupRequests.build rows extra) a=
    NativeGroupRequests.groupKey rows (NativeGroupRequests.build rows extra) z at same
  rw [NativeGroupRequests.key_read rows extra numbered a,NativeGroupRequests.key_read rows extra numbered z] at same
  exact NativeGroupKeys.unique rows _ same

theorem observed_read (rows : List (Link n I (Fin b))) (extra : List (Ask n b (Fin d)))
    (numbered : (extra.map Ask.id).Nodup) (q : Ask n b (Fin d)) (present : q∈extra) (side : Bool) :
    observed rows (NativeGroupRequests.build rows extra) q side=
      NativeBucketReceipts.representative rows (NativeGroupRequests.queries rows extra) q.cut.val (endpoint q side) := by
  unfold observed
  rw [NativeGroupRequests.request_read rows extra numbered q present]
  cases side <;> rfl

theorem key_match (rows : List (Link n I (Fin b))) (extra : List (Ask n b (Fin d)))
    (numbered : (extra.map Ask.id).Nodup) (q : Ask n b (Fin d)) (present : q∈extra) (side : Bool)
    (a : Member rows) (boundary : cut rows a=q.cut) (inside : endpoint q side∈a.val.tree.leaves) :
    (request rows (NativeGroupRequests.build rows extra) q side).key=
      (binding rows (NativeGroupRequests.build rows extra) a).key := by
  change (q.cut,observed rows (NativeGroupRequests.build rows extra) q side)=
    NativeGroupRequests.groupKey rows (NativeGroupRequests.build rows extra) a
  rw [NativeGroupRequests.key_read rows extra numbered a]
  apply Prod.ext boundary.symm
  rw [observed_read rows extra numbered q present side]
  have named := (NativeGroupKeys.identifies rows (NativeGroupRequests.queries rows extra) a (endpoint q side)).mpr inside
  rw [boundary] at named
  exact named.symm

def run (rows : List (Link n I (Fin b))) (extra : List (Ask n b (Fin d))) :=
  let results := NativeGroupRequests.build rows extra
  NativePairJoinIndex.build (entries rows results extra)

theorem read (rows : List (Link n I (Fin b))) (extra : List (Ask n b (Fin d)))
    (numbered : (extra.map Ask.id).Nodup) (q : Ask n b (Fin d)) (present : q∈extra) (side : Bool)
    (a : Member rows) (boundary : cut rows a=q.cut) (inside : endpoint q side∈a.val.tree.leaves) :
    (run rows extra).get (slot (q.id,side))=some a := by
  apply NativePairJoinIndex.read _ (coherent rows extra numbered)
    (request rows (NativeGroupRequests.build rows extra) q side)
    (request_mem rows _ extra q present side) _ rfl
    (binding rows (NativeGroupRequests.build rows extra) a) (binding_mem rows _ extra a) a rfl
    (key_match rows extra numbered q present side a boundary inside)
  intro e seen tag
  rw [request_unique rows _ extra numbered q present side e seen tag]

theorem complete (rows : List (Link n I (Fin b))) (rs : List (NativeIntegerRouting.Request n (Fin d)))
    (numbered : (rs.map NativeIntegerRouting.Request.id).Nodup)
    (q : Ask n b (Fin d)) (present : q∈NativePreQueries.queries rows rs) :
    ∃a z : Member rows,(run rows (NativePreQueries.queries rows rs)).get (slot (q.id,false))=some a ∧
      (run rows (NativePreQueries.queries rows rs)).get (slot (q.id,true))=some z ∧
      cut rows a=q.cut ∧ cut rows z=q.cut ∧ q.tail∈a.val.tree.leaves ∧ q.head∈z.val.tree.leaves := by
  obtain ⟨a,z,ac,zc,ax,zy⟩ := NativePreQueries.covered rows rs q present
  have uniq := NativePreQueries.unique rows rs numbered
  exact ⟨a,z,read rows _ uniq q present false a ac ax,read rows _ uniq q present true z zc zy,ac,zc,ax,zy⟩

theorem count (rows : List (Link n I (Fin b))) (results : Results rows d) (extra : List (Ask n b (Fin d))) :
    (entries rows results extra).length=(catalog rows).entries.length+2*extra.length := by
  simp [entries,List.length_flatMap,List.map_const',Nat.mul_comm]

end UndirectedSSSP.NativeGroupMatch
