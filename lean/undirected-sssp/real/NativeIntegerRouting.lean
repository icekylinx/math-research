import NativeForestCuts
import NativeBucketReceipts

/-! Each requested pair consults the shared integer LCA index once.
Its two component observations straddle its own meeting bucket; pairs
in different roots need only the final boundary. -/
noncomputable section
namespace UndirectedSSSP.NativeIntegerRouting
open NativeMergeHierarchy (Link Class)
open NativeBucketQueries (levels Ask)
variable {n b : Nat} {I A : Type*}

def state (rows : List (Link n I (Fin b))) := NativeIntegerMerge.build (levels b) rows
def index (rows : List (Link n I (Fin b))) := NativeForestLCA.prepare (NativeForestLCA.trees (state rows))
def locate (rows : List (Link n I (Fin b))) (x y : Fin n) := NativeForestLCA.query (index rows) x y

theorem ascending (i j : Fin b) (h : i≤j) : (levels b).get i≤(levels b).get j := by
  rw [NativeBucketQueries.levels_read,NativeBucketQueries.levels_read]
  exact h

theorem good (rows : List (Link n I (Fin b))) : NativeMergeHierarchy.Valid (state rows) :=
  NativeMergeHierarchy.build_valid _

theorem ordered (rows : List (Link n I (Fin b))) (t) (mem : t∈NativeMergeHierarchy.forest (state rows)) :
    t.Ordered := NativeMergeHierarchy.forest_ordered _ (NativeIntegerMerge.sorted _ _ ascending) mem

theorem spec (rows : List (Link n I (Fin b))) (allow : Nat → Prop)
    (down : ∀{a c},a≤c → allow c → allow a) (x y : Fin n) (apart : x≠y) :
    Class (state rows) allow x y ↔ ∃h,locate rows x y=some h ∧ allow h :=
  NativeForestCuts.cached _ (good rows) (ordered rows) allow down x y apart

theorem found (rows : List (Link n I (Fin b))) (allow : Nat → Prop)
    (down : ∀{a c},a≤c → allow c → allow a) (x y : Fin n) (apart : x≠y)
    (h : Nat) (read : locate rows x y=some h) : Class (state rows) allow x y ↔ allow h := by
  rw [spec rows allow down x y apart,read]
  simp

theorem outside (rows : List (Link n I (Fin b))) (allow : Nat → Prop)
    (down : ∀{a c},a≤c → allow c → allow a) (x y : Fin n) (apart : x≠y)
    (read : locate rows x y=none) : ¬Class (state rows) allow x y := by
  rw [spec rows allow down x y apart,read]
  simp

theorem bounded (rows : List (Link n I (Fin b))) (x y : Fin n) (apart : x≠y)
    (h : Nat) (read : locate rows x y=some h) : h<b := by
  have connected := (found rows (fun _ => True) (fun _ p => p) x y apart h read).mpr trivial
  change Class (NativeIntegerMerge.build (levels b) rows) _ x y at connected
  rw [NativeIntegerMerge.exact _ _ ascending _ (fun _ p => p)] at connected
  have below : Class (state rows) (·<b) x y := by
    rw [state,NativeIntegerMerge.exact _ _ ascending _ (fun a p => a.trans_lt p)]
    apply Bottleneck.Path.mono (r:=NativeIntegerMerge.Step (levels b) rows (fun _ => True)) ?_ connected
    intro u v edge
    obtain ⟨e,present,_,ends⟩ := edge
    exact ⟨e,present,by simpa only [NativeBucketQueries.levels_read] using e.height.isLt,ends⟩
  exact (found rows (·<b) (fun a p => a.trans_lt p) x y apart h read).mp below

theorem meeting (rows : List (Link n I (Fin b))) (x y : Fin n) (apart : x≠y)
    (h : Nat) (read : locate rows x y=some h) :
    ¬Class (state rows) (·<h) x y ∧ Class (state rows) (·<h+1) x y := by
  rw [found rows _ (fun a p => a.trans_lt p) x y apart h read,
    found rows _ (fun a p => a.trans_lt p) x y apart h read]
  exact ⟨Nat.lt_irrefl _,Nat.lt_succ_self _⟩

structure Request (n : Nat) (A : Type*) where
  id : A
  tail : Fin n
  head : Fin n

def boundary (h b : Nat) : Fin (b+1) := ⟨min h b,by omega⟩

def asks {k : Nat} (idx : NativeForestLCA.Index n k) (r : Request n A) : List (Ask n b (A×Bool)) :=
  if r.tail=r.head then [] else
  match NativeForestLCA.query idx r.tail r.head with
  | none => [⟨(r.id,false),⟨b,by omega⟩,r.tail,r.head⟩]
  | some h => [⟨(r.id,false),boundary h b,r.tail,r.head⟩,
      ⟨(r.id,true),boundary (h+1) b,r.tail,r.head⟩]

theorem ask_count {k : Nat} (idx : NativeForestLCA.Index n k) (r : Request n A) :
    (asks (b:=b) idx r).length≤2 := by
  unfold asks
  split
  · simp
  · split <;> simp

def queries (rows : List (Link n I (Fin b))) (rs : List (Request n A)) : List (Ask n b (A×Bool)) :=
  let idx := index rows
  rs.flatMap (asks idx)

theorem query_count (rows : List (Link n I (Fin b))) (rs : List (Request n A)) :
    (queries rows rs).length≤2*rs.length := by
  induction rs with
  | nil => simp [queries]
  | cons r rs ih =>
    have := ask_count (b:=b) (index rows) r
    simp only [queries,List.flatMap_cons,List.length_append,List.length_cons] at ih ⊢
    omega

theorem parent_reads (rows : List (Link n I (Fin b))) (rs : List (Request n A)) :
    (NativeMergeObserver.run (NativeMergeHierarchy.initial n)
      (NativeBucketQueries.program rows (queries rows rs))).reads≤
      16*(2*rs.length+rows.length)+n*(Accounting.L n+3) := by
  have := NativeBucketQueries.parent_reads rows (queries rows rs)
  have := query_count rows rs
  omega

theorem straddles (rows : List (Link n I (Fin b))) (rs : List (Request n A))
    (r : Request n A) (present : r∈rs) (apart : r.tail≠r.head)
    (h : Nat) (read : locate rows r.tail r.head=some h) :
    let qs := queries rows rs
    let receipts := (NativeMergeObserver.run (NativeMergeHierarchy.initial n) (NativeBucketQueries.program rows qs)).reports
    ∃ a∈receipts,∃ z∈receipts,a.id=(r.id,false) ∧ z.id=(r.id,true) ∧ a.left≠a.right ∧ z.left=z.right := by
  have hb := bounded rows r.tail r.head apart h read
  let a : Ask n b (A×Bool) := ⟨(r.id,false),boundary h b,r.tail,r.head⟩
  let z : Ask n b (A×Bool) := ⟨(r.id,true),boundary (h+1) b,r.tail,r.head⟩
  have emitted : asks (b:=b) (index rows) r=[a,z] := by
    change (if r.tail=r.head then [] else match locate rows r.tail r.head with
      | none => _ | some _ => _)=_
    rw [ite_eq_right apart,read]
  have ina : a∈queries rows rs := List.mem_flatMap.mpr ⟨r,present,by rw [emitted];simp⟩
  have inz : z∈queries rows rs := List.mem_flatMap.mpr ⟨r,present,by rw [emitted];simp⟩
  obtain ⟨ar,arIn,arId,arEq⟩ := NativeBucketReceipts.receipt_exact rows (queries rows rs) a ina
  obtain ⟨zr,zrIn,zrId,zrEq⟩ := NativeBucketReceipts.receipt_exact rows (queries rows rs) z inz
  have separate := meeting rows r.tail r.head apart h read
  have av : a.cut.val=h := Nat.min_eq_left hb.le
  have zv : z.cut.val=h+1 := Nat.min_eq_left hb
  rw [av] at arEq
  rw [zv] at zrEq
  exact ⟨ar,arIn,zr,zrIn,arId,zrId,fun eq => separate.1 (arEq.mp eq),zrEq.mpr separate.2⟩

end UndirectedSSSP.NativeIntegerRouting
