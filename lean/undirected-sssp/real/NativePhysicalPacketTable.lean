import NativePhysicalPackets
import NativeMergePointers

/-! Scatter the one physical packet stream into direct preorder slots.
Strictly increasing original node IDs make every stored parent packet
unambiguous, including after shared-clock flattening. -/
noncomputable section
namespace UndirectedSSSP.NativePhysicalPacketTable
open scoped NNReal
open NativeClockGaps (Anchors Leg)
open NativeColdGeometry (Tree View)
open NativeColdBuild (Packet)
open NativePhysicalPackets (emit packet)
open NativeClockBlueprint (size)
open OriginalOutput (Graph)
variable {A V I : Type} {G : Graph V ℝ≥0 I} {pts : Anchors A V}
set_option maxHeartbeats 2000000

def Bounded {Q : Type} (lo hi : Nat) (xs : List (Nat × Q)) : Prop :=
  (xs.map Prod.fst).Pairwise (·<·) ∧ ∀x∈xs,lo≤x.1 ∧ x.1<hi

private theorem widen {Q : Type} {lo hi a b : Nat} {xs : List (Nat × Q)}
    (h : Bounded lo hi xs) (lower : a≤lo) (upper : hi≤b) : Bounded a b xs :=
  ⟨h.1,fun x inside => ⟨lower.trans (h.2 x inside).1,(h.2 x inside).2.trans_le upper⟩⟩

private theorem append {Q : Type} {a b c : Nat} {xs ys : List (Nat × Q)}
    (left : Bounded a b xs) (right : Bounded b c ys) (ab : a≤b) (bc : b≤c) : Bounded a c (xs++ys) := by
  refine ⟨?_,?_⟩
  · rw [List.map_append,List.pairwise_append]
    refine ⟨left.1,right.1,?_⟩
    intro x hx y hy
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hx
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hy
    exact (left.2 u hu).2.trans_le (right.2 v hv).1
  · intro x member
    rcases List.mem_append.mp member with l|r
    · exact ⟨(left.2 x l).1,(left.2 x l).2.trans_le bc⟩
    · exact ⟨ab.trans (right.2 x r).1,(right.2 x r).2⟩

private theorem front {Q : Type} {lo hi : Nat} {xs : List (Nat × Q)} (q : Q)
    (rest : Bounded (lo+1) hi xs) (room : lo<hi) : Bounded lo hi ((lo,q)::xs) := by
  refine ⟨?_,?_⟩
  · rw [List.map_cons,List.pairwise_cons]
    refine ⟨?_,rest.1⟩
    intro x hx
    obtain ⟨v,mem,rfl⟩ := List.mem_map.mp hx
    exact (Nat.lt_succ_self lo).trans_le (rest.2 v mem).1
  · intro x member
    rcases List.mem_cons.mp member with rfl|old
    · exact ⟨le_rfl,room⟩
    · exact ⟨(Nat.le_succ lo).trans (rest.2 x old).1,(rest.2 x old).2⟩

variable (read : Nat→Option A) (fallback : A) (spare : Nat→ℝ≥0) (paths : ∀a b,Leg G pts a b)

private theorem compose (v : View A p t) (tail : List (Nat × Packet G pts)) :
    emit read fallback spare paths v tail=emit read fallback spare paths v []++tail :=
  NativePhysicalPackets.suffix read fallback spare paths v [] tail

theorem bounded (v : View A p t) {reserve : Nat→ℝ} {id lo : Nat}
    (valid : NativeColdRegistration.Valid read reserve id lo v) :
    Bounded id (id+size t) (emit read fallback spare paths v []) := by
  induction v generalizing id lo with
  | quiet t => exact ⟨List.Pairwise.nil,by intro x h;cases h⟩
  | real b node row a => exact ⟨List.Pairwise.nil,by intro x h;cases h⟩
  | @share ltree rtree w node band l r il ir =>
    obtain ⟨rfl,_,vl,vr⟩ := valid
    have pair := append (il vl) (ir vr) (by omega) (by omega)
    rw [emit,compose]
    exact widen pair (by omega) (by simp only [size];omega)
  | @clock parent ltree rtree w pos radius node band l r il ir =>
    obtain ⟨rfl,_,_,_,vl,vr⟩ := valid
    have pair := append (il vl) (ir vr) (by omega) (by omega)
    have whole : Bounded (node+1) (node+size (.join ltree w rtree))
        (emit read fallback spare paths l []++emit read fallback spare paths r []) :=
      widen pair le_rfl (by simp only [size];omega)
    rw [emit,compose]
    cases NativeColdFrontier.children l r with
    | nil => exact widen whole (by omega) le_rfl
    | cons head rest => exact front _ whole (by simp only [size];omega)

def encode (n : Nat) (row : Nat × Packet G pts) : Option (Fin n × Packet G pts) :=
  if lt : row.1<n then some (⟨row.1,lt⟩,row.2) else none

def build (n : Nat) (v : View A p t) :=
  NativeMergePointers.scatter ((emit read fallback spare paths v []).filterMap (encode n))

theorem stored (v : View A p t) {reserve : Nat→ℝ} {id lo n : Nat}
    (valid : NativeColdRegistration.Valid read reserve id lo v)
    (i : Fin n) (record : Packet G pts) (listed : (i.val,record)∈emit read fallback spare paths v []) :
    (build read fallback spare paths n v).get i=some record := by
  have sorted := bounded read fallback spare paths v valid
  have present : (i,record)∈(emit read fallback spare paths v []).filterMap (encode n) :=
    List.mem_filterMap.mpr ⟨(i.val,record),listed,by simp [encode,i.isLt]⟩
  apply NativeMergePointers.scatter_read _ i record present
  intro other found
  obtain ⟨row,inside,eq⟩ := List.mem_filterMap.mp found
  have pair : row=(i.val,other) := by
    unfold encode at eq
    split at eq
    · have hit := Option.some.inj eq
      have key : row.1=i.val := congrArg (fun z : Fin n × Packet G pts => z.1.val) hit
      have data : row.2=other := congrArg (fun z : Fin n × Packet G pts => z.2) hit
      exact Prod.ext key data
    · contradiction
  subst row
  have unique : ((emit read fallback spare paths v []).map Prod.fst).Nodup :=
    sorted.1.imp (fun lt => Nat.ne_of_lt lt)
  exact congrArg Prod.snd (List.inj_on_of_nodup_map unique inside listed rfl)

end UndirectedSSSP.NativePhysicalPacketTable
