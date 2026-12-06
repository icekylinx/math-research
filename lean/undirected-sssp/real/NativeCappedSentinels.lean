import NativePacketReady

/-! Every original clock node of the registered physical view has a
written private sentinel in the global auxiliary tree and a populated
direct integer table slot. Shared wrappers contribute their children's
sentinels without becoming independent clocks. -/

noncomputable section
namespace UndirectedSSSP.NativeCappedSentinels

open NativeColdAuxiliary (Key Aux Acc collect close root)
open NativeColdGeometry (View)
open NativeColdOffsets (Bank entries build stopRow encode)
open NativeClockLCA (offset)
open MarkTree (Site)

def Contains (k : Key) : Aux → Prop
  | .tip x => x=k
  | .fork _ l r => Contains k l ∨ Contains k r

def Tagged (k : Key) : {p : Option ℝ} → {t : NativeColdGeometry.Tree} → View A p t → Prop
  | _,_,.quiet _ => False
  | _,_,.real _ _ i _ => .real i=k
  | _,_,.share _ _ _ l r => Tagged k l ∨ Tagged k r
  | _,_,.clock _ _ _ id extent l r => .sentinel id extent.first=k ∨ Tagged k l ∨ Tagged k r

private def Inside (k : Key) (s : Acc) := ∃x∈s.reverse,Contains k x.2

theorem site (k : Key) (t : Aux) : Contains k t ↔ ∃x : Site (NativeColdDirectory.erase t.tree),t.key x=k := by
  induction t with
  | tip key =>
    constructor
    · intro eq;exact ⟨.vertex false,eq⟩
    · rintro ⟨x,eq⟩;cases x;exact eq
  | fork i l r il ir =>
    constructor
    · rintro (a|b)
      · obtain ⟨x,eq⟩ := il.mp a;exact ⟨.left x,eq⟩
      · obtain ⟨x,eq⟩ := ir.mp b;exact ⟨.right x,eq⟩
    · rintro ⟨x,eq⟩
      cases x with
      | left x => exact .inl (il.mpr ⟨x,eq⟩)
      | right x => exact .inr (ir.mpr ⟨x,eq⟩)

private theorem folded (k : Key) (rows : List (Nat × Aux)) (t : Aux) :
    Contains k (rows.foldl (fun rest child => .fork child.1 child.2 rest) t) ↔
      Contains k t ∨ ∃x∈rows,Contains k x.2 := by
  induction rows generalizing t with
  | nil => simp
  | cons p tail ih =>
    rw [List.foldl,ih];simp only [Contains,List.mem_cons];aesop

private theorem pushed (k : Key) (s : Acc) (t : Aux) : Inside k (s.push t) ↔ Contains k t ∨ Inside k s := by
  change (∃x∈(s.next,t)::s.reverse,Contains k x.2) ↔ _
  simp [Inside]

private theorem collected (k : Key) (v : View A p t) (a : Acc) :
    Inside k (collect v a) ↔ Tagged k v ∨ Inside k a := by
  induction v generalizing a with
  | quiet => simp [Tagged,collect]
  | real => rw [collect,pushed];rfl
  | share w id extent l r il ir =>
    rw [collect,ir,il];simp only [Tagged];tauto
  | clock w pos spare id extent l r il ir =>
    rw [collect,pushed,close,folded]
    change ((Key.sentinel id extent.first=k ∨ Inside k (collect r (collect l {}))) ∨ Inside k a) ↔ _
    rw [ir,il];simp [Inside,Tagged];tauto

theorem rooted (k : Key) (v : View A none t) (has : Tagged k v) : Contains k (root v) := by
  have inside := (collected k v {}).mpr (.inl has)
  cases v with
  | quiet => contradiction
  | real b id rank a => exact has
  | clock w pos span id band l r =>
    simpa [Inside,collect,Acc.push,root] using inside

private theorem occupied (rows : List (Fin n × B)) (x : Fin n) (a : B) (listed : (x,a)∈rows) :
    ((NativeMergePointers.scatter rows).get x).isSome := by
  have go (ls : List (Fin n × B)) (tab : Vector (Option B) n) (old : ∃b,(x,b)∈ls ∨ tab.get x=some b) :
      ((ls.foldl NativeMergePointers.write tab).get x).isSome := by
    induction ls generalizing tab with
    | nil => obtain ⟨b,h⟩ := old;simpa using Option.isSome_iff_exists.mpr ⟨b,h.resolve_left (by simp)⟩
    | cons row tail ih =>
      apply ih
      by_cases eq : row.1=x
      · exact ⟨row.2,.inr ((NativeMergePointers.write_read tab row x).trans (ite_eq_left eq))⟩
      · obtain ⟨b,found|found⟩ := old
        · rcases List.mem_cons.mp found with both|behind
          · exact (eq (congrArg Prod.fst both).symm).elim
          · exact ⟨b,.inl behind⟩
        · exact ⟨b,.inr (((NativeMergePointers.write_read tab row x).trans (ite_eq_right eq)).trans found)⟩
  exact go rows _ ⟨a,.inl listed⟩

theorem stored (h n : Nat) (v : View A none t) (i : Fin n) (first : Nat)
    (seen : Tagged (.sentinel i.val first) v) : ((build h n (root v)).stops[i.val]?.join).isSome := by
  obtain ⟨x,atX⟩ := (site _ _).mp (rooted _ v seen)
  let rows := (entries (root v)).filterMap (stopRow n)
  have mem : (i,offset x)∈rows := List.mem_filterMap.mpr ⟨(.sentinel i.val first,offset x),
    (NativeColdOffsets.at_key ..).mpr ⟨x,atX,rfl⟩,by simp [stopRow,encode,i.isLt]⟩
  have lookup : (NativeMergePointers.scatter rows).toArray[i.val]?=some ((NativeMergePointers.scatter rows).get i) :=
    Array.getElem?_eq_getElem (by simp)
  change ((NativeMergePointers.scatter rows).toArray[i.val]?.join).isSome
  rw [lookup,Option.join_some];exact occupied rows i _ mem

end UndirectedSSSP.NativeCappedSentinels
