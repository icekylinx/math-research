import NativeColdAuxiliary
import NativeMergePointers
import NativeSplitBase

/-! Direct integer tables for the physical auxiliary tree. One visited
leaf writes its original rank's RMQ offset or its parent cell's sentinel
offset and first real leaf. A runtime query never walks a tree-valued
path to obtain either endpoint. -/

noncomputable section
namespace UndirectedSSSP.NativeColdOffsets

open MarkTree (Site)
open NativeColdAuxiliary (Key Aux Written write)
open NativeColdDirectory (erase)
open NativeClockLCA (offset size)
open NativeSplitBlocks (Index)
open NativeMergePointers (scatter)

structure Bank (h : Nat) where
  index : NativeColdDirectory.Index Nat
  leaves : Vector Nat (2^h)
  stops : Array (Option Nat)
  leaders : Array (Index h)

def entries (t : Aux) := (write t ⟨0,[]⟩).reverse

theorem writes (t : Aux) (s : Written) (k : Key) (v : Nat) : (k,v)∈(write t s).reverse ↔
    (∃x : Site (erase t.tree),t.key x=k ∧ s.next+offset x=v) ∨ (k,v)∈s.reverse := by
  induction t generalizing s with
  | tip key =>
    change (k,v)∈(key,s.next)::s.reverse ↔ _
    constructor
    · intro mem
      rcases List.mem_cons.mp mem with eq|old
      · exact .inl ⟨.vertex false,(congrArg Prod.fst eq).symm,(congrArg Prod.snd eq).symm⟩
      · exact .inr old
    · rintro (⟨x,hx,atX⟩|old)
      · cases x;exact List.mem_cons.mpr (.inl (Prod.ext hx.symm atX.symm))
      · exact List.mem_cons_of_mem _ old
  | fork i l r il ir =>
    let mid := write l {s with next:=s.next+1}
    have n : mid.next=s.next+1+size (erase l.tree) := NativeColdAuxiliary.measured ..
    change (k,v)∈(write r {mid with next:=mid.next+1}).reverse ↔ _
    rw [ir]
    change ((∃x,r.key x=k ∧ mid.next+1+offset x=v) ∨ (k,v)∈(write l {s with next:=s.next+1}).reverse) ↔ _
    rw [il]
    constructor
    · rintro (⟨x,hx,where_⟩|⟨x,hx,where_⟩|old)
      · exact .inl ⟨.right x,hx,by change s.next+(size (erase l.tree)+2+offset x)=v;omega⟩
      · exact .inl ⟨.left x,hx,by change s.next+(1+offset x)=v;change s.next+1+offset x=v at where_;omega⟩
      · exact .inr old
    · rintro (⟨x,hx,where_⟩|old)
      · cases x with
        | left x =>
          change s.next+(1+offset x)=v at where_
          exact .inr (.inl ⟨x,hx,by change s.next+1+offset x=v;omega⟩)
        | right x =>
          change s.next+(size (erase l.tree)+2+offset x)=v at where_
          exact .inl ⟨x,hx,by omega⟩
      · exact .inr (.inr old)

theorem at_key (t : Aux) (k : Key) (v : Nat) :
    (k,v)∈entries t ↔ ∃x : Site (erase t.tree),t.key x=k ∧ offset x=v := by
  simp [entries,writes]

def encode (n i : Nat) : Option (Fin n) := if lt : i<n then some ⟨i,lt⟩ else none

private theorem encode_at (n i : Nat) (x : Fin n) : encode n i=some x ↔ i=x.val := by
  by_cases hi : i<n
  · simp [encode,hi,Fin.ext_iff]
  · have ne : i≠x.val := fun same => hi (same ▸ x.isLt)
    simp [encode,hi,ne]

def leafRow (h : Nat) : Key × Nat → Option (Index h × Nat)
  | (.real j,off) => (encode (2^h) j).map fun x => (x,off)
  | _ => none

def stopRow (count : Nat) : Key × Nat → Option (Fin count × Nat)
  | (.sentinel j _,off) => (encode count j).map fun x => (x,off)
  | _ => none

def firstRow (h total : Nat) : Key × Nat → Option (Fin total × Index h)
  | (.sentinel _ first,off) => do
    let i ← encode total off
    let leaf ← encode (2^h) first
    some (i,leaf)
  | _ => none

def build (h nodes : Nat) (t : Aux) : Bank h :=
  let tour := write t ⟨0,[]⟩
  let leaves := scatter (tour.reverse.filterMap (leafRow h))
  let stops := scatter (tour.reverse.filterMap (stopRow nodes))
  let heads := scatter (tour.reverse.filterMap (firstRow h tour.next))
  ⟨NativeColdDirectory.prepare t.tree,leaves.map (fun p => p.getD 0),stops.toArray,
    (heads.map (fun p => p.getD (NativeSplitBase.origin h))).toArray⟩

theorem leaf (h nodes : Nat) (t : Aux) (x : Site (erase t.tree)) (i : Index h) (found : t.key x=.real i.val)
    (unique : ∀ y,t.key y=.real i.val → y=x) : (build h nodes t).leaves.get i=offset x := by
  let out := (entries t).filterMap (leafRow h)
  have written : (i,offset x)∈out := List.mem_filterMap.mpr
    ⟨(.real i.val,offset x),(at_key ..).mpr ⟨x,found,rfl⟩,by simp [leafRow,(encode_at _ _ i).mpr rfl]⟩
  have fixed (v : Nat) (seen : (i,v)∈out) : v=offset x := by
    obtain ⟨⟨k,off⟩,exists_,eq⟩ := List.mem_filterMap.mp seen
    cases k with
    | empty | sentinel => contradiction
    | real j =>
      have same : j=i.val ∧ off=v := by simpa [leafRow,encode_at] using eq
      obtain ⟨y,key,actual⟩ := (at_key ..).mp exists_
      rw [same.1] at key
      exact same.2.symm.trans (actual.symm.trans (congrArg (fun u => offset u) (unique y key)))
  change ((scatter out).map (fun p => p.getD 0)).get i=_
  rw [show ((scatter out).map (fun p => p.getD 0)).get i=((scatter out).get i).getD 0 from Vector.getElem_map ..,
    NativeMergePointers.scatter_read out i (offset x) written fixed];rfl

end UndirectedSSSP.NativeColdOffsets
