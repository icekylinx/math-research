import NativeColdFrontier
import NativeColdSpine

/-! Build the one global child-selection comb directly from the
registered binary geometry. Each real leaf keeps its physical rank.
Each multiway cell ends in its own private sentinel with the original
preorder ID and first real rank. Shared wrappers contribute no branch;
actual children receive consecutive local ordinals in physical order. -/

namespace UndirectedSSSP.NativeColdAuxiliary

open MarkTree (Site)
open NativeColdGeometry (View)
open NativeColdDirectory (erase)
open NativeClockLCA (offset size)

inductive Key where
  | real (rank : Nat)
  | sentinel (node first : Nat)
  | empty
  deriving DecidableEq

inductive Aux where
  | tip (key : Key)
  | fork (ordinal : Nat) (left right : Aux)

def Aux.tree : Aux → NativeColdDirectory.Tree Nat
  | .tip _ => .tip
  | .fork i l r => .fork i l.tree r.tree

def Aux.key : (t : Aux) → Site (erase t.tree) → Key
  | .tip k,_ => k
  | .fork _ l _,.left p => l.key p
  | .fork _ _ r,.right p => r.key p

structure Acc where
  next : Nat := 0
  reverse : List (Nat × Aux) := []

def Acc.push (s : Acc) (t : Aux) : Acc := ⟨s.next+1,(s.next,t)::s.reverse⟩

def close (node first : Nat) (s : Acc) : Aux :=
  s.reverse.foldl (fun rest child => .fork child.1 child.2 rest) (.tip (.sentinel node first))

def collect : View A p t → Acc → Acc
  | .quiet _,s => s
  | .real _ _ rank _,s => s.push (.tip (.real rank))
  | .share _ _ _ left right,s => collect right (collect left s)
  | .clock _ _ _ id extent left right,s =>
    let children := collect right (collect left {})
    s.push (close id extent.first children)

def root (v : View A none t) : Aux :=
  (((collect v {}).reverse.head?).map Prod.snd).getD (.tip .empty)

private theorem folded (rs : List (Nat × Aux)) (t : Aux) :
    (rs.foldl (fun rest child => Aux.fork child.1 child.2 rest) t).tree=
      rs.foldl (fun rest child => NativeColdDirectory.Tree.fork child.1 child.2.tree rest) t.tree := by
  induction rs generalizing t with
  | nil => rfl
  | cons child tail ih => exact ih (.fork child.1 child.2 t)

private theorem fold_spine (rs : List (Nat × Aux)) (xs : List (Nat × NativeColdDirectory.Tree Nat)) :
    rs.foldl (fun rest child => NativeColdDirectory.Tree.fork child.1 child.2.tree rest) (NativeColdSpine.spine xs)=
      NativeColdSpine.spine (rs.reverse.map (fun p => (p.1,p.2.tree))++xs) := by
  induction rs generalizing xs with
  | nil => rfl
  | cons q tail ih =>
    simpa [NativeColdSpine.spine,List.reverse_cons,List.append_assoc] using ih ((q.1,q.2.tree)::xs)

theorem closed (id first : Nat) (s : Acc) :
    (close id first s).tree=NativeColdSpine.spine (s.reverse.reverse.map (fun q => (q.1,q.2.tree))) := by
  rw [close,folded];exact (fold_spine s.reverse []).trans (by simp)

theorem numbered (v : View A p t) (s : Acc) :
    ∃ xs : List (Nat × Aux),(collect v s).next=s.next+xs.length ∧ (collect v s).reverse=xs.reverse++s.reverse ∧
      xs.map Prod.fst=List.range' s.next xs.length := by
  induction v generalizing s with
  | quiet => exact ⟨[],rfl,rfl,by simp⟩
  | real b id row a => exact ⟨[(s.next,.tip (.real row))],rfl,rfl,by simp⟩
  | share w id band l r il ir =>
    obtain ⟨a,nl,rowsl,ordl⟩ := il s
    obtain ⟨b,nr,rowsr,ordr⟩ := ir (collect l s)
    refine ⟨a++b,?_,?_,?_⟩
    · change (collect r (collect l s)).next=_;rw [nr,nl,List.length_append];omega
    · change (collect r (collect l s)).reverse=_;rw [rowsr,rowsl,List.reverse_append,List.append_assoc]
    · rw [List.map_append,ordl,ordr,nl,List.length_append,List.range'_append_1]
  | clock w pos spare id band l r _ _ =>
    exact ⟨[(s.next,close id band.first (collect r (collect l {})))],rfl,rfl,by simp⟩

structure Written where
  next : Nat
  reverse : List (Key × Nat)

def write : Aux → Written → Written
  | .tip k,s => ⟨s.next+1,(k,s.next)::s.reverse⟩
  | .fork _ l r,s =>
    let first := write l {s with next:=s.next+1}
    let last := write r {first with next:=first.next+1}
    {last with next:=last.next+1}

theorem measured (t : Aux) (s : Written) : (write t s).next=s.next+size (erase t.tree) := by
  induction t generalizing s with
  | tip => rfl
  | fork j l r il ir =>
    simp only [write,il,ir,Aux.tree,erase,size];omega

theorem preserves (t : Aux) (s : Written) {v : Key × Nat} (seen : v∈s.reverse) : v∈(write t s).reverse := by
  induction t generalizing s with
  | tip => exact List.mem_cons_of_mem _ seen
  | fork j l r il ir => exact ir _ (il _ seen)

theorem addressed (t : Aux) (s : Written) (x : Site (erase t.tree)) :
    (t.key x,s.next+offset x)∈(write t s).reverse := by
  induction t generalizing s with
  | tip k => cases x;simp [write,offset,Aux.key]
  | fork j l r il ir =>
    let first := write l {s with next:=s.next+1}
    let last := write r {first with next:=first.next+1}
    have n : first.next=s.next+1+size (erase l.tree) := measured ..
    cases x with
    | left u =>
      have visit := il {s with next:=s.next+1} u
      change (l.key u,s.next+(1+offset u))∈last.reverse
      exact preserves r _ (by simpa [first,Nat.add_assoc] using visit)
    | right u =>
      have visit := ir {first with next:=first.next+1} u
      change (r.key u,s.next+(size (erase l.tree)+2+offset u))∈last.reverse
      change (r.key u,first.next+1+offset u)∈last.reverse at visit
      rw [n] at visit;convert visit using 2;omega

end UndirectedSSSP.NativeColdAuxiliary
