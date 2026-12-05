import NativeSoftBodyLightAddresses
import NativeSoftBodyFusedOccurrence

/-! Translate each separator of a compressed body to its original physical
branch frame. The table has one cell per retained leaf. A suppressed unary
node changes only the old address offset. No nested heavy path reconstructs
the physical address of an ancestor during an observation. -/

namespace UndirectedSSSP.NativeSoftBodyBranchSlots
open NativeVirtualTree (View)
open NativeCutPatches (Index)
open NativeCutTable (extent)
open NativePassiveDeltas (leaves ordinal_lt)
open NativeGroupCuts (Group)
open NativeGroupLookup (Box box)
open NativeSoftBodyFusedRegions (lift)

structure Band where
  first : Nat
  middle : Nat
  stop : Nat
  deriving DecidableEq

def strip (b : Box) : Band := ⟨b.first,b.middle,b.stop⟩

def side : {g : MarkTree.Tree ℝ}→Group g→Bool
  | _,.first => true
  | _,.last => false
  | _,.left a | _,.right a => side a

def split : {g : MarkTree.Tree ℝ}→Group g→Nat
  | .join l _ _,.first | .join l _ _,.last => leaves l
  | _,.left a => split a
  | .join l _ _,.right a => leaves l+split a

private theorem positive (g : MarkTree.Tree ℝ) : 0<leaves g :=
  (Nat.zero_le _).trans_lt (ordinal_lt (MarkTree.root g))

theorem bounds (a : NativeGroupCuts.Group g) : 0<split a ∧ split a<leaves g := by
  induction a with
  | @first l r w | @last l r w =>
    have lpos := positive l
    have rpos := positive r
    simp only [split,leaves];omega
  | @left l r w a ih =>
    have rpos := positive r
    simp only [split,leaves];omega
  | @right l r w a ih =>
    simp only [split,leaves];omega

abbrev Rows := List (Option Band)

def emit : {g : MarkTree.Tree ℝ}→(v : View g)→Index g→Nat→Option Band→Rows→Rows
  | _,.leaf _,.leaf _,_,head,tail => head::tail
  | _,.left v,.node _ _ a _,pos,head,tail => emit v a (pos+1) head tail
  | _,.right v,.node lw _ _ b,pos,head,tail => emit v b (pos+extent lw+2) head tail
  | _,.fork v u,.node lw rw a b,pos,head,tail =>
    let here : Band := ⟨pos,pos+extent lw+1,pos+extent lw+extent rw+3⟩
    emit v a (pos+1) head (emit u b (pos+extent lw+2) (some here) tail)

private def rows : {g : MarkTree.Tree ℝ}→(v : View g)→Index g→Nat→Option Band→Rows
  | _,.leaf _,.leaf _,_,head => [head]
  | _,.left v,.node _ _ a _,pos,head => rows v a (pos+1) head
  | _,.right v,.node lw _ _ b,pos,head => rows v b (pos+extent lw+2) head
  | _,.fork v u,.node lw rw a b,pos,head =>
    let here : Band := ⟨pos,pos+extent lw+1,pos+extent lw+extent rw+3⟩
    rows v a (pos+1) head++rows u b (pos+extent lw+2) (some here)

private theorem complete (v : View g) (idx : Index g) (pos : Nat) (head : Option Band) (tail : Rows) :
    emit v idx pos head tail=rows v idx pos head++tail ∧ (rows v idx pos head).length=leaves v.tree ∧
      (rows v idx pos head)[0]?=some head := by
  induction v generalizing pos head tail with
  | leaf => cases idx;exact ⟨rfl,rfl,rfl⟩
  | left v ih => cases idx with | node lw rw a b => exact ih a _ _ _
  | right v ih => cases idx with | node lw rw a b => exact ih b _ _ _
  | fork v u iv iu =>
    cases idx with
    | node lw rw a b =>
      let here : Band := ⟨pos,pos+extent lw+1,pos+extent lw+extent rw+3⟩
      let right := rows u b (pos+extent lw+2) (some here)
      have right_ := iu b (pos+extent lw+2) (some here) tail
      have left_ := iv a (pos+1) head (emit u b (pos+extent lw+2) (some here) tail)
      refine ⟨?_,?_,?_⟩
      · change emit v a (pos+1) head (emit u b (pos+extent lw+2) (some here) tail)=_ 
        rw [left_.1,right_.1]
        exact List.append_assoc _ _ _ |>.symm
      · change (rows v a (pos+1) head ++ right).length=leaves v.tree+leaves u.tree
        rw [List.length_append,left_.2.1]
        exact congrArg (leaves v.tree+·) right_.2.1
      · change (rows v a (pos+1) head++right)[0]?=some head
        rw [List.getElem?_append_left (by rw [left_.2.1];exact positive _)]
        exact left_.2.2

private theorem found (v : View g) (idx : Index g) (pos : Nat) (head : Option Band) (a : Group v.tree) :
    (rows v idx pos head)[split a]?=some (some (strip (box (lift v a) idx pos))) := by
  induction v generalizing pos head with
  | leaf => cases a
  | left v ih => cases idx with | node lw rw l r => exact ih l _ _ a
  | right v ih => cases idx with | node lw rw l r => exact ih r _ _ a
  | fork v u iv iu =>
    cases idx with
    | node lw rw l r =>
      let here : Band := ⟨pos,pos+extent lw+1,pos+extent lw+extent rw+3⟩
      let left := rows v l (pos+1) head
      let right := rows u r (pos+extent lw+2) (some here)
      have len : left.length=leaves v.tree := (complete v l _ _ []).2.1
      have first : right[0]?=some (some here) := (complete u r _ _ []).2.2
      cases a with
      | first | last =>
        change (left++right)[leaves v.tree]?=some (some here)
        rw [List.getElem?_append_right len.le,len,Nat.sub_self]
        exact first
      | left a =>
        change (left++right)[split a]?=_
        rw [List.getElem?_append_left (by rw [len];exact (bounds a).2)]
        exact iv l _ _ a
      | right a =>
        change (left++right)[leaves v.tree+split a]?=_
        rw [List.getElem?_append_right (by rw [len];omega),len,Nat.add_sub_cancel_left]
        exact iu r _ _ a

def prepare (v : View g) (idx : Index g) := (emit v idx 0 none []).toArray

theorem physical (v : View g) (idx : Index g) (a : Group v.tree) :
    (prepare v idx)[split a]?=some (some (strip (box (lift v a) idx 0))) := by
  simpa [prepare,(complete v idx 0 none []).1] using found v idx 0 none a

theorem size (v : View g) (idx : Index g) : (prepare v idx).size=leaves v.tree := by
  simp [prepare,(complete v idx 0 none []).1,(complete v idx 0 none []).2.1]

end UndirectedSSSP.NativeSoftBodyBranchSlots
