import NativeSoftBodyLightDirectory

/-! Build the ticket-side route directory in one traversal of the compressed
tree. The emitter writes each leaf once and uses a shared reversed light
prefix while descending. Each indexed route contains only the ticket's real
light crossings, in the owner's consumption order. -/

namespace UndirectedSSSP.NativeSoftBodyLightAddresses
open NativeSoftBodyLightDirectory (Table Edge tip build route)
open NativeCutPatches (Index Width)
open NativePassiveDeltas (ordinal leaves ordinal_lt)
open MarkTree (Site)

structure Prefix where
  lo : Nat
  depth : Nat
  rev : List Edge

def left (ctx : Prefix) (k child nl nr : Nat) : Prefix :=
  if nr≤nl then ⟨ctx.lo,ctx.depth+1,ctx.rev⟩ else
    ⟨ctx.lo,0,⟨k,ctx.depth,ctx.lo+nl,child,(ctx.lo,ctx.lo+nl)⟩::ctx.rev⟩

def right (ctx : Prefix) (k child nl nr : Nat) : Prefix :=
  let sep := ctx.lo+nl
  if nr≤nl then ⟨sep,0,⟨k,ctx.depth,sep,child,(sep,sep+nr)⟩::ctx.rev⟩ else
    ⟨sep,ctx.depth+1,ctx.rev⟩

abbrev Rows := List (List Edge)

def emit : {g : MarkTree.Tree ℝ}→{idx : Index g}→Table idx→Prefix→Rows→Rows
  | _,.leaf _,.leaf _,p,tail => p.rev.reverse::tail
  | _,.node lw rw _ _,.node k a b,p,tail =>
    emit a (left p k (tip a) lw.count rw.count)
      (emit b (right p k (tip b) lw.count rw.count) tail)

private def ordered : {g : MarkTree.Tree ℝ}→{idx : Index g}→Table idx→Prefix→Rows
  | _,.leaf _,.leaf _,p => [p.rev.reverse]
  | _,.node lw rw _ _,.node k a b,p =>
    ordered a (left p k (tip a) lw.count rw.count)++ordered b (right p k (tip b) lw.count rw.count)

private theorem emitted {idx : Index g} (t : Table idx) (p : Prefix) (tail : Rows) :
    emit t p tail=ordered t p++tail := by
  induction t generalizing p tail with
  | leaf => rfl
  | node k a b ia ib => simp only [emit,ordered,ia,ib,List.append_assoc]

private theorem length {idx : Index g} (t : Table idx) (p : Prefix) :
    (ordered t p).length=leaves g := by
  induction t generalizing p with
  | leaf => rfl
  | node k a b ia ib => simp only [ordered,List.length_append,ia,ib,leaves]

private theorem lookup {idx : Index g} (t : Table idx) (p : Prefix) (x : Site g) :
    (ordered t p)[ordinal x]?=some (p.rev.reverse++route t x p.lo p.depth) := by
  induction t generalizing p with
  | leaf => cases x;simp [ordered,ordinal,route]
  | @node l r w lw rw a b k ta tb ia ib =>
    let pa := left p k (tip ta) lw.count rw.count
    let pb := right p k (tip tb) lw.count rw.count
    cases x with
    | left x =>
      change (ordered ta pa++ordered tb pb)[ordinal x]?=_
      rw [List.getElem?_append_left (by rw [length];exact ordinal_lt x),ia]
      by_cases heavy : rw.count≤lw.count <;>
        simp [pa,left,route,heavy,List.append_assoc]
    | right x =>
      change (ordered ta pa++ordered tb pb)[leaves l+ordinal x]?=_
      rw [List.getElem?_append_right (by rw [length];omega),length,Nat.add_sub_cancel_left,ib]
      by_cases heavy : rw.count≤lw.count <;>
        simp [pb,right,route,heavy,List.append_assoc]

def prepare (idx : Index g) (lo : Nat) : Array (List Edge) :=
  (emit (build idx lo) ⟨lo,0,[]⟩ []).toArray

theorem prepared (idx : Index g) (lo : Nat) (x : Site g) :
    (prepare idx lo)[ordinal x]?=some (route (build idx lo) x lo 0) := by
  simpa [prepare,emitted] using lookup (build idx lo) ⟨lo,0,[]⟩ x

theorem cells (idx : Index g) (lo : Nat) : (prepare idx lo).size=leaves g := by
  simp [prepare,emitted,length]

theorem depth (idx : Index g) (lo : Nat) (x : Site g) :
    ((prepare idx lo)[ordinal x]?.getD []).length≤(leaves g).log2 := by
  rw [prepared]
  exact NativeSoftBodyLightDirectory.levels (build idx lo) x lo 0

end UndirectedSSSP.NativeSoftBodyLightAddresses
