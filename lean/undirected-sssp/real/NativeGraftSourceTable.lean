import NativeCertificateComponents

/-! Assemble component-to-leaf records in a single traversal of each
tree. The accumulator avoids repeated traversal of left subtrees
when a certificate has unbalanced height. -/
namespace UndirectedSSSP.NativeGraftSourceTable
open NativeMergeHierarchy (Tree State)
variable {N : Nat} {I W : Type*}
def leaves (root : Fin N) : Tree N I W→List (Fin N×Fin N)→List (Fin N×Fin N)
  | .leaf x,more => (x,root)::more
  | .join l _ r,more => leaves root l (leaves root r more)

theorem names (root : Fin N) (t : Tree N I W) (more) :
    leaves root t more=t.leaves.map (fun x => (x,root))++more := by
  induction t generalizing more with
  | leaf => rfl
  | join l e r il ir => simp [leaves,Tree.leaves,il,ir,List.append_assoc]

variable (state : State N I W)
def row (r : Fin N) (more : List (Fin N×Fin N)) :=
  match state.trees.get r with
  | none => more
  | some t => leaves r t more

def records := (List.finRange N).foldr (row state) []
def table := NativeCertificateComponents.scatter (records state)

theorem rows (rs : List (Fin N)) (more) :
    rs.foldr (row state) more=(rs.flatMap (fun r => (state.trees.get r).toList.flatMap
      (fun t => t.leaves.map (fun x => (x,r)))))++more := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    cases eq : state.trees.get r <;> simp [row,eq,names,ih,List.append_assoc]

theorem exact : table state=NativeCertificateComponents.table state := by
  simp [table,records,rows,NativeCertificateComponents.table,NativeCertificateComponents.records]

end UndirectedSSSP.NativeGraftSourceTable
