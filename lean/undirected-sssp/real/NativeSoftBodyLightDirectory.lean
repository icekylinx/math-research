import NativeSoftBodyFusedRoster

/-! Number every hanging donor of a compressed body tree by its inorder
separator. A maximal heavy path is identified by its terminal native leaf.
The cached two-word branch descriptor gives the current path's local donor
slot and the next path's physical identity at a real light descent. -/

namespace UndirectedSSSP.NativeSoftBodyLightDirectory
open NativeCutPatches (Index Width)
open NativePassiveDeltas (leaves)
open NativeWarmPaths (spine lightChildren)
open NativeOwnerLedger (Interval)
open MarkTree (Site)

structure Edge where
  parent : Nat
  depth : Nat
  separator : Nat
  child : Nat
  region : Interval
  deriving DecidableEq

inductive Table : {g : MarkTree.Tree ℝ} → Index g → Type where
  | leaf {m : Bool} (tip : Nat) : Table (.leaf m)
  | node {l r : MarkTree.Tree ℝ} {w : ℝ} {lw : Width l} {rw : Width r} {a : Index l} {b : Index r}
      (tip : Nat) (left : Table a) (right : Table b) : Table (Index.node (w:=w) lw rw a b)

def tip {g : MarkTree.Tree ℝ} {idx : Index g} : Table idx→Nat
  | .leaf k | .node k .. => k

def build : {g : MarkTree.Tree ℝ}→(idx : Index g)→Nat→Table idx
  | _,.leaf _,lo => .leaf lo
  | _,.node lw rw a b,lo =>
    let l := build a lo
    let r := build b (lo+lw.count)
    .node (if rw.count≤lw.count then tip l else tip r) l r

def route : {g : MarkTree.Tree ℝ}→{idx : Index g}→Table idx→Site g→Nat→Nat→List Edge
  | _,.leaf _,.leaf _,.vertex _,_,_ => []
  | _,.node lw rw _ _,.node k a b,.left x,lo,d =>
    if rw.count≤lw.count then route a x lo (d+1)
    else ⟨k,d,lo+lw.count,tip a,(lo,lo+lw.count)⟩::route a x lo 0
  | _,.node lw rw _ _,.node k a b,.right x,lo,d =>
    let sep := lo+lw.count
    if rw.count≤lw.count then ⟨k,d,sep,tip b,(sep,sep+rw.count)⟩::route b x sep 0
    else route b x sep (d+1)

theorem regions {idx : Index g} (t : Table idx) (x : Site g) (lo d : Nat) :
    (route t x lo d).map Edge.region=lightChildren idx x lo := by
  induction t generalizing lo d with
  | leaf k => cases x;rfl
  | @node l r w lw rw a b k ta tb ia ib =>
    cases x with
    | left x => by_cases heavy : rw.count≤lw.count <;> simp [route,lightChildren,heavy,ia]
    | right x => by_cases heavy : rw.count≤lw.count <;> simp [route,lightChildren,heavy,ib]

theorem levels {idx : Index g} (t : Table idx) (x : Site g) (lo d : Nat) :
    (route t x lo d).length≤(leaves g).log2 := by
  have size := congrArg List.length (regions t x lo d)
  simp only [List.length_map] at size
  rw [size]
  exact NativeWarmPaths.light_count idx x lo

def terminal : {g : MarkTree.Tree ℝ}→{idx : Index g}→Table idx→Site g→Nat
  | _,.leaf _,.leaf k,.vertex _ => k
  | _,.node ..,.node _ a _,.left x => terminal a x
  | _,.node ..,.node _ _ b,.right x => terminal b x

theorem chains (idx : Index g) (lo d : Nat) (x : Site g) :
    let t := build idx lo
    ((route t x lo d).map Edge.parent)++[terminal t x]=tip t::(route t x lo d).map Edge.child := by
  induction idx generalizing lo d with
  | leaf b => cases x;rfl
  | @node l r w lw rw a b ia ib =>
    cases x with
    | left x =>
      by_cases heavy : rw.count≤lw.count
      · simpa only [build,route,terminal,tip,heavy,ite_true] using ia lo (d+1) x
      · simp only [build,route,terminal,tip,heavy,ite_false,List.map_cons,List.cons_append]
        exact congrArg (_::·) (ia lo 0 x)
    | right x =>
      by_cases heavy : rw.count≤lw.count
      · simp only [build,route,terminal,tip,heavy,ite_true,List.map_cons,List.cons_append]
        exact congrArg (_::·) (ib (lo+lw.count) 0 x)
      · simpa only [build,route,terminal,tip,heavy,ite_false] using ib (lo+lw.count) (d+1) x

theorem separator {idx : Index g} (t : Table idx) (x : Site g) (lo d : Nat)
    (e : Edge) (member : e∈route t x lo d) : lo<e.separator ∧ e.separator<lo+leaves g := by
  induction t generalizing lo d with
  | leaf k => cases x;simp [route] at member
  | @node l r w lw rw a b k ta tb ia ib =>
    have lp : 0<lw.count := by rw [lw.exact_count];exact (Nat.zero_le _).trans_lt (NativePassiveDeltas.ordinal_lt (MarkTree.root l))
    have rp : 0<rw.count := by rw [rw.exact_count];exact (Nat.zero_le _).trans_lt (NativePassiveDeltas.ordinal_lt (MarkTree.root r))
    have left := lw.exact_count
    have right := rw.exact_count
    change lo<e.separator ∧ e.separator<lo+(leaves l+leaves r)
    cases x with
    | left x =>
      by_cases heavy : rw.count≤lw.count
      · have h := ia x lo (d+1) (by simpa only [route,heavy,ite_true] using member)
        omega
      · simp only [route,heavy,ite_false,List.mem_cons] at member
        rcases member with eq | deeper
        · subst e;dsimp only;omega
        · have h := ia x lo 0 deeper;omega
    | right x =>
      by_cases heavy : rw.count≤lw.count
      · simp only [route,heavy,ite_true,List.mem_cons] at member
        rcases member with eq | deeper
        · subst e;dsimp only;omega
        · have h := ib x (lo+lw.count) 0 deeper;omega
      · have h := ib x (lo+lw.count) (d+1) (by simpa only [route,heavy,ite_false] using member)
        omega

end UndirectedSSSP.NativeSoftBodyLightDirectory
